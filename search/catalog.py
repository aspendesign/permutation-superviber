"""Verify Halfar's six-symbol catalogue and expand its symbol symmetries."""
from pathlib import Path
from itertools import permutations
from collections import Counter
import hashlib, lzma, sys, urllib.request

URL = 'https://raw.githubusercontent.com/jhalfar/superpermutations/507371d10375cd0906c3b0c0033f22a81136dd7b/words/n6/minimal-6-872.txt.xz'
DIGEST = '6683584162fbb8acbefeebf46c50c136b4613c0b110e9ef0c1192def74358b5f'
A = b'123456'


def reverse(w):
    return w[::-1].translate(bytes.maketrans(w[::-1][:6], A))


def verify(path):
    if not path.exists():
        urllib.request.urlretrieve(URL, path)
    data = lzma.decompress(path.read_bytes())
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError('Unexpected catalogue checksum')
    words = data.splitlines()
    assert len(words) == len(set(words)) == 45116
    goal = set(map(bytes, permutations(A)))
    reps, classes = Counter(), set()
    for w in words:
        assert len(w) == 872 and w.startswith(A) and set(w) == set(A)
        touched = [z for i in range(867) if (z := w[i:i+6]) in goal]
        assert set(touched) == goal
        reps[len(touched)-720] += 1
        classes.add(min(w, reverse(w)))
    assert len(classes) == 22560 and reps == {0:45076, 1:36, 2:4}
    assert set(map(reverse,words)) == set(words)
    print('Verified 45116 canonical, 22560 up to reversal, 32483520 labelled.')
    print('Extra occurrences by word count', sorted(reps.items()))
    path.with_name('six-first.txt').write_bytes(words[0]+b'\n')
    return words


def labelled(words):
    """Write 28.36 GB if consumed in full. Stream to avoid storing copies."""
    for p in permutations(A):
        tr = bytes.maketrans(A,bytes(p))
        for word in words:
            yield word.translate(tr)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Do not use -O.')
    words = verify(Path('six.xz'))
    if '--canonical' in sys.argv:
        Path('six-canonical.txt').write_bytes(b'\n'.join(words)+b'\n')

