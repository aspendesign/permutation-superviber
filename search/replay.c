/* Independent cost-accounting check. Reverse each fixed-boundary instance
   before searching. With a single digit argument, solve the full n <= 5 task. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <inttypes.h>
#define N 340
#define L 480
#define REQUIRE(e) do {if (!(e)) {fprintf(stderr,"contract failed: %s\n",#e);exit(2);}} while(0)
typedef struct {int id,cost;} Link;
static char perm[N][16], word[L], input[L];
static int n,m,len,end=-1,orb[N],succ[N+1],pred[N+1],opened[N],taken[N+1],deg[N];
static Link arcs[N][N];
static uint64_t steps,paths;

static void dfs(int i,int count,int budget,int length){
    steps++;
    if(count==m){
        REQUIRE((end<0 || i==end) && length<=len);
        paths++;
        if(end<0) printf("%.*s\n",length,word);
        else{
            for(int j=length-1;j>=0;j--)putchar(word[j]);
            putchar('\n');
        }
        return;
    }
    /* Charge one for skipping an available rotation, and one for
       entering an open component away from its start. */
    int room=budget+2-!taken[succ[i]];
    for(int r=0;r<deg[i];r++){
        int d=arcs[i][r].cost;
        if(d>room) break;
        int j=arcs[i][r].id;
        if(taken[j] || (j==end && count+1!=m)) continue;
        int slack=room-d-(!taken[pred[j]] && opened[orb[j]]);
        if(slack<0) continue;
        taken[j]=1;
        opened[orb[j]]++;
        memcpy(word+length,perm[j]+n-d,d);
        dfs(j,count+1,slack,length+d);
        opened[orb[j]]--;
        taken[j]=0;
    }
}
static void all(int depth,int mask){
    if(depth==n){
        REQUIRE(m<N);
        memcpy(perm[m++],word,n);
    }else for(int k=0;k<n;k++) if(!(mask&(1<<k))){
        word[depth]='0'+k;
        all(depth+1,mask|(1<<k));
    }
}
static int findperm(const char *s){
    for(int i=0;i<m;i++) if(!memcmp(s,perm[i],n))return i;
    return m;
}
int main(int argc,char **argv){
    REQUIRE(argc==2||argc==3);
    n=atoi(argv[1]); REQUIRE(n>=2&&n<=12);
    if(argc==2){
        REQUIRE(n<=5);
        all(0,0);
        len=((int[]){0,1,3,9,33,153})[n];
    }else{
        len=(int)strlen(argv[2]);
        REQUIRE(len>=n&&len<L);
        for(int i=0;i<len;i++) input[i]=argv[2][len-1-i];
        for(int i=0;i<=len-n;i++){
            int ok=1;
            for(int j=0;j<n;j++)for(int k=j+1;k<n;k++)
                if(input[i+j]==input[i+k])ok=0;
            if(ok && findperm(input+i)==m){
                REQUIRE(m<N);
                memcpy(perm[m++],input+i,n);
            }
        }
        end=findperm(input+len-n);
        REQUIRE(end<m && end>0 && findperm(input)==0);
    }
    int broken=0,cycles=0;
    for(int i=0;i<m;i++){
        char t[16];
        memcpy(t,perm[i]+1,n-1);t[n-1]=perm[i][0];
        succ[i]=findperm(t);
        memcpy(t+1,perm[i],n-1);t[0]=perm[i][n-1];
        pred[i]=findperm(t);
        for(int d=1;d<=n;d++)for(int j=0;j<m;j++)
            if(i!=j&&!memcmp(perm[i]+d,perm[j],n-d)){
                if(d==n&&memchr(perm[i]+1,perm[j][0],n-1)){
                    int a=(int)((char*)memchr(perm[i]+1,perm[j][0],n-1)-perm[i]);
                    if(!memcmp(perm[i]+a,perm[j],n-a))continue;
                }
                REQUIRE(deg[i]<N);
                arcs[i][deg[i]++]=(Link){j,d};
            }
        REQUIRE(deg[i]==m-1);
        orb[i]=-1;
    }
    /* Each broken orbit is separated into paths. Each whole orbit
       is a cycle until its first permutation is chosen. */
    taken[m]=1;
    for(int i=0;i<m;i++)if(pred[i]==m){
        for(int j=i;j!=m;j=succ[j])orb[j]=i;
        opened[i]=1;broken++;
    }
    for(int i=0;i<m;i++)if(orb[i]<0){
        int j=i;
        do{orb[j]=i;j=succ[j];}while(j!=i);
        cycles++;
    }
    int budget=len-n-(m-1)-(cycles+broken-1)-(!taken[pred[0]]&&opened[orb[0]]);
    memcpy(word,perm[0],n);
    opened[orb[0]]++;taken[0]=1;
    if(budget>=0)dfs(0,1,budget,n);
    fprintf(stderr,"nodes=%" PRIu64 " paths=%" PRIu64 "\n",steps,paths);
    return 0;
}
