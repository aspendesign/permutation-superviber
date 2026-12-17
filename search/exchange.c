/* Enumerate bounded exchanges of successors on a Hamiltonian spelling.
   All costs are exact. Build with cc -O3 -march=native -std=c11.
   See README.md for the precise finite neighbourhood and evidence format. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
#include <time.h>
#define MAXK 80
#define CHECK(e) do{if(!(e)){fprintf(stderr,"failed at %d: %s\n",__LINE__,#e);exit(2);}}while(0)
typedef uint64_t Word;
typedef struct { int j; signed char delta; } Arc;
typedef struct { int len,cost; int *tail; } Cycle;
static int n,N,M,fac[12],width,cap,mode,rev,choice,paircap,posbudget;
static int lo,hi,root,step[MAXK],part[MAXK+1],*id,*start,*back,*rstart,*queue;
static unsigned char *wt,*used,*dist;
static Word *vert;
static uint64_t nodes, closed, eligible, joined, tours, shorter, emitted, maxout,overflow;
static uint64_t hist[MAXK],solutions[MAXK];
static Arc *edges;
static int dlim;
static Cycle *pool;
static size_t count,capacity;
static inline int rankp(Word p){
    int usedmask=0,h=0;
    for(int i=n-1;i>=0;--i){
        int bit=1u<<(p&15);p>>=4;
        h+=fac[n-1-i]*__builtin_popcount((unsigned)(usedmask&(bit-1)));
        usedmask|=bit;
    }
    return h;
}
static inline int weight(Word a,Word b){
    for(int i=1;i<n;i++)
        if((a&((UINT64_C(1)<<(4*(n-i)))-1))==(b>>(4*i))) return i;
    return n;
}
static void load(const char *file){
    FILE *f=fopen(file,"rb");CHECK(f);
    CHECK(!fseek(f,0,SEEK_END));long length=ftell(f);rewind(f);
    CHECK(length>=n && length<10000000);
    unsigned char *w=malloc(length);CHECK(w);
    CHECK(fread(w,1,length,f)==(size_t)length);fclose(f);
    while(length&&w[length-1]<=32) length--;
    if(rev)for(int i=0;i<length/2;i++){unsigned char c=w[i];w[i]=w[length-1-i];w[length-1-i]=c;}
    id=malloc(N*sizeof(int));wt=calloc(N+1,1);vert=calloc(N+1,sizeof(Word));
    CHECK(id&&wt&&vert);memset(id,-1,N*sizeof(int));
    int map[256],num=0;memset(map,-1,sizeof(map));
    for(int i=0;i<n;i++){CHECK(map[w[i]]<0);map[w[i]]=i;}
    int last[10];for(int i=0;i<n;i++)last[i]=-1;
    int unique=0,windows=0;
    Word key=0,mask=(UINT64_C(1)<<(4*n))-1;
    for(int i=0;i<length;i++){
        int a=map[w[i]];CHECK(a>=0);
        if(last[a]>=unique)unique=last[a]+1;
        last[a]=i;key=((key<<4)|a)&mask;
        if(i-unique+1==n){
            int r=rankp(key);windows++;
            if(id[r]<0){id[r]=num;vert[num++]=key;}
        }
    }
    CHECK(num==N);
    if(choice){
        /* Select alternate representatives of repeated windows. */
        int *at=calloc(N,sizeof(int)),*pick=calloc(N,sizeof(int)),*cnt=calloc(N,sizeof(int));
        CHECK(at&&pick&&cnt);uint32_t rnd=choice;
        for(int pass=0;pass<2;pass++){
            num=0;unique=0;key=0;
            for(int i=0;i<n;i++)last[i]=-1;
            for(int i=0;i<length;i++){
                int a=map[w[i]];if(last[a]>=unique)unique=last[a]+1;last[a]=i;
                key=((key<<4)|a)&mask;
                if(i-unique+1==n){
                    int r=rankp(key);
                    if(!pass){cnt[r]++;rnd=rnd*1664525u+1013904223u;
                        if(choice==1||rnd%(unsigned)cnt[r]==0)pick[r]=cnt[r]-1;
                    }else if(at[r]++==pick[r]){id[r]=num;vert[num++]=key;}
                }
            }
        }
        CHECK(num==N);free(at);free(pick);free(cnt);
    }
    free(w);int cost=n;
    for(int i=0;i<N-1;i++){wt[i]=weight(vert[i],vert[i+1]);cost+=wt[i];}
    printf("seed=%s n=%d windows=%d length=%ld base=%d reverse=%d choice=%d W=%d K=%d endpoints=%d pair=%d budget=%d shard=%d:%d\n",
           file,n,windows,length,cost,rev,choice,width,cap,mode,paircap,posbudget,lo,hi);
    CHECK(cost<=length);fflush(stdout);
}
static int sz,alloced;
static void add(int i,int j,int w){
    if(i==j||j<0||j>=M)return;
    CHECK(sz<alloced);
    edges[sz++]=(Arc){j,(signed char)(w-wt[j])};
}
static inline void extend(int i,Word val,int left,int rem,int d){
    if(!left){
        int dest=id[rankp(val)];
        add(i,dest?dest-1:N,d);return;
    }
    for(int b=rem;b;b&=b-1){
        int a=__builtin_ctz((unsigned)b);
        extend(i,(val<<4)|a,left-1,rem^(1<<a),d);
    }
}
static void build(void){
    start=calloc(M+1,sizeof(int));used=calloc(M,1);CHECK(start&&used);
    int size=0;for(int j=1;j<=width;j++)size+=fac[j];
    alloced=(size+2)*M;
    edges=malloc((size_t)alloced*sizeof(Arc));CHECK(edges);
    for(int i=0;i<M;i++){
        start[i]=sz;
        if(i==N){
            for(int j=0;j<N-1;j++)add(i,j,0);
        }else{
            if(mode)add(i,N-1,0);
            int rem=0;
            for(int j=1;j<=width;j++){
                rem|=1<<((vert[i]>>(4*(n-j)))&15);
                extend(i,vert[i]&((UINT64_C(1)<<(4*(n-j)))-1),j,rem,j);
            }
        }
    }
    start[M]=sz;
    free(id);free(vert);
    /* For shallow returns build exact reverse-distance layers. */
    if(n<=8&&cap>=5&&mode<2){
        dlim=width==3?3:2;
        if(width>=5||width<=2)dlim=1;
        rstart=calloc(M+1,sizeof(int));back=malloc((size_t)sz*sizeof(int));
        dist=malloc(M);queue=malloc(M*sizeof(int));CHECK(rstart&&back&&dist&&queue);
        memset(dist,255,M);
        for(int i=0;i<sz;i++)rstart[edges[i].j+1]++;
        for(int i=1;i<=M;i++)rstart[i]+=rstart[i-1];
        memcpy(queue,rstart,M*sizeof(int));
        for(int i=0;i<M;i++)for(int j=start[i];j<start[i+1];j++)
            back[queue[edges[j].j]++]=i;
    }
}
static int layers(int u){
    if(!dlim)return 0;
    queue[0]=u;dist[u]=0;int t=1;
    for(int h=0;h<t;h++){
        int v=queue[h];if(dist[v]>=dlim)break;
        for(int j=rstart[v];j<rstart[v+1];j++){
            int a=back[j];if(dist[a]==255){dist[a]=dist[v]+1;queue[t++]=a;}
        }
    }
    return t;
}
/* Contract every untouched interval. Cutting at j exposes the interval
   that ends at the next cut in sorted order, wrapping via the dummy. */
static int whole(const int *a,int x,const int *b,int y){
    int k=x+y,order[MAXK],next[MAXK],v[MAXK];
    for(int i=0;i<k;i++){
        v[i]=(i<x?a[i]:b[i-x]);
        int t=i;
        while(t>0&&v[order[t-1]]>v[i]){order[t]=order[t-1];--t;}
        if(t&&v[order[t-1]]==v[i])return 0;
        order[t]=i;
    }
    for(int i=0;i<k;i++)next[order[i]]=order[(i+1)%k];
    int i=0,z=0;
    do{
        i=next[(i+1==x)?0:((i+1==k)?x:i+1)];++z;
    }while(i);
    return z==k;
}
static void emit(const int *a,int x,const int *b,int y,int cost){
    if(!whole(a,x,b,y))return;
    tours++;solutions[x+y]++;
    if(cost<0)shorter++;
    if(cost>=0&&emitted>=maxout){overflow++;return;}
    emitted++;printf("H %d %d %d",cost,x,y);
    for(int i=0;i<x;i++)printf(" %d",a[i]);
    for(int i=0;i<y;i++)printf(" %d",b[i]);
    puts("");if(cost<0||emitted<10)fflush(stdout);
}
static void record(int k,int cost){
    closed++;
    /* Canonical rotation. Start at the first maximum cumulative cost
       when read from the least numbered tail. */
    int ix=0;
    for(int i=1;i<k;i++)if(step[i]<step[ix])ix=i;
    int best=ix,top=part[ix];
    for(int i=ix+1;i<ix+k;i++){
        int t=i<k?part[i]:part[i-k]+cost;
        if(t>top){top=t;best=i%k;}
    }
    if(best)return;
    hist[k]++;eligible++;
    if(cost<=0&&(k&1))emit(step,k,NULL,0,cost);
    if(paircap&&k<=paircap){
        if(count==capacity){
            capacity=capacity?2*capacity:256;
            CHECK(capacity<=4194304);
            pool=realloc(pool,capacity*sizeof(Cycle));CHECK(pool);
        }
        int *a=malloc(k*sizeof(int));CHECK(a);memcpy(a,step,k*sizeof(int));
        pool[count++]=(Cycle){k,cost,a};
    }
}
static void walk(int i,int k,int delta){
    nodes++;
    if(dlim&&cap-k+1<=dlim&&dist[i]>cap-k+1&&k>1)return;
    const int lim=posbudget&&k<paircap ? posbudget-1 : 0;
    const int closecap=k<=paircap?posbudget:0;
    for(int e=start[i];e<start[i+1];e++){
        int v=edges[e].j,d=delta+edges[e].delta;
        if(v==root){
            if(d<=closecap)record(k,d);
        }else if(k<cap&&d<=lim&&!used[v]){
            if(dlim&&cap-k<=dlim&&dist[v]>cap-k)continue;
            used[v]=1;step[k]=v;part[k]=d;
            walk(v,k+1,d);used[v]=0;
        }
    }
}
static int cmpcost(const void *a,const void *b){
    return ((const Cycle*)a)->cost-((const Cycle*)b)->cost;
}
static void pairs(void){
    if(!count)return;
    qsort(pool,count,sizeof(Cycle),cmpcost);
    printf("pool=%zu mincost=%d\n",count,pool[0].cost);fflush(stdout);
    for(size_t i=0;i<count&&pool[i].cost<=0;i++){
        Cycle a=pool[i];
        for(size_t j=i+1;j<count;j++){
            Cycle b=pool[j];int d=a.cost+b.cost;
            if(d>0)break;
            if((a.len+b.len)&1)continue;
            joined++;emit(a.tail,a.len,b.tail,b.len,d);
        }
    }
}
int main(int argc,char **argv){
    if(argc!=13){
        fprintf(stderr,"usage: exchange n seed W K endpoints reverse choice paircap positiveBudget lo hi maxTies\n");
        return 2;
    }
    n=atoi(argv[1]);width=atoi(argv[3]);cap=atoi(argv[4]);mode=atoi(argv[5]);
    rev=atoi(argv[6]);choice=atoi(argv[7]);paircap=atoi(argv[8]);posbudget=atoi(argv[9]);
    lo=atoi(argv[10]);hi=atoi(argv[11]);maxout=strtoull(argv[12],NULL,10);
    CHECK(n>=3&&n<=10&&width>=1&&width<n&&width<=5);
    CHECK(cap>=2&&cap<MAXK&&paircap>=0&&paircap<=cap&&2*paircap<MAXK);
    CHECK(mode>=0&&mode<=2&&posbudget>=0&&posbudget<=4&&(!paircap||!lo));
    fac[0]=1;for(int i=1;i<=n;i++)fac[i]=fac[i-1]*i;
    N=fac[n];M=N-1+mode;
    CHECK(n<10||width<=3);
    if(!hi)hi=M;
    CHECK(lo>=0&&hi<=M&&lo<hi&&(!paircap||hi==M));
    load(argv[2]);build();
    clock_t stamp=clock();
    for(root=lo;root<hi;root++){
        int len=layers(root);
        used[root]=1;step[0]=root;walk(root,1,0);used[root]=0;
        for(int j=0;j<len;j++)dist[queue[j]]=255;
        if(!(root&127)&&(clock()-stamp)/(double)CLOCKS_PER_SEC>=5){
            printf("progress root=%d nodes=%" PRIu64 " cycles=%" PRIu64 "\n",root,nodes,eligible);
            fflush(stdout);stamp=clock();
        }
    }
    pairs();
    for(int j=2;j<MAXK;j++)if(hist[j]||solutions[j])
        printf("k=%d cycles=%" PRIu64 " tours=%" PRIu64 "\n",j,hist[j],solutions[j]);
    printf("DONE nodes=%" PRIu64 " closes=%" PRIu64 " cycles=%" PRIu64 " pairs=%" PRIu64 " tours=%" PRIu64 " shorter=%" PRIu64 " saved=%" PRIu64 " omittedTies=%" PRIu64 " clock=%.3f\n",
        nodes,closed,eligible,joined,tours,shorter,emitted,overflow,clock()/(double)CLOCKS_PER_SEC);
    return 0;
}
