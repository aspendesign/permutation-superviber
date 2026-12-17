/* Exact test of bounded seven-symbol covering paths. Input is the output
   of intervals.py. No state caps, heuristics, or probabilistic pruning. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#define MAX 512
#define REQUIRE(x) do{if(!(x)){fprintf(stderr,"check failed at line %d: %s\n",__LINE__,#x);exit(2);}}while(0)
typedef struct{int v,d;} Link;
static Link edges[MAX][MAX];
static int counts[MAX],out[MAX],in[MAX],seen[MAX+1],group[MAX],packed[MAX];
static int m,finish,route[MAX];
static char perm[MAX][8];
static uint64_t nodes;
#ifdef ENUMERATE
static int current;
static int foundpath;
static void emit(int last){
    printf("W %d %s",current,perm[route[0]]);
    for(int i=1;i<=last;i++){
        int d=1;
        while(d<7 && memcmp(perm[route[i-1]]+d,perm[route[i]],7-d))d++;
        fputs(perm[route[i]]+7-d,stdout);
    }
    putchar(10);
    foundpath=1;
}
#endif
static int dfs(int v,int k,int budget){
    nodes++;
    route[k]=v;
    if(k==m-1){
#ifdef ENUMERATE
        emit(k);
        return 0;
#else
        return 1;
#endif
    }
    int maxcost=budget+2-!seen[out[v]];
    for(int r=0;r<counts[v];r++){
        int d=edges[v][r].d;
        if(d>maxcost)break;
        int u=edges[v][r].v;
        if(seen[u]||(u==finish&&k!=m-2))continue;
        int g=group[u];
        int next=maxcost-d-(!seen[in[u]]&&packed[g]);
        if(next<0)continue;
        seen[u]=1; packed[g]++;
        if(dfs(u,k+1,next))return 1;
        seen[u]=0; packed[g]--;
    }
    return 0;
}
static int solve(int limit,char *last,char *list,int id){
    REQUIRE(strlen(list)%7==0);
    m=strlen(list)/7;
    REQUIRE(1<m&&m<MAX);
    memset(counts,0,sizeof(counts));
    memset(seen,0,sizeof(seen));
    memset(packed,0,sizeof(packed));
    seen[m]=1;
    finish=-1;
    for(int i=0;i<m;i++){
        memcpy(perm[i],list+7*i,7);
        if(!strcmp(perm[i],last))finish=i;
        int mask=0;
        for(int j=0;j<7;j++){
            int bit=perm[i][j]-'0';
            REQUIRE(0<=bit&&bit<7);
            mask|=1<<bit;
        }
        REQUIRE(mask==127);
        if(i) REQUIRE(strcmp(perm[i-1],perm[i])<0);
        group[i]=-1;out[i]=in[i]=m;
    }
    REQUIRE(!strcmp(perm[0],"0123456"));
    REQUIRE((!strcmp(last,"-")&&finish==-1)||finish>0);
    for(int i=0;i<m;i++){
        int costs[MAX];
        for(int j=0;j<m;j++){
            int k=1;
            while(k<7&&memcmp(perm[i]+k,perm[j],7-k))k++;
            costs[j]=k;
        }
        for(int k=1;k<=7;k++)
            for(int j=0;j<m;j++)if(i!=j && costs[j]==k){
                edges[i][counts[i]++]=(Link){j,k};
                if(k==1){out[i]=j;in[j]=i;}
            }
    }
    int pieces=0;
    for(int i=0;i<m;i++)if(in[i]==m){
        for(int j=i;j!=m;j=out[j])group[j]=i;
        packed[i]=1;pieces++;
    }
    for(int i=0;i<m;i++)if(group[i]<0){
        int j=i;
        do{group[j]=i;j=out[j];}while(j!=i);
        pieces++;
    }
#ifdef ENUMERATE
    current=id;foundpath=0;
    limit++;
#endif
    int margin=limit-(m+6)-(pieces-1)-(!seen[in[0]]&&packed[group[0]]);
    packed[group[0]]++;seen[0]=1;
    nodes=0;
    int result=margin>=0&&dfs(0,0,margin);
#ifdef ENUMERATE
    REQUIRE(foundpath && !result);
    printf("%d %d %d %d %" PRIu64 " COMPLETE",id,limit,m,margin,nodes);
#else
    printf("%d %d %d %d %" PRIu64 " %s",id,limit,m,margin,nodes,result?"SAT":"UNSAT");
    if(result)for(int i=0;i<m;i++)printf(" %s",perm[route[i]]);
#endif
    puts("");fflush(stdout);
    return result;
}
int main(int argc,char **argv){
    int rank=0,workers=1;
    if(argc==3){rank=atoi(argv[1]);workers=atoi(argv[2]);}
    REQUIRE(workers>0 && rank>=0 && rank<workers);
    char last[9],list[3585];int id=0,limit,found=0;
    for(;;){
        int read=scanf("%d %8s %3584s",&limit,last,list);
        if(read==EOF)break;
        REQUIRE(read==3);
        if(id%workers==rank)found+=solve(limit,last,list,id);
        id++;
    }
    REQUIRE(id>0);
    return found?1:0;
}
