> Historical working note from 28 November 2026. The dated registry audit in the repository README supersedes its submission status and priority discussion.

I numeri 39424660041 e 2523027247689 confutano la seconda congettura associata alla successione OEIS A255401, presente nel catalogo Left to Solve.

La successione comprende gli interi positivi m per i quali, ordinando tutti i divisori positivi d_1 < d_2 < ... < d_r, il divisore d_k contiene esattamente k cifre uno nella rappresentazione binaria. La congettura afferma che il massimo possibile di r sia otto, mentre entrambi i numeri verificati soddisfano la proprieta con r uguale a sedici.

Le fattorizzazioni sono

39424660041 = 3 × 13 × 241 × 4194559

2523027247689 = 3 × 13 × 241 × 268435711

Tutti i fattori sono primi e distinti, quindi ciascun numero ha esattamente sedici divisori positivi.

Una dimostrazione compatta usa B = 9399 = 3 × 13 × 241 e indica con w(x) il numero di cifre uno nella rappresentazione binaria di x. I divisori di B sono

D = (1, 3, 13, 39, 241, 723, 3133, 9399).

I loro pesi binari, nello stesso ordine, sono

(1, 2, 3, 4, 5, 6, 7, 8).

Gli otto prodotti 255D sono

(255, 765, 3315, 9945, 61455, 184365, 798915, 2396745),

e ciascuno ha esattamente otto cifre uno in binario.

Ponendo q = 2^t + 255, con t uguale a 22 oppure 28, si ottengono rispettivamente i primi 4194559 e 268435711. Per ciascun d in D si ha 255d <= 2396745 < 2^22 <= 2^t, dunque i due addendi nella somma dq = d × 2^t + 255d occupano blocchi binari disgiunti. Ne segue w(dq) = w(d) + 8.

Poiche q > B ed e un primo diverso dai fattori di B, i divisori di Bq sono esattamente D seguiti da qD, gia in ordine crescente. I loro pesi binari sono pertanto esattamente da uno a sedici. Questo confuta il massimo congetturato di otto.

Per il primo numero, i sedici divisori ordinati sono

(1, 3, 13, 39, 241, 723, 3133, 9399, 4194559, 12583677, 54529267, 163587801, 1010888719, 3032666157, 13141553347, 39424660041).

Per il secondo numero, i sedici divisori ordinati sono

(1, 3, 13, 39, 241, 723, 3133, 9399, 268435711, 805307133, 3489664243, 10468992729, 64693006351, 194079019053, 841009082563, 2523027247689).

I candidati erano gia presenti negli archivi locali e sono stati ricontrollati il 28 novembre 2026 mediante due implementazioni indipendenti con interi esatti. Entrambe enumerano tutti i divisori provando ogni possibile divisore fino alla radice quadrata del numero e ricontrollano ogni peso binario. Il programma JavaScript e il suo certificato sono conservati nella stessa cartella di questo testo, mentre il controllo indipendente Python e conservato nella cartella vicina agent_b.

La fonte OEIS e stata riletta direttamente dal server e conserva il limite congetturato di otto. L'API pubblica di Left to Solve continua a mostrare la voce aperta e senza soluzione registrata. Le ricerche bibliografiche eseguite non hanno trovato una confutazione pubblica precedente e non certificano una priorita assoluta.

Il risultato riguarda soltanto il limite di otto divisori, lascia aperta la distinta congettura sull'infinita della successione e non determina il massimo assoluto ne il minimo controesempio. Nessun risultato e stato inviato pubblicamente in questa sessione.

Il certificato del primo numero e stato anche ricompilato con successo in Lean 4.33.1 in questa sessione, usando l'enunciato pubblico verificato identico al file della formalizzazione GitHub. Il teorema OMA.disproof e la proprieta del testimone dipendono soltanto da propext, Classical.choice e Quot.sound, come riporta Lean_verification.log. Il placeholder sorry dell'enunciato originale non compare tra le dipendenze della confutazione. Il secondo numero e verificato dai due programmi indipendenti e non e incluso in questo certificato Lean.

La fonte originale e consultabile su https://oeis.org/A255401/internal e la voce del catalogo su https://lefttosolve.com/p/oeis-a255401.
