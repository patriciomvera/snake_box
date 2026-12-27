import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012556
namespace Q7.Orbit012556
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012556
namespace Cert012556
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012556
namespace Q7.Orbit012556
open Cert012556
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s23217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117661167542358) (lf 57349) (lf 57349)) (node (lf 93091568025198314593337380) (lf 792710508217499660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135030266232520916) (lf 130856782774366) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8523833435)) (node (node (lf 1425542) (lf 105564793733166) (lf 1425542) (lf 1425542)) (node (lf 4094124085) (lf 1153057309863182440) (lf 4094124085) (lf 4094124085)) (node (lf 15369789603) (lf 8560289146082511536176) (lf 15369789603) (lf 15369789603)) (lf 70927023808577)) (node (node (lf 14966579355) (lf 1135017067461705752) (lf 14966579355) (lf 14966579355)) (node (lf 21743960068) (lf 9445804897225986129928) (lf 21743960068) (lf 21743960068)) (lf 136904835670185) (lf 3522875)) (node (node (lf 128104447385737) (lf 9297996781644673400884) (lf 128104447385737) (lf 128104447385737)) (node (lf 14765695186) (lf 8707863078881247084556) (lf 14765695186) (lf 14765695186)) (lf 70926083956785) (lf 3375481))) (node (node (node (lf 872488965) (lf 126456924340326) (lf 872488965) (lf 872488965)) (node (lf 1515671) (lf 1062947927746248716) (lf 1515671) (lf 1515671)) (node (lf 123710025195735) (lf 7305703371390492999706) (lf 123710025195735) (lf 123710025195735)) (lf 114852675792889672658419804)) (node (node (lf 14429642887) (lf 139650862661696) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021021) (lf 84671522357256) (lf 139100906021021) (lf 139100906021021)) (node (lf 134706081112293) (lf 8707863110767084290118) (lf 134706081112293) (lf 134706081112293)) (lf 141304359002305)) (node (node (lf 1351717) (lf 9371954879332323426328) (lf 1351717) (lf 1351717)) (node (lf 127557309112518) (lf 7674539165976971395084) (lf 127557309112518) (lf 127557309112518)) (lf 16846282987) (lf 3260743)) (node (node (lf 303117) (lf 116561655234644) (lf 303117) (lf 303117)) (node (lf 9076798001593970114710) (lf 130852219371546) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056403) (lf 13087506460))) (node (node (node (lf 1122439) (lf 117657945423896) (lf 1122439) (lf 1122439)) (node (lf 8120639541) (lf 14899634270) (lf 8120639541) (lf 8120639541)) (node (lf 6510338141) (lf 8707863086577828479002) (lf 6510338141) (lf 6510338141)) (lf 139104127525053)) (node (node (lf 120407194837147) (lf 139653010145376) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341871) (lf 6936714436824497684488) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777123) (lf 9445777915210640457808) (lf 131407277777123) (lf 131407277777123)) (lf 3383707)) (node (node (lf 1026919682362613892) (lf 8264979100320919928860) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7449747535) (lf 9445471633052583362572) (lf 7449747535) (lf 7449747535)) (lf 69826572574823) (lf 3178845)) (node (node (lf 11142328850567662002214) (lf 1117015860944175200) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6376104027) (lf 122057602613296) (lf 6376104027) (lf 6376104027)) (lf 7852433461) (lf 17047249022))) (node (node (node (lf 110512261243017) (lf 10469900316) (lf 110512261243017) (lf 110512261243017)) (node (lf 1531963) (lf 1112510066856788028) (lf 1531963) (lf 1531963)) (node (lf 1056865) (lf 8191345250811324891172) (lf 1056865) (lf 1056865)) (lf 141304358887615)) (node (node (lf 6241624093) (lf 9371756720948718764056) (lf 6241624093) (lf 6241624093)) (node (lf 8657575985) (lf 8117504215927661133832) (lf 8657575985) (lf 8657575985)) (node (lf 66528037642343) (lf 9445795942803289505896) (lf 66528037642343) (lf 66528037642343)) (lf 3326241)) (node (node (lf 57727649128457) (lf 954873083440300072) (lf 57727649128457) (lf 57727649128457)) (node (lf 15034097864) (lf 8560181039900245147660) (lf 15034097864) (lf 15034097864)) (lf 70926084202605) (lf 3309929)) (node (node (lf 7583703081) (lf 16577003528) (lf 7583703081) (lf 7583703081)) (node (lf 16846119067) (lf 129755660517446) (lf 16846119067) (lf 16846119067)) (lf 2040055) (lf 1144021519011135528)))) (node (node (node (node (lf 1106053) (lf 139651400097918) (lf 1106053) (lf 1106053)) (node (lf 134702859460773) (lf 1112497969007476748) (lf 134702859460773) (lf 134702859460773)) (node (lf 1135030266232471708) (lf 140753058660456) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 16980599003)) (node (node (lf 14161207443) (lf 123157382692916) (lf 14161207443) (lf 14161207443)) (node (lf 4362575925) (lf 76974940848136) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 8781695110963702595632) (lf 1876069) (lf 1876069)) (lf 70926889590897)) (node (node (lf 4362330137) (lf 8486457120597125791768) (lf 4362330137) (lf 4362330137)) (node (lf 1468229559387799623) (lf 103363488743436) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 1117020815994978472) (lf 3440961)) (node (node (lf 6789194545579406164104) (lf 954873085050912832) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1761367) (lf 8781695091172493295628) (lf 1761367) (lf 1761367)) (lf 1007733) (lf 3473785))) (node (node (node (lf 106501) (lf 136352529055856) (lf 106501) (lf 106501)) (node (lf 1466519) (lf 1153019920293822476) (lf 1466519) (lf 1466519)) (node (lf 123710025162911) (lf 8707655920994969059354) (lf 123710025162911) (lf 123710025162911)) (lf 141304224768221)) (node (node (lf 204809) (lf 16913072252) (lf 204809) (lf 204809)) (node (lf 139100905971869) (lf 108860778528776) (lf 139100905971869) (lf 139100905971869)) (node (lf 1099008067021611234) (lf 8781695123058330501190) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304224751841)) (node (node (lf 6778429477) (lf 1035911484695953432) (lf 6778429477) (lf 6778429477)) (node (lf 1044949476249747592) (lf 8707556834106585333772) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7584194661) (lf 3244363)) (node (node (lf 892941) (lf 1117010368754810966) (lf 892941) (lf 892941)) (node (lf 8120967255) (lf 108862657576996) (lf 8120967255) (lf 8120967255)) (lf 1728691) (lf 13087703092))) (node (node (node (lf 1237127) (lf 136349643374616) (lf 1237127) (lf 1237127)) (node (lf 8120639529) (lf 15838666860) (lf 8120639529) (lf 8120639529)) (node (lf 8657838175) (lf 7305703376888051138596) (lf 8657838175) (lf 8657838175)) (lf 9445872513899808129212)) (node (node (lf 981886983952629915) (lf 17046683760) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953575583) (lf 8781388844198808289288) (lf 12953575583) (lf 12953575583)) (node (lf 128108608413863) (lf 8781650099156684619868) (lf 128108608413863) (lf 128108608413863)) (lf 3260681)) (node (node (lf 11745435815) (lf 1008892085954936860) (lf 11745435815) (lf 11745435815)) (node (lf 1712209) (lf 8191147079233580695564) (lf 1712209) (lf 1712209)) (lf 110620845065368920025317422) (lf 3342685)) (node (node (lf 131404458762415) (lf 9372081019704308629600) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376087635) (lf 140749300564016) (lf 6376087635) (lf 6376087635)) (lf 16712114357) (lf 107212585173016))) (node (node (node (lf 7379454317793297612932) (lf 105563719991326) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 138001528627387) (lf 1112519963132674118) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345490641) (lf 8707709976285125509168) (lf 141302345490641) (lf 141302345490641)) (lf 9445881521099734106334)) (node (node (lf 121508719730843) (lf 9150422813661565763608) (lf 121508719730843) (lf 121508719730843)) (node (lf 141300197728433) (lf 8191345235418162102280) (lf 141300197728433) (lf 141300197728433)) (lf 62129454227497) (lf 3195179)) (node (node (lf 89464347826477860678582280) (lf 1117002670025932840) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14430150867) (lf 8117504218126684389388) (lf 14430150867) (lf 14430150867)) (lf 62129856913457) (lf 3244399)) (node (node (lf 106114751783081) (lf 990890333439754248) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492374438441861204) (lf 122059750096976) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2039929) (lf 107214464221236)))) (node (node (node (node (lf 1204359) (lf 117660831318102) (lf 1204359) (lf 1204359)) (node (lf 1098979476296319140) (lf 1112510063635562508) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701855) (lf 6493992588950267789338) (lf 69825498701855) (lf 69825498701855)) (lf 17114816699)) (node (node (lf 10268893331) (lf 12483166266) (lf 10268893331) (lf 10268893331)) (node (lf 8389140541) (lf 6936606350433440595976) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 8560280145480326545468) (lf 7852597349) (lf 7852597349)) (lf 70926889525313)) (node (node (lf 10625756967207314882584) (lf 9371900836136794882072) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 1035945575462789314) (lf 122055186694156) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7449960547) (lf 3195205)) (node (node (lf 8560118009301034123400) (lf 9150593972437638709312) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 122609976631495) (lf 9445804899425009385484) (lf 122609976631495) (lf 122609976631495)) (lf 2007267) (lf 3375485))) (node (node (node (lf 11074117765) (lf 1144052856904466556) (lf 11074117765) (lf 11074117765)) (node (lf 1368215) (lf 12013830180) (lf 1368215) (lf 1368215)) (node (lf 140202699612319) (lf 8191246166121964421146) (lf 140202699612319) (lf 140202699612319)) (lf 141304224719085)) (node (node (lf 101165338640520) (lf 14227996756) (lf 101165338640520) (lf 101165338640520)) (node (lf 1135012671898730652) (lf 127552476479496) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1099008066820260004) (lf 9445804931310846591046) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1157564759124410592)) (node (node (lf 125906229469349) (lf 1143997876692451352) (lf 125906229469349) (lf 125906229469349)) (node (lf 876635) (lf 6936714439023520940044) (lf 876635) (lf 876635)) (lf 139104127639781) (lf 3244369)) (node (node (lf 4094042125) (lf 126457259884646) (lf 4094042125) (lf 4094042125)) (node (lf 6510256153) (lf 127554355527716) (lf 6510256153) (lf 6510256153)) (lf 8121131109) (lf 14228676692))) (node (node (node (lf 13356032135) (lf 98966515908636) (lf 13356032135) (lf 13356032135)) (node (lf 16711622837) (lf 936847139119169562) (lf 16711622837) (lf 16711622837)) (node (lf 8657838175) (lf 8707655926492527198244) (lf 8657838175) (lf 8657838175)) (lf 70927023825007)) (node (node (lf 1946378253) (lf 7084252369413516525592) (lf 1946378253) (lf 1946378253)) (node (lf 17114325179) (lf 8707655911099364409352) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 9445777921807710224476) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195149)) (node (node (lf 11745419399) (lf 1035913683719208988) (lf 11745419399) (lf 11745419399)) (node (lf 184725470322766) (lf 7305757406889440149516) (lf 184725470322766) (lf 184725470322766)) (lf 140203773485231) (lf 3318163)) (node (node (lf 1071961176731410598) (lf 1117019159479058534) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967087323) (lf 122058407919676) (lf 14967087323) (lf 14967087323)) (lf 16443547861) (lf 1135014318951071772))) (node (node (node (lf 147336437276676) (lf 139648580960286) (lf 147336437276676) (lf 147336437276676)) (node (lf 1126004373065261234) (lf 1044949474772582480) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140752589668572) (lf 8191291214212866113584) (lf 140752589668572) (lf 140752589668572)) (lf 9408965512754617893054)) (node (node (lf 120958896808090) (lf 864774698855563288) (lf 120958896808090) (lf 120958896808090)) (node (lf 1153027620231151800) (lf 9445723832432693313544) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13282160193960349040680) (lf 3375413)) (node (node (lf 128104447402149) (lf 1035920280788975656) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430134419) (lf 8781587004781436207116) (lf 14430134419) (lf 14430134419)) (lf 70926084186217) (lf 3441009)) (node (node (lf 105564995961000) (lf 1153057303420731400) (lf 105564995961000) (lf 105564995961000)) (node (lf 123709890978005) (lf 140751448047696) (lf 123709890978005) (lf 123709890978005)) (lf 141303956185273) (lf 1144021520219095098)))) (node (node (node (node (lf 1597587) (lf 125357412712548) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123072213014) (lf 1044912086343639052) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424664186958) (lf 8191093043734633545754) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 2072701)) (node (node (lf 10671546515) (lf 126456722931776) (lf 10671546515) (lf 10671546515)) (node (lf 106115557187765) (lf 8559919828922833928200) (lf 106115557187765) (lf 106115557187765)) (node (lf 107598678076773038304280612) (lf 8191345269503022563398) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70926620958785)) (node (node (lf 1335331) (lf 9371909843336049639448) (lf 1335331) (lf 1335331)) (node (lf 128107132035271) (lf 140746884644876) (lf 128107132035271) (lf 128107132035271)) (lf 16040960235) (lf 3342661)) (node (node (lf 499761) (lf 1116998268758130752) (lf 499761) (lf 499761)) (node (lf 1108007568553951430) (lf 114359544709146) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023651) (lf 3359103))) (node (node (node (lf 2617319431) (lf 102264782405656) (lf 2617319431) (lf 2617319431)) (node (lf 1515577) (lf 13960110160) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479582) (lf 8707800036183045177370) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304224522429)) (node (node (lf 10404368998033204142098) (lf 125359358771296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592303) (lf 6493947543058389352456) (lf 4362592303) (lf 4362592303)) (node (lf 61029808365639) (lf 8781650092559614853200) (lf 61029808365639) (lf 61029808365639)) (lf 1157563659344150720)) (node (node (lf 1026919682362613922) (lf 8264898035527627112476) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1925339) (lf 8191093036038052151308) (lf 1925339) (lf 1925339)) (lf 138554371817700) (lf 3162451)) (node (node (lf 7315169293) (lf 8265105231896812109908) (lf 7315169293) (lf 7315169293)) (node (lf 1549291054145634328) (lf 103365904662576) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8389566549) (lf 15436636262))) (node (node (node (lf 9740061028098481635332) (lf 116558702215196) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12416524441) (lf 1112510065246175268) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313297) (lf 8781496945983028166692) (lf 70925010313297) (lf 70925010313297)) (lf 115457138711704186634616894)) (node (node (lf 51129237069837) (lf 8412526029114077249560) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581121) (lf 8781496930589865377800) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 8781713150650979549278) (lf 1908841) (lf 1908841)) (lf 3162395)) (node (node (lf 26940786663433) (lf 9298275991627431346204) (lf 26940786663433) (lf 26940786663433)) (node (lf 15034097864) (lf 8781496932788888633356) (lf 15034097864) (lf 15034097864)) (lf 139654017663150) (lf 3359079)) (node (node (lf 35737416622121) (lf 1144052852273938544) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070931) (lf 140750105870396) (lf 14967070931) (lf 14967070931)) (lf 991351) (lf 1026927928699289640))) (node (node (node (lf 1278093) (lf 123156577386536) (lf 1278093) (lf 1278093)) (node (lf 1548349) (lf 1112519964743286878) (lf 1548349) (lf 1548349)) (node (lf 6913040483) (lf 8191345257408394657840) (lf 6913040483) (lf 6913040483)) (lf 70927023841377)) (node (node (lf 1302559) (lf 954873082366558232) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 8781695088973470040072) (lf 1630403) (lf 1630403)) (lf 128108608430249) (lf 3359031)) (node (node (lf 97318121808009) (lf 1008916279371497518) (lf 97318121808009) (lf 97318121808009)) (node (lf 696403) (lf 8707854071681992327180) (lf 696403) (lf 696403)) (lf 62129722499121) (lf 3391859)) (node (node (lf 1482931) (lf 16577036300) (lf 1482931) (lf 1482931)) (node (lf 139103322218709) (lf 130856648556636) (lf 139103322218709) (lf 139103322218709)) (lf 1121531563521933496) (lf 107215269527616))))) (node (node (node (node (node (lf 155653) (lf 123158725681248) (lf 155653) (lf 155653)) (node (lf 11363716799950966136882) (lf 846775145632071692) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1008927827197329564) (lf 140752387571806) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8523833403)) (node (node (lf 1425566) (lf 11677859886) (lf 1425566) (lf 1425566)) (node (lf 68723570860085) (lf 1112519965682810988) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772475619) (lf 8707863098672456384560) (lf 15772475619) (lf 15772475619)) (lf 70927023743073)) (node (node (lf 14966579351) (lf 7896161310237346398232) (lf 14966579351) (lf 14966579351)) (node (lf 21744091140) (lf 84671790792716) (lf 21744091140) (lf 21744091140)) (lf 1117020816129425576) (lf 3350935)) (node (node (lf 101716705222793) (lf 9298023803242437673012) (lf 101716705222793) (lf 101716705222793)) (node (lf 16376307922) (lf 8781650055176219508748) (lf 16376307922) (lf 16376307922)) (lf 111225898279995991999184976) (lf 3408249))) (node (node (node (lf 2483101701) (lf 1117019164512288870) (lf 2483101701) (lf 2483101701)) (node (lf 2023609) (lf 1112518859728715788) (lf 2023609) (lf 2023609)) (node (lf 140202833862875) (lf 8117360110635189665818) (lf 140202833862875) (lf 140202833862875)) (lf 114852675792889672658419772)) (node (node (lf 1253401) (lf 15034024032) (lf 1253401) (lf 1253401)) (node (lf 106115557138589) (lf 90169080578056) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307766132901) (lf 8781650087062056714310) (lf 130307766132901) (lf 130307766132901)) (lf 141304358969569)) (node (node (lf 3557105701) (lf 8486529178191163850776) (lf 3557105701) (lf 3557105701)) (node (lf 114362699792520) (lf 8117261023746805940236) (lf 114362699792520) (lf 114362699792520)) (lf 1126030764565946594) (lf 3342663)) (node (node (lf 892965) (lf 1117009269243183188) (lf 892965) (lf 892965)) (node (lf 6510272597) (lf 140747824168986) (lf 6510272597) (lf 6510272597)) (lf 2056371) (lf 13087522846))) (node (node (node (lf 10134560903) (lf 123155503644696) (lf 10134560903) (lf 10134560903)) (node (lf 4362543145) (lf 15570722920) (lf 4362543145) (lf 4362543145)) (node (lf 53332690051153) (lf 8781713113267584204826) (lf 53332690051153) (lf 53332690051153)) (lf 9445872513900345131228)) (node (node (lf 102814874558611) (lf 15435956326) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341855) (lf 7674584199774221926408) (lf 8523341855) (lf 8523341855)) (node (lf 128108608643271) (lf 9445795929609149972560) (lf 128108608643271) (lf 128108608643271)) (lf 3178761)) (node (node (lf 3154452519) (lf 8265006121918684200988) (lf 3154452519) (lf 3154452519)) (node (lf 6375989319) (lf 7305703363693911605260) (lf 6375989319) (lf 6375989319)) (lf 62129856897071) (lf 3195229)) (node (node (lf 11879702695) (lf 1135030259722092640) (lf 11879702695) (lf 11879702695)) (node (lf 6241869907) (lf 127555160834096) (lf 6241869907) (lf 6241869907)) (lf 16980582645) (lf 109964250251288))) (node (node (node (lf 756688309476966532) (lf 136349911810076) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4094124059) (lf 936857586157355078) (lf 4094124059) (lf 4094124059)) (node (lf 8657838161) (lf 8707854084876131860516) (lf 8657838161) (lf 8657838161)) (lf 140204578824415)) (node (node (lf 51131384569869) (lf 7896044216647034552344) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241712) (lf 8191291192222633558024) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129454243881) (lf 9445804950002544263272) (lf 62129454243881) (lf 62129454243881)) (lf 3375401)) (node (node (lf 89464347826477860678582308) (lf 1008916278968844328) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5839167571) (lf 8707754992490189996044) (lf 5839167571) (lf 5839167571)) (lf 62129856946257) (lf 3309933)) (node (node (lf 7583834161) (lf 846775145363636232) (lf 7583834161) (lf 7583834161)) (node (lf 9224371956933029675162) (lf 130855172161606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2089207) (lf 107214061568046)))) (node (node (node (node (lf 1204357) (lf 116561319690324) (lf 1204357) (lf 1204357)) (node (lf 846777897163571364) (lf 936847138179645452) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1826911) (lf 130857722298476) (lf 1826911) (lf 1826911)) (lf 16980598971)) (node (node (lf 14161240211) (lf 138550545711156) (lf 14161240211) (lf 14161240211)) (node (lf 35738221977629) (lf 5682227753418909384712) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047258211) (lf 8117459208518689669180) (lf 7047258211) (lf 7047258211)) (lf 70926889590881)) (node (node (lf 6510092317) (lf 954846691403137048) (lf 6510092317) (lf 6510092317)) (node (lf 1468220762757849094) (lf 108861046964236) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1925227) (lf 3522881)) (node (node (lf 8560118009301034123428) (lf 1008916280579457088) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839151175) (lf 9445777877827245113356) (lf 5839151175) (lf 5839151175)) (lf 111830139851395718072385586) (lf 3539321))) (node (node (node (lf 303109) (lf 138551552344176) (lf 303109) (lf 303109)) (node (lf 1564839) (lf 1153057303689166860) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 8560136011600552755226) (lf 140202833862815) (lf 140202833862815)) (lf 139105067180253)) (node (node (lf 10268885128) (lf 17047289982) (lf 10268885128) (lf 10268885128)) (node (lf 864795044787683484) (lf 114358336749576) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 9003074085041039229092) (lf 9445777909713082318918) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304224751809)) (node (node (lf 125905424130211) (lf 9150620972045170425880) (lf 125905424130211) (lf 125905424130211)) (node (lf 127557309112456) (lf 8781343810401557757964) (lf 127557309112456) (lf 127557309112456)) (lf 8389533805) (lf 3293515)) (node (node (lf 4094042149) (lf 123158725001312) (lf 4094042149) (lf 4094042149)) (node (lf 6510272537) (lf 114360215797796) (lf 6510272537) (lf 6510272537)) (lf 9224480056518695862450) (lf 13087752250))) (node (node (node (lf 1368199) (lf 138548666662936) (lf 1368199) (lf 1368199)) (node (lf 8120639513) (lf 16577822828) (lf 8120639513) (lf 8120639513)) (node (lf 794719) (lf 7674638258362913259556) (lf 794719) (lf 794719)) (lf 9335178535360133824700)) (node (node (lf 981886983818403986) (lf 138555109113976) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114341567) (lf 9445471630853560107016) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 9445732885811436437596) (lf 131407143526599) (lf 131407143526599)) (lf 3293449)) (node (node (lf 15503532199) (lf 9150593952646429409308) (lf 15503532199) (lf 15503532199)) (node (lf 62128917192783) (lf 8560081960708442816524) (lf 62128917192783) (lf 62128917192783)) (lf 110621361578709332567638062) (lf 3162463)) (node (node (lf 16040468655) (lf 1035953266137808996) (lf 16040468655) (lf 16040468655)) (node (lf 8255168603) (lf 108864268189756) (lf 8255168603) (lf 8255168603)) (lf 16980549861) (lf 878304192388087836))) (node (node (node (lf 900812294652502150) (lf 117658348077086) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 138001394393243) (lf 1153030368271532102) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345474257) (lf 8117459201921619902512) (lf 141302345474257) (lf 141302345474257)) (lf 9445881521099734106302)) (node (node (lf 121508719730829) (lf 9371783742546483036184) (lf 121508719730829) (lf 121508719730829)) (node (lf 141300197695665) (lf 8560280116893024223240) (lf 141300197695665) (lf 141300197695665)) (lf 66527500738601) (lf 3440943)) (node (node (lf 89464347826477860678565896) (lf 8486529186987256873000) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14698586323) (lf 8191291194421656813580) (lf 14698586323) (lf 14698586323)) (lf 70926084202577) (lf 3260783)) (node (node (lf 105564995961000) (lf 1062947927477813256) (lf 105564995961000) (lf 105564995961000)) (node (lf 12839366271999406669852) (lf 127557308317776) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658034793) (lf 1116999922052169780)))) (node (node (node (node (lf 1335431) (lf 123158389456992) (lf 1335431) (lf 1335431)) (node (lf 1098981675319574692) (lf 999876089398845452) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 69825364451415) (lf 6936714446720102334490) (lf 69825364451415) (lf 69825364451415)) (lf 16846250171)) (node (node (lf 10671562903) (lf 13423345728) (lf 10671562903) (lf 10671562903)) (node (lf 4094074909) (lf 7305541231908302716936) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 8781641074365243818044) (lf 7047258149) (lf 7047258149)) (lf 70926889394241)) (node (node (lf 1297089473536049180) (lf 8265105198911463276568) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 963880284776317062) (lf 127552744914956) (lf 963880284776317062) (lf 963880284776317062)) (lf 8255299691) (lf 3227973)) (node (node (lf 8560118009301034107016) (lf 9298167925027583557696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 122609976631447) (lf 90170288537626) (lf 122609976631447) (lf 122609976631447)) (lf 2007251) (lf 3391869))) (node (node (node (lf 90169349832837) (lf 85772107743256) (lf 90169349832837) (lf 90169349832837)) (node (lf 2023591) (lf 12013928496) (lf 2023591) (lf 2023591)) (node (lf 140202699579551) (lf 8560181047596826542106) (lf 140202699579551) (lf 140202699579551)) (lf 141304224719069)) (node (node (lf 12349284488) (lf 136353669906516) (lf 12349284488) (lf 12349284488)) (node (lf 1135011022429913244) (lf 129751499767816) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1099008067021611172) (lf 8191345275000580702288) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 1157564759124410560)) (node (node (lf 125905424130181) (lf 9298275989428408090648) (lf 125905424130181) (lf 125905424130181)) (node (lf 181426532859982) (lf 7305649320498383061004) (lf 181426532859982) (lf 181426532859982)) (lf 138554371817700) (lf 3260753)) (node (node (lf 7315365937) (lf 1117019164847833190) (lf 7315365937) (lf 7315365937)) (node (lf 8120868889) (lf 129753378816036) (lf 8120868889) (lf 8120868889)) (lf 8121131093) (lf 14362894422))) (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (node (lf 12953526441) (lf 990890334647713818) (lf 12953526441) (lf 12953526441)) (node (lf 6510321745) (lf 7305757420083579682852) (lf 6510321745) (lf 6510321745)) (lf 70927023726687)) (node (node (lf 4093878299) (lf 900805697581842456) (lf 4093878299) (lf 4093878299)) (node (lf 12819226783) (lf 7305757404690416893960) (lf 12819226783) (lf 12819226783)) (node (lf 9076843046387410583718) (lf 9445795936206219739228) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244301)) (node (node (lf 15503581351) (lf 9150620974244193681436) (lf 15503581351) (lf 15503581351)) (node (lf 1513271053890756686) (lf 8117414146134136815628) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 140203773452463) (lf 3375461)) (node (node (lf 1450033) (lf 1144040757645934694) (lf 1450033) (lf 1450033)) (node (lf 14832853203) (lf 127555966140476) (lf 14832853203) (lf 14832853203)) (lf 16443547829) (lf 107212987826206))) (node (node (node (lf 10470137988) (lf 95668786282536) (lf 10470137988) (lf 10470137988)) (node (lf 9224227824150620029082) (lf 1112518865097424988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564942032) (lf 8560226095687728234544) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 2105473)) (node (node (lf 990895282651873420) (lf 9150449835259330035736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151792) (lf 8707863076682223829000) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 128108608659657) (lf 3391797)) (node (node (lf 97318121824393) (lf 9150620980841263448104) (lf 97318121824393) (lf 97318121824393)) (node (lf 14698569875) (lf 9445669791436188024844) (lf 14698569875) (lf 14698569875)) (lf 62129722695761) (lf 3457393)) (node (node (lf 12886352040) (lf 9395658764) (lf 12886352040) (lf 12886352040)) (node (lf 139103322218715) (lf 122060555403356) (lf 139103322218715) (lf 139103322218715)) (lf 1153058410315284712) (lf 109964250579008)))) (node (node (node (node (lf 1597603) (lf 1117018065000661092) (lf 1597603) (lf 1597603)) (node (lf 1515699) (lf 1044933529236733964) (lf 1515699) (lf 1515699)) (node (lf 105784551419033653416149022) (lf 8707601877799440515098) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889607277)) (node (node (lf 14429642899) (lf 12885819456) (lf 14429642899) (lf 14429642899)) (node (lf 106115557187741) (lf 8707493781512778776584) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307766132963) (lf 8560280150977884684358) (lf 130307766132963) (lf 130307766132963)) (lf 70926084087873)) (node (node (lf 11208532131) (lf 1008889886931681304) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 6493947545257412608012) (lf 114912455614601) (lf 114912455614601)) (lf 15906726115) (lf 3162439)) (node (node (lf 401421) (lf 1135012667536048192) (lf 401421) (lf 401421)) (node (lf 1108007568553951382) (lf 120956614574106) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023635) (lf 3383707))) (node (node (node (lf 4764803079) (lf 105563317338136) (lf 4764803079) (lf 4764803079)) (node (lf 4362543157) (lf 16577593424) (lf 4362543157) (lf 4362543157)) (node (lf 1144037465621446814) (lf 8560280126788628873242) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 139104664527069)) (node (node (lf 10404369013426501156891) (lf 15033303136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362592287) (lf 6936669400828223897608) (lf 4362592287) (lf 4362592287)) (node (lf 61029808136231) (lf 9445732879214366670928) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)) (node (node (lf 1026913085091496068) (lf 8486258964412544385052) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15705260226) (lf 8560027917512914272268) (lf 15705260226) (lf 15705260226)) (lf 16913375460) (lf 3211609)) (node (node (lf 7315365901) (lf 9150548947436481200212) (lf 7315365901) (lf 7315365901)) (node (lf 1549304248956272664) (lf 108863462883376) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 8389566517) (lf 1597552))) (node (node (node (lf 1188972293469052934) (lf 117658213859356) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 16711622825) (lf 1112511164757819428) (lf 16711622825) (lf 16711622825)) (node (lf 6510321745) (lf 8117459195324550135844) (lf 6510321745) (lf 6510321745)) (lf 115457138711701987074490430)) (node (node (lf 51131384569883) (lf 8486313005409049673752) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362575921) (lf 8707754990291166740488) (lf 4362575921) (lf 4362575921)) (node (lf 62129454243941) (lf 9445795937305731367006) (lf 62129454243941) (lf 62129454243941)) (lf 3277083)) (node (node (lf 26940786647049) (lf 900815594260381736) (lf 26940786647049) (lf 26940786647049)) (node (lf 15034097864) (lf 7674737324360576057356) (lf 15034097864) (lf 15034097864)) (lf 139654017630382) (lf 3408231)) (node (node (lf 62125695688745) (lf 806221308240166920) (lf 62125695688745) (lf 62125695688745)) (node (lf 16846151899) (lf 114362497499206) (lf 16846151899) (lf 16846151899)) (lf 1040503) (lf 107213658914856))) (node (node (node (lf 10470137988) (lf 125355600674856) (lf 10470137988) (lf 10470137988)) (node (lf 35738222026805) (lf 1112518865902731368) (lf 35738222026805) (lf 35738222026805)) (node (lf 7181492323) (lf 8560280138883256778800) (lf 7181492323) (lf 7181492323)) (lf 70927023841345)) (node (node (lf 6375596059) (lf 963880281621315608) (lf 6375596059) (lf 6375596059)) (node (lf 1728707) (lf 9445777875628221857800) (lf 1728707) (lf 1728707)) (lf 136904835899593) (lf 3408183)) (node (node (lf 128104984289445) (lf 1026930677881012270) (lf 128104984289445) (lf 128104984289445)) (node (lf 761941) (lf 8781641047976964751372) (lf 761941) (lf 761941)) (lf 70926084153425) (lf 3473779)) (node (node (lf 1532083) (lf 806229005090111500) (lf 1532083) (lf 1532083)) (node (lf 123709890928797) (lf 140752253354076) (lf 123709890928797) (lf 123709890928797)) (lf 1153058410315186360) (lf 1116999922857476160))))) (node (node (node (node (node (lf 286725) (lf 13423370352) (lf 286725) (lf 286725)) (node (lf 11363716797751741530148) (lf 1112492471449255948) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1135030266232520860) (lf 129757942218856) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17114833147)) (node (node (lf 11678236806) (lf 102266661453876) (lf 11678236806) (lf 11678236806)) (node (lf 4094124061) (lf 1153057310131617900) (lf 4094124061) (lf 4094124061)) (node (lf 15504007331) (lf 8781650074967428808752) (lf 15504007331) (lf 15504007331)) (lf 70927023743041)) (node (node (lf 14966841503) (lf 8265096191712208519192) (lf 14966841503) (lf 14966841503)) (node (lf 178127595274244) (lf 90169349013516) (lf 178127595274244) (lf 178127595274244)) (lf 1049465172316979368) (lf 3375425)) (node (node (lf 128105521225897) (lf 954873084245606452) (lf 128105521225897) (lf 128105521225897)) (node (lf 134155184283858) (lf 9445732841830971326476) (lf 134155184283858) (lf 134155184283858)) (lf 111225898279995991730552880) (lf 3424633))) (node (node (node (lf 73733) (lf 1135033563021803622) (lf 73733) (lf 73733)) (node (lf 1564851) (lf 1071955127001006092) (lf 1564851) (lf 1564851)) (node (lf 123710025195679) (lf 8191147086930162090010) (lf 123710025195679) (lf 123710025195679)) (lf 114852675792889672658288700)) (node (node (lf 1677910025) (lf 1638512) (lf 1677910025) (lf 1677910025)) (node (lf 139101174472885) (lf 96766150443016) (lf 139101174472885) (lf 139101174472885)) (node (lf 134705812644005) (lf 9445732873716808532038) (lf 134705812644005) (lf 134705812644005)) (lf 141304358969537)) (node (node (lf 6778331173) (lf 1026904285441196056) (lf 6778331173) (lf 6778331173)) (node (lf 1044949476249747592) (lf 8191048000041778364428) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1941613) (lf 3162443)) (node (node (lf 499725) (lf 1144030867007455316) (lf 499725) (lf 499725)) (node (lf 8120885333) (lf 96768029491236) (lf 8120885333) (lf 8120885333)) (lf 1859795) (lf 13087604776))) (node (node (node (lf 11208302727) (lf 126454038577176) (lf 11208302727) (lf 11208302727)) (node (lf 8120705081) (lf 15838576691) (lf 8120705081) (lf 8120705081)) (node (lf 6510338141) (lf 9445795899922336022554) (lf 6510338141) (lf 6510338141)) (lf 9445872513900345131196)) (node (node (lf 120409073901723) (lf 16643981424) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575611) (lf 8117306057544056471560) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 8560289170271767347292) (lf 131407277777095) (lf 131407277777095)) (lf 3211529)) (node (node (lf 6912548903) (lf 8265096193911231774748) (lf 6912548903) (lf 6912548903)) (node (lf 7449731143) (lf 7674638245168773726220) (lf 7449731143) (lf 7449731143)) (lf 69826572574767) (lf 3244381)) (node (node (lf 131403519221927) (lf 9298276029010826690656) (lf 131403519221927) (lf 131403519221927)) (node (lf 8255152219) (lf 129754184122416) (lf 8255152219) (lf 8255152219)) (lf 16712114405) (lf 954870333587488792))) (node (node (node (lf 900803497552822404) (lf 138548935098396) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 94905178124558541550665754) (lf 1112510067527876678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212113) (lf 9445723847825856102436) (lf 123710025212113) (lf 123710025212113)) (lf 140204578824383)) (node (node (lf 103914386186381) (lf 8264979098121896673304) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197744817) (lf 8707800026287440527368) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500754985) (lf 9445804952201567518828) (lf 66527500754985) (lf 66527500754985)) (lf 3408169)) (node (node (lf 89464347790445215167578120) (lf 1035937876733116456) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 6107603027) (lf 8781541968785162420236) (lf 6107603027) (lf 6107603027)) (lf 70926084202601) (lf 3162479)) (node (node (lf 62126769446953) (lf 891811141637423112) (lf 62126769446953) (lf 62126769446953)) (node (lf 1810525) (lf 140750776959046) (lf 1810525) (lf 1810525)) (lf 2023655) (lf 878307492533633076)))) (node (node (node (node (lf 1335429) (lf 1135023667417153620) (lf 1335429) (lf 1335429)) (node (lf 9002857885867424759972) (lf 1112503466565697548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701911) (lf 140753327095916) (lf 69825498701911) (lf 69825498701911)) (lf 17114816747)) (node (node (lf 945853788618670227) (lf 105565599039546) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 68723839311925) (lf 6051162634893771505672) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315693667) (lf 8560181066288524214332) (lf 7315693667) (lf 7315693667)) (lf 70926889590849)) (node (node (lf 6510092313) (lf 9150539907251877609496) (lf 6510092313) (lf 6510092313)) (node (lf 1468229558850871302) (lf 114358605185036) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 7449976939) (lf 3547567)) (node (node (lf 8560081976655523119240) (lf 109964048597056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6376054855) (lf 8781713105571002810380) (lf 6376054855) (lf 6376054855)) (lf 2023669) (lf 3187075))) (node (node (node (lf 9463472261) (lf 139651063988336) (lf 9463472261) (lf 9463472261)) (node (lf 1564823) (lf 12013748250) (lf 1564823) (lf 1564823)) (node (lf 140202699612375) (lf 8781496940485470027802) (lf 140202699612375) (lf 140202699612375)) (lf 139105067180221)) (node (node (lf 12349284502) (lf 117661971955796) (lf 12349284502) (lf 12349284502)) (node (lf 1135012671898730676) (lf 120955406614536) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1062977070778040484) (lf 8781713137456840015942) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304224555201)) (node (node (lf 125906229436579) (lf 1116976278525575192) (lf 125906229436579) (lf 125906229436579)) (node (lf 745551) (lf 9445426597056309575692) (lf 745551) (lf 745551)) (lf 8389501029) (lf 3178833)) (node (node (lf 3288637453) (lf 1117015866312949856) (lf 3288637453) (lf 3288637453)) (node (lf 8120885273) (lf 120957285662756) (lf 8120885273) (lf 8120885273)) (lf 2007157) (lf 13087801408))) (node (node (node (lf 1630343) (lf 139648178307096) (lf 1630343) (lf 1630343)) (node (lf 12953526453) (lf 15973376110) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329681) (lf 8117360116132747804708) (lf 70925010329681) (lf 70925010329681)) (lf 9445872510601273245884)) (node (node (lf 981886983952621714) (lf 139654620758136) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325103) (lf 7674638242969750470664) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 8707908158857985982556) (lf 131407143297191) (lf 131407143297191)) (lf 3326217)) (node (node (lf 11745419427) (lf 9298167905236374257692) (lf 11745419427) (lf 11745419427)) (node (lf 1513271053890756686) (lf 8707655913298387664908) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 110621361578709332299202606) (lf 3211615)) (node (node (lf 16040452263) (lf 9150621013826612281444) (lf 16040452263) (lf 16040452263)) (node (lf 6376087579) (lf 114361826410556) (lf 6376087579) (lf 6376087579)) (lf 16980549845) (lf 107212853608476))) (node (node (node (lf 900812294652502148) (lf 123155906297886) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 138001528610971) (lf 1153057307581481030) (lf 138001528610971) (lf 138001528610971)) (node (lf 1153045214564942032) (lf 8191246178216592326704) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445881521099733975230)) (node (node (lf 103364630364300) (lf 7822284261949826400280) (lf 103364630364300) (lf 103364630364300)) (node (lf 869299194305118384) (lf 8707854069482969071624) (lf 869299194305118384) (lf 869299194305118384)) (lf 66528037642281) (lf 3457327)) (node (node (lf 97318121824421) (lf 1026913081534218280) (lf 97318121824421) (lf 97318121824421)) (node (lf 14295916691) (lf 8560226075896518934540) (lf 14295916691) (lf 14295916691)) (lf 70926084202545) (lf 3285391)) (node (node (lf 11879694504) (lf 1071955126732570632) (lf 11879694504) (lf 11879694504)) (node (lf 12839492374438441861148) (lf 129756331606096) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 113643749955258445950943288) (lf 1135014320561684532)))) (node (node (node (node (lf 1597575) (lf 1135030264486920288) (lf 1597575) (lf 1597575)) (node (lf 466983) (lf 999876091076919308) (lf 466983) (lf 466983)) (node (lf 69825364418639) (lf 7305649328194964455450) (lf 69825364418639) (lf 69825364418639)) (lf 16846119099)) (node (node (lf 10268893319) (lf 117660629778496) (lf 10268893319) (lf 10268893319)) (node (lf 8389107765) (lf 8117197971152999383048) (lf 8389107765) (lf 8389107765)) (node (lf 7852630117) (lf 8191291226307494019142) (lf 7852630117) (lf 7852630117)) (lf 70926621089889)) (node (node (lf 1297089473536049176) (lf 963853890657894424) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1035937878814244998) (lf 129751768203276) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 909419) (lf 3260741)) (node (node (lf 1342130966965370914) (lf 9371954901322555981888) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 118211661586583) (lf 103364428267546) (lf 118211661586583) (lf 118211661586583)) (lf 2007219) (lf 3416479))) (node (node (node (lf 1105927) (lf 92369177608216) (lf 1105927) (lf 1105927)) (node (lf 2023575) (lf 12617932860) (lf 2023575) (lf 2023575)) (node (lf 1144037465621479638) (lf 8707755000186771390490) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304224653533)) (node (node (lf 50029859676187) (lf 123159664394326) (lf 50029859676187) (lf 50029859676187)) (node (lf 1135012671898681500) (lf 130851011411976) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1892455) (lf 9445723872015111913552) (lf 1892455) (lf 1892455)) (lf 1157564759124213952)) (node (node (lf 125906229436549) (lf 9372062965723380514840) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794243) (lf 7674584201973245181964) (lf 1794243) (lf 1794243)) (lf 15906717924) (lf 3293521)) (node (node (lf 7315267597) (lf 136352864600176) (lf 7315267597) (lf 7315267597)) (node (lf 8120967193) (lf 130852890460196) (lf 8120967193) (lf 8120967193)) (lf 8121131061) (lf 15033983072))) (node (node (node (lf 1188963496369373188) (lf 105563585773596) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12953526425) (lf 1112518860668239898) (lf 12953526425) (lf 12953526425)) (node (lf 8657838173) (lf 8117414159328276348964) (lf 8657838173) (lf 8657838173)) (lf 70927023726655)) (node (node (lf 6241361947) (lf 7822176175558769311768) (lf 6241361947) (lf 6241361947)) (node (lf 17114325167) (lf 8117414143935113560072) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266164902) (lf 8707908159957497610334) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260685)) (node (node (lf 8486285992611741450374) (lf 1116978477548830748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513271053890756686) (lf 8191201122429109239820) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 139654017663206) (lf 3391845)) (node (node (lf 3288719401) (lf 1135043453861691504) (lf 3288719401) (lf 3288719401)) (node (lf 16846135515) (lf 129754989428796) (lf 16846135515) (lf 16846135515)) (lf 16443416757) (lf 878300894658461736))) (node (node (node (lf 10470137988) (lf 105564391079976) (lf 10470137988) (lf 10470137988)) (node (lf 1126003273486450842) (lf 1153057309057876060) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140752589668560) (lf 8707800048277673082928) (lf 140752589668560) (lf 140752589668560)) (lf 70927023841401)) (node (node (lf 990895282651873420) (lf 9298023787849274884120) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231119024) (lf 8781650052977196253192) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 128108608659625) (lf 3424565)) (node (node (lf 128104984289447) (lf 1116985074618597416) (lf 128104984289447) (lf 128104984289447)) (node (lf 8043744303020015894674) (lf 8191345237617185357836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 70926084186193) (lf 3482023)) (node (node (lf 434227) (lf 12013633548) (lf 434227) (lf 434227)) (node (lf 123709890977949) (lf 127558113624156) (lf 123709890977949) (lf 123709890977949)) (lf 9445854497302812360888) (lf 1026927930309902400)))) (node (node (node (node (lf 873787397950718084) (lf 1135032463510175844) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1564857) (lf 1044912087350706188) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664121374) (lf 8781388854094412939290) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889492541)) (node (node (lf 10671546503) (lf 136352327729216) (lf 10671546503) (lf 10671546503)) (node (lf 139101174472891) (lf 8781280757807751200776) (lf 139101174472891) (lf 139101174472891)) (node (lf 128108474425509) (lf 8707854103567829532742) (lf 128108474425509) (lf 128108474425509)) (lf 141304359002361)) (node (node (lf 15235063971) (lf 9150593950447406153752) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147913) (lf 6936669403027247153164) (lf 128106595147913) (lf 128106595147913)) (lf 16846266603) (lf 3211591)) (node (node (lf 892977) (lf 9298276011418640646208) (lf 892977) (lf 892977)) (node (lf 1108003719927611542) (lf 122056126218266) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023603) (lf 3473791))) (node (node (node (lf 4764917767) (lf 13423018008) (lf 4764917767) (lf 4764917767)) (node (lf 3825639465) (lf 14765416540) (lf 3825639465) (lf 3825639465)) (node (lf 1144036915530088606) (lf 8707854079378573721626) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 139104664527037)) (node (node (lf 87421711769747) (lf 136354475212896) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523358271) (lf 7674539163777948139528) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563847118798886) (lf 8707908152260916215888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3318163)) (node (node (lf 8412526037914533249156) (lf 756690506821730332) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436465223) (lf 8707601870102859120652) (lf 5436465223) (lf 5436465223)) (lf 1957999) (lf 3227993)) (node (node (lf 1433647) (lf 9150593983432754987092) (lf 1433647) (lf 1433647)) (node (lf 1549304248956256280) (lf 114361021104176) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 7852564565) (lf 16644595832))) (node (node (node (lf 1188972293469052932) (lf 123155772080156) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16711622809) (lf 1112518861339328548) (lf 16711622809) (lf 16711622809)) (node (lf 8657838161) (lf 8707755005684329529380) (lf 8657838161) (lf 8657838161)) (lf 141304358985967)) (node (node (lf 4093878285) (lf 810731503327019032) (lf 4093878285) (lf 4093878285)) (node (lf 70922862567473) (lf 8781541966586139164680) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500755045) (lf 9445804944504986124382) (lf 66527500755045) (lf 66527500755045)) (lf 3211553)) (node (node (lf 57727649128485) (lf 900822191330246696) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712328) (lf 8117459182130410602508) (lf 1712328) (lf 1712328)) (lf 1144045712696983726) (lf 3424615)) (node (node (lf 62126769446959) (lf 1112466082901360648) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967070875) (lf 120959567364166) (lf 14967070875) (lf 14967070875)) (lf 974951) (lf 1116999921246863400))) (node (node (node (lf 11745353863) (lf 126455112319016) (lf 11745353863) (lf 11745353863)) (node (lf 4362575931) (lf 1112519965414375528) (lf 4362575931) (lf 4362575931)) (node (lf 15504023779) (lf 8707854091473201627184) (lf 15504023779) (lf 15504023779)) (lf 70927023808625)) (node (node (lf 10671579287) (lf 1008916277895102488) (lf 10671579287) (lf 10671579287)) (node (lf 1859779) (lf 8781713103371979554824) (lf 1859779) (lf 1859779)) (lf 136904835899561) (lf 3424567)) (node (node (lf 101716168319113) (lf 109962840637486) (lf 101716168319113) (lf 101716168319113)) (node (lf 7852499029) (lf 9445723834631716569100) (lf 7852499029) (lf 7852499029)) (lf 70926084153393) (lf 3539315)) (node (node (lf 1466531) (lf 1112473779751305228) (lf 1466531) (lf 1466531)) (node (lf 139103322218653) (lf 127558247841886) (lf 139103322218653) (lf 139103322218653)) (lf 2056315) (lf 1135014321366990912))))) (node (node (node (node (node (lf 155655) (lf 138551888470140) (lf 155655) (lf 155655)) (node (lf 103916265447589) (lf 891811141905858572) (lf 103916265447589) (lf 103916265447589)) (node (lf 1135028616763703452) (lf 130857453863016) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 16980599019)) (node (node (lf 10403111059) (lf 105565196386356) (lf 10403111059) (lf 10403111059)) (node (lf 8389107771) (lf 1153057310265835630) (lf 8389107771) (lf 8389107771)) (node (lf 8634112179769926238370) (lf 8707908134668730171440) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023611969)) (node (node (lf 999903581552459926) (lf 8412670144302153367576) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 96766418878476) (lf 1630279) (lf 1630279)) (lf 1117020816129196200) (lf 3408193)) (node (node (lf 128104984289417) (lf 1008916279774150708) (lf 128104984289417) (lf 128104984289417)) (node (lf 16376365269) (lf 8707908114877520871436) (lf 16376365269) (lf 16376365269)) (lf 111225898279994892218925104) (lf 3449251))) (node (node (node (lf 2483134469) (lf 1144040762276560998) (lf 2483134469) (lf 2483134469)) (node (lf 1466535) (lf 1112519959240359948) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 8560081968405024210970) (lf 140202833862871) (lf 140202833862871)) (lf 141304224768237)) (node (node (lf 3825410057) (lf 16644636792) (lf 3825410057) (lf 3825410057)) (node (lf 139101174472861) (lf 103363220307976) (lf 139101174472861) (lf 139101174472861)) (node (lf 134706081079461) (lf 8707908146763358076998) (lf 134706081079461) (lf 134706081079461)) (lf 141304358772929)) (node (node (lf 55528894308389) (lf 9150611964845915668504) (lf 55528894308389) (lf 55528894308389)) (node (lf 127556839325832) (lf 8559982881516640485388) (lf 127556839325832) (lf 127556839325832)) (lf 68727060930661) (lf 3195211)) (node (node (lf 892989) (lf 1008923977697722454) (lf 892989) (lf 892989)) (node (lf 5839167513) (lf 103365099356196) (lf 5839167513) (lf 5839167513)) (lf 1859763) (lf 13087653934))) (node (node (node (lf 13355786375) (lf 10201464856) (lf 13355786375) (lf 13355786375)) (node (lf 3825541145) (lf 15839158380) (lf 3825541145) (lf 3825541145)) (node (lf 6510338129) (lf 6936768495413189017636) (lf 6510338129) (lf 6510338129)) (lf 9445872513900345000124)) (node (node (lf 981871590655615122) (lf 16912449648) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953575599) (lf 8707601867903835865096) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777063) (lf 8707863122861712195676) (lf 131407277777063) (lf 131407277777063)) (lf 3227913)) (node (node (lf 6912598055) (lf 8486457122796149047324) (lf 6912598055) (lf 6912598055)) (node (lf 7449862223) (lf 8117360102938608271372) (lf 7449862223) (lf 7449862223)) (lf 110621361578709332567834702) (lf 3277149)) (node (node (lf 12819243183) (lf 9372063005305799114848) (lf 12819243183) (lf 12819243183)) (node (lf 6241869851) (lf 130853695766576) (lf 6241869851) (lf 6241869851)) (lf 16712114389) (lf 1035935126880305176))) (node (node (node (lf 900812293645844612) (lf 92369580261406) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105016045559963) (lf 1112518863621029958) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490653) (lf 9445732855025110859812) (lf 141302345490653) (lf 141302345490653)) (lf 140203773386943)) (node (node (lf 121506572230797) (lf 837753101091291160) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557171377) (lf 9445669789237164769288) (lf 106115557171377) (lf 106115557171377)) (lf 66528037642341) (lf 3457321)) (node (node (lf 89464347826474012186542088) (lf 109962437984296) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12470404365078758055954) (lf 9445624755439914237964) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 62129856913489) (lf 3211631)) (node (node (lf 11216124835161333678120) (lf 936847137911209992) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 68725718556701) (lf 120960238452816) (lf 68725718556701) (lf 68725718556701)) (lf 2023639) (lf 1026927929504596020)))) (node (node (node (node (lf 1597573) (lf 1035945575126450262) (lf 1597573) (lf 1597573)) (node (lf 1098981675520925874) (lf 990890333708189708) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332690001951) (lf 140753461313646) (lf 53332690001951) (lf 53332690001951)) (lf 17114816731)) (node (node (lf 5838725143) (lf 123157785346106) (lf 5838725143) (lf 5838725143)) (node (lf 4362575901) (lf 6493884492663606050824) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 8707755018878469062716) (lf 7315726437) (lf 7315726437)) (lf 70926889525345)) (node (node (lf 1297089471254331416) (lf 9298113859841822457880) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 127008023060679) (lf 120955675049996) (lf 127008023060679) (lf 127008023060679)) (lf 893035) (lf 3178821)) (node (node (lf 8560118005452542083208) (lf 1008911877164236864) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5839052823) (lf 9445795892225754628108) (lf 5839052823) (lf 5839052823)) (lf 2056437) (lf 3219847))) (node (node (node (lf 11074084997) (lf 1135043458626453624) (lf 11074084997) (lf 11074084997)) (node (lf 2023615) (lf 16577151002) (lf 2023615) (lf 2023615)) (node (lf 122610245099679) (lf 8117459189826991996954) (lf 122610245099679) (lf 122610245099679)) (lf 139105067049149)) (node (node (lf 101165338640520) (lf 123159530176596) (lf 101165338640520) (lf 101165338640520)) (node (lf 9298023808194401697948) (lf 122054918258696) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099005867797004452) (lf 9445795924111591833670) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141303956119745)) (node (node (lf 99517145063557) (lf 1134990677303492632) (lf 99517145063557) (lf 99517145063557)) (node (lf 876623) (lf 6493992581253686394892) (lf 876623) (lf 876623)) (lf 13429788193594314408036) (lf 3211601)) (node (node (lf 7315267621) (lf 1144037464077221984) (lf 7315267621) (lf 7315267621)) (node (lf 8120967253) (lf 122056797306916) (lf 8120967253) (lf 8120967253)) (lf 8389599349) (lf 1638595))) (node (node (node (lf 13355901063) (lf 92369446043676) (lf 13355901063) (lf 13355901063)) (node (lf 12416622761) (lf 16577839214) (lf 12416622761) (lf 12416622761)) (node (lf 6510338129) (lf 8191147092427720228900) (lf 6510338129) (lf 6510338129)) (lf 2089087)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 8560081958509419560968) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 8781695135152958406748) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178765)) (node (node (lf 15503515811) (lf 9371954881531346681884) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 8781442889593360089100) (lf 184724396580942) (lf 184724396580942)) (lf 131407411994799) (lf 3277151)) (node (node (lf 16040583343) (lf 1117018059967430756) (lf 16040583343) (lf 16040583343)) (node (lf 8255135771) (lf 120958896275516) (lf 8255135771) (lf 8255135771)) (lf 16980549813) (lf 1116999920441557020))) (node (node (node (lf 1155085) (lf 10604118046) (lf 1155085) (lf 1155085)) (node (lf 855787295844221082) (lf 999913478498795600) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709958095056) (lf 8560181059691454447664) (lf 123709958095056) (lf 123709958095056)) (lf 9445881518900173848766)) (node (node (lf 120956816408716) (lf 8412580072309605793816) (lf 120956816408716) (lf 120956816408716)) (node (lf 9445602264933595545776) (lf 8781641045777941495816) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 13282196226605860044900) (lf 3309873)) (node (node (lf 92919941079177) (lf 9150611973642008690728) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698602707) (lf 8707800028486463782924) (lf 14698602707) (lf 14698602707)) (lf 62129856716849) (lf 3309935)) (node (node (lf 12886352046) (lf 1153019920025387016) (lf 12886352046) (lf 12886352046)) (node (lf 12839492374438441811996) (lf 130855843250256) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 136905641238713) (lf 1144021519816441908)))) (node (node (node (node (lf 1335443) (lf 1035953271707844708) (lf 1335443) (lf 1335443)) (node (lf 516135) (lf 1112511163147206668) (lf 516135) (lf 516135)) (node (lf 69825364418591) (lf 8117306067439661121562) (lf 69825364418591) (lf 69825364418591)) (lf 9372081034554964132026)) (node (node (lf 14429659287) (lf 123158187999296) (lf 14429659287) (lf 14429659287)) (node (lf 8389107741) (lf 8190984947447971807240) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 8781587036667273412678) (lf 7315693605) (lf 7315693605)) (lf 70926621089857)) (node (node (lf 1297089473536032792) (lf 9150548914451132366872) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1035945575395639430) (lf 130851279847436) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1007723) (lf 3293509)) (node (node (lf 401445) (lf 9150620994035402981440) (lf 401445) (lf 401445)) (node (lf 122609976533143) (lf 108861986488346) (lf 122609976533143) (lf 122609976533143)) (lf 2056439) (lf 3441021))) (node (node (node (lf 1543577607) (lf 95667712540696) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361316282518) (lf 13289021510) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008928926708973726) (lf 8191291202118238208026) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304224653501)) (node (node (lf 50031738740763) (lf 139652339056726) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592315) (lf 140746616209416) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616135) (lf 8707863116264642429008) (lf 61029942616135) (lf 61029942616135)) (lf 1157564758855778496)) (node (node (lf 810740302977712260) (lf 9372080980121890029592) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1925315) (lf 8117306059743079727116) (lf 1925315) (lf 1925315)) (lf 16913375466) (lf 3342673)) (node (node (lf 4093943821) (lf 139651399532656) (lf 4093943821) (lf 4093943821)) (node (lf 1549304248956272724) (lf 140748495257636) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 8389566565) (lf 15302418532))) (node (node (node (lf 1188972292462395396) (lf 13423050780) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16711688377) (lf 1112497970618089508) (lf 16711688377) (lf 16711688377)) (node (lf 794717) (lf 8707709969688055742500) (lf 794717) (lf 794717)) (lf 115457138711704186634747966)) (node (node (lf 33537051025421) (lf 7822203197156533583896) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325151) (lf 8560136001704948105224) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 9445777922907221852254) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326221)) (node (node (lf 1384489) (lf 1144000075715706908) (lf 1384489) (lf 1384489)) (node (lf 184725470445649) (lf 8560136003903971360780) (lf 184725470445649) (lf 184725470445649)) (lf 131407344877742) (lf 3457381)) (node (node (lf 7583703087) (lf 1144050653250650224) (lf 7583703087) (lf 7583703087)) (node (lf 14832853147) (lf 130854501072956) (lf 14832853147) (lf 14832853147)) (lf 9298276040562678857908) (lf 878307491728326696))) (node (node (node (lf 1155204) (lf 13423149096) (lf 1155204) (lf 1155204)) (node (lf 1126004372998078618) (lf 1112518865231642718) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589652176) (lf 8781587024572645507120) (lf 140752589652176) (lf 140752589652176)) (lf 70927023841393)) (node (node (lf 120958896808076) (lf 9371810764144247308312) (lf 120958896808076) (lf 120958896808076)) (node (lf 1153027620096901296) (lf 9445732839631948070920) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 136904835915977) (lf 3473717)) (node (node (lf 101716705222821) (lf 900825490267832366) (lf 101716705222821) (lf 101716705222821)) (node (lf 1744981) (lf 8560280119092047478796) (lf 1744981) (lf 1744981)) (lf 70926084186161) (lf 3359091)) (node (node (lf 483379) (lf 9396215820) (lf 483379) (lf 483379)) (node (lf 139103053766813) (lf 129757136912476) (lf 139103053766813) (lf 139103053766813)) (lf 1153058410315284664) (lf 1035935129564659776)))) (node (node (node (node (lf 1089541) (lf 1144039662764933220) (lf 1089541) (lf 1089541)) (node (lf 1515687) (lf 1112516660705427468) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424395685918) (lf 9445471640749164757018) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 68726792364093)) (node (node (lf 14429708439) (lf 138551351017536) (lf 14429708439) (lf 14429708439)) (node (lf 139100906021045) (lf 9445363544462503018504) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497681061) (lf 8781641079862801956934) (lf 130307497681061) (lf 130307497681061)) (lf 141304359002337)) (node (node (lf 1017911383462019235) (lf 9298167903037351002136) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 128107132035209) (lf 7305604284502109274124) (lf 128107132035209) (lf 128107132035209)) (lf 16040943843) (lf 3227975)) (node (node (lf 499749) (lf 1008922878186094676) (lf 499749) (lf 499749)) (node (lf 1108007568553853078) (lf 129752707727386) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056419) (lf 13087473688))) (node (node (node (lf 4765048839) (lf 116558433779736) (lf 4765048839) (lf 4765048839)) (node (lf 3825639449) (lf 16577691740) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 8781641055673546145818) (lf 1843297) (lf 1843297)) (lf 139104664395965)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 8781343808202534502408) (lf 8523341883) (lf 8523341883)) (node (lf 108203214755541699262988326) (lf 8781695128555888640080) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3547567)) (node (node (lf 1026919682161262724) (lf 9150341751067296202780) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6376005711) (lf 8781388846397831544844) (lf 6376005711) (lf 6376005711)) (lf 69826572574827) (lf 3277145)) (node (node (lf 7449485359) (lf 9150593984532266614870) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 120958090969136) (lf 1794139) (lf 1794139)) (lf 7852564533) (lf 16913031292))) (node (node (node (lf 110512261111941) (lf 125354795368476) (lf 110512261111941) (lf 110512261111941)) (node (lf 9150449853405299277976) (lf 1112519961656279088) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 794705) (lf 8117504231320823922724) (lf 794705) (lf 794705)) (lf 141304358887647)) (node (node (lf 6241361933) (lf 9150395792063801491480) (lf 6241361933) (lf 6241361933)) (node (lf 8657575997) (lf 9445624753240890982408) (lf 8657575997) (lf 8657575997)) (node (lf 57731273498665) (lf 8781713156148537688168) (lf 57731273498665) (lf 57731273498665)) (lf 3277089)) (node (node (lf 57727112224777) (lf 900825489865179176) (lf 57727112224777) (lf 57727112224777)) (node (lf 1835217) (lf 8191246158425383026700) (lf 1835217) (lf 1835217)) (lf 62129856946281) (lf 3457383)) (node (node (lf 4362477609) (lf 12013600776) (lf 4362477609) (lf 4362477609)) (node (lf 14698569883) (lf 122059079008326) (lf 14698569883) (lf 14698569883)) (lf 974935) (lf 1135014319756378152))) (node (node (node (lf 1294470) (lf 11275206696) (lf 1294470) (lf 1294470)) (node (lf 68723839311931) (lf 1153049059969204328) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772459235) (lf 8781641067768174051376) (lf 15772459235) (lf 15772459235)) (lf 70927023808609)) (node (node (lf 12819095707) (lf 1117002668952191000) (lf 12819095707) (lf 12819095707)) (node (lf 21744091220) (lf 9445795890026731372552) (lf 21744091220) (lf 21744091220)) (lf 128108474212521) (lf 3522871)) (node (node (lf 128105521160357) (lf 7084387492795500675124) (lf 128105521160357) (lf 128105521160357)) (node (lf 134155184283858) (lf 8560289126291302236172) (lf 134155184283858) (lf 134155184283858)) (lf 62129454063665) (lf 3252619)) (node (node (lf 1466515) (lf 792710503654096908) (lf 1466515) (lf 1466515)) (node (lf 139103053717661) (lf 129757271130206) (lf 139103053717661) (lf 139103053717661)) (lf 8523849851) (lf 116561655914580))))))
set_option maxRecDepth 524288 in
private def p23217 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17942674cf18bca33c2268c5e509a113562f284d486270be4189448785fa121a08fc1fd023d0e662f383988743179c1d0439b8bce0e6a1cfc5e7073d16762ce8da09a5b13f46964e1586ee100a3b5c76b0e9f1db43a74e138e221b12708c17b027538261ea8e088edf070c11b47518ea21dba707c6530a9534f60e58556808b010c0224703896a1412022c045046d1b5e69e816280db00a403646cd8e061b32036c0710dae1c0c39b835080d701ac004806c9b3b11ac1af47798076367237dc0a908ae045a10cc03b1be1050610c858b0ef21bea09cc17f046d00360a0800d0271383602581cd0101382e07e82369c130f4c2d54c97992e0d0c1a28cb89643003c19d46ff81ba2c8236fc2190e1a1bfa364c6c90dbd1426284850708fa135a703c02f030205026ffc3dd020237fa385c70b163a03545a946d18f1e1b42702c2fb0675380e1708bd899ef07ec67b47478e8e1db438a4e0187a2100a6ffc0c71bfb004403f4dfb8c1e19b26fcc661039e15626fbc0dd162109ce0fd82cf04e537d6368878f1be71b146f8c0a900a937be06e80d301c22c8a6f6c8a1112e19fc44e478787a203b4202475d8f0e1d726f5c3690b5537a60b08d0a991f323c19e81991799379e042801101993796009813a9bc702a441d4b2181a62c82364c76d0d91378622b83ea9bbf024c6cb4ddd8152016a6edc0a9021d3766196837b06ae0fac02ec7430e5d016e02e800100b5375e1bd8d749bab08b4176476181261d821cec4350bce027c1ce4dd388ca0d7a6e8c14903a1373e38886dc84e307ec13846e18e061b826e6c5210a3e16aa6e5cd99018d325e6e48c97068e32526e4c341067e328a6e3c60b04e1371617e85aa9b8700b403a4dc18152045a6dfc25505d936f606780789b7710fc1af4db9801201d26dbc46906bd36d602080809b671c0c36b4db18eda1b7a3a1c78f0e8536be2f3839c9b5b002403f4dab88be0d5a6d4c3d10cbe119c21c4c8f833206746474da7808201fa6d2c5e70bc610f26d1c5e70bc610d26d0c2270b4e13426cfc4c50aad13c627883029b3b008402b46db8eda1b6a6cdc1ff03fa0072377c7510ddd32ee32f86b088ab115465d8ccb888e114c6654cbb88aa32d42208cba88ab112422e845519653666005807a9b2f019c0328259015936560a28ce69b27116c1ab47638ea21d8a6c8c2590161363e19c84369b1b026c1cd4d498bc60b446a4466d8bc619b26c5c5ff0bb619dc2a2865684df07ec1374d898052361e1a78d858602360e388872e9b030d3c6bfc6d70e061cda137c2cf04dd0bbe16582ee8bef17842fb46ed8bc21bb2363c77f0d8d17ee2f085fa9a13178468447078e0e080a611c09301591e6e06f8c2284cb07dc13247998f361e626bec22d05e935ee1bd83008e231e3c3884d798b8e34e26bbc6d90d9d35d60148d7500e11bb628086ec9aeb0c0436b87030e3135ce3a5878d0e591bd63c386f49ae3052c2694d6f893616aa6a3c5e104b6351a6b6c5e109fa17d26b5c5e11a8d35a616482f49acf0b542ab4d0382c6086468186e29acb173c1084d6381c62f4a101c1f5040535862f186050cd1357e0fc82a5049a173c10746e78eea1b9a6aec7090f0b1e1c3c24d5b8b96191a109c1f90425356637387750f11355e0fc824d041d2e560688b949aab1bcc3c14d53821e3546368878f0db91c2e5ca80d9179d1afe35f870a9a9f30ec0688b769a9b11f4254475f8eea1d7a3bbc5e10b9209442fa46c18d821ddc2c54d4b88fa134a383c7070de71e543794d498c2219b237cc6c10df208623acc79b0eb1351e2e185f48ee71dd43b94d458b4608da6a1c5d3042108360fc820c842307e41084d418342068c5a64d3f98a206a45974d3d8eb21e6c3714d3b8c0a19aa0aac11b02a934e61b483828c9b0f5c063420b83f2082a324c64d0b1e192269bc1fb0c1609d2696c5e10b8a245a259c1fb04dd12b62f08d2c85ef17940a7848509a102ce2568591096502ae059822101550bce17b821d05e534d64cc89d50cf6275a699c6a7059619b23b0c25501610b9617582e5046d13c638b84f10d7b1af43b0473b806201da389c77f0e251bf612b85fa8dd71c443c7873a8383070410c86eb0f0e1bf218ac2f9062934c62f086ed84b617ea1c3c48f0ae2273a1c0c3810b260e1a32dc58f0b420dfa0c9c5db0582196c0e0879d0eea1bb20c6c18d043e064a48bc25b0bf1244e489890d122e0e8c48e4d2f84ba17ea696c25d0bf1244e6958913074a2412695c3a9075e240a694c93512320e944884d2782a611f42684d258b8a17ca691c07f0102019c032809f05a6096467c4d21819e101a68fc48f004a0c0a35dc6d30d761c4c1814d1d849a0bc268dc76d0e8d346624b802b0605345e28c833a9a2b0f642d54d138c7616aa688c5190a691ba63c786e89a1f0f7419d4d0d8056056c685c03b00ad34262e185f69a0f019c032825903151de63ca87788e371e3438d4d0584321bc4681c79b0df134060de81ec99ff05e40334cfd8302019a67dc2d70c0a33ea36cc78d0db133ee2f1842b0d3e19b267cc5e5029608da67bc2d10c2209ca67ac12b02660072679c255015927462f1855312eb054c26b497392ea2744274897292eb136c26f897499e3052c2684cef89b611e424c4ced830a05d411b4ceb809e0c5a674c23b04f60b8a673c4790979) (q (ReplayFast.packedGroup 6 0x1b6e36d87329d5f123c1814c478936382235dc0290d7506ee04d801c837306ec0dc8c4696772cec63481b718a12cee0d881ad18ad26a60d58b3c934f026400e48fb9676125c5c343ab91f60eac47e83a911fd0eae1d683ab135923ee4d388fb076a26a24dfc447067e0d524decd8306a126ee19c8532937316d475749b38f0a1dc24a8c4e512a1244e27684e313651dee2f285e30aa90ec6489877b07620eac1d389bc876326ec1d889be8ef70ecc3bd83ad13713cee2798d4a9e730e345a44f378a1a0d043924f3581f20e2420f4f3387820cfc3934f319afe3c82797c2d303a13cb60148ee89e5700b403b4f2981d601e2793c3470a2a383a3a3c3010e8e0faa792cd7f06a53c8e01d830a9b0f114c1bd8d869e4300a40384f1f8cde19a410e858f0bed3c7628089169e37054c2684d338c0a109c6994f19803a366c0a682368c0f181c304833a85830b0432b4f17863a011c64b46038d6e1ad42e1891684cb180c1324f1585460bc2789c04d01013c462ff86569e1f16342cd83829e1b146429b4f0b8c0a19b2784c3d106753c1e1a0856706a13c1606f83ef1da93c0e16b867088b311642b5834c9e030dd47374eff8c3214da77ecd8f086a0b5c3354efb8a3214ca77cc6e70ded1b960b186e509313bde1e884369deb0ce429a4ef399de1b963aa86e49de317646ae82e29ddf117c7688df09ddb3bac6bf8ed49dd70084774c0df00e13b9e36382189dcb0cf4771c45f1dc30864768ced1069d3b7e1eb80ca9dbb17842814e6f8a7614d43038e6e9db716942914ed9878e3b5e392872c9dab116c1a74ed38e5a0d32768c6cd0e6d342e685830c9d9f06845d34ecd8c6a1002765c76d01990fbe6bf807080bb01741f74ec9878e1c9a685c4df1a153b1e23384049af700946bd4e178a321562395ce170e553ac61bd8eb09d8b008c7124ec3871a106a760c0251bc30dec6f087470601399e1a28e669d7f1b3402b4ebd8ede3aee081807e8e8b11f42d543338e3e0cca36cc37b017337843a087450db21c4c05c800306013ae638883029d6f369c1698db49d6b04146d34e79819639e40634eb19d620c023c9c047062a1e4c1894eb381ce01d2758c7471c593abe12085d89d5b08c40e84e939d261932168c61105a219aa755c1011b4d188e3b286228d931b240874ddf9bbe01926f0c37b1bc13aa60a78485023d3a9e04f839e8dd70c0437583b89c470f1c74384450db2388a752c3470e493a8e0e380848edf01fc3b780809d430b341384e9f81be375a74ec1cd039e08da6e4c0411b913a6e0818e99820a08da3b7c2d30edd3a5e017804119fd3a561b88dae8d8b1b1410c4e25843200ec1a1838d1c493a4e07f8e918676032c30982709d1f0f4420046c58d8a1b446e34e8d81f20212745c39106e904b6096801c8e031c042c54e89843a041a743c0fb079a02e2742c049009608da6ecc3451bb1382e07f8e0a9d07004c09e4e8185f2345a73fc051046d39f605588329cf70b3c1384d0f8a32343a73cc2cf0ed939de0af8d0a9ceb00a424786bb8d7601c272fc5c91cbd39ce1c68345096e0c22738c51d1cdf146c2d54e6d8e3e1d12735c38d0615344e19d84050a3a344a734ce090b56147419d4e678a2a1c9a732c48906051d36393874c9cc716941cd4e6182ae015a6cfc5191b3d397e12885f69cbb063443b4e5b802e04ea72cc251041d395e1ef85aa9cab1d6c3aa84989ca714cc702c63b0c56382470285aa9ca30b343b64e4f8c6216aa726c6350a65392e33886b49c9312d41864e478d721adc30286709c8b0b4430886709adf12846b74e4388fa1342720c4990eae1ca271fc369073538b61e08e2c9c7b36cc0384e3b8e361c3a71cc493060538de0148779024a0c0a71ac41b1c671d3c3904e318e361b0a039c03100e50db61b6808c813b026404e801c9c5f0e0c2034e2d88820faa715c047003938a628787269c4f384c1814e258d861c6c1854e238e820faa022c04500c538860bd81f29c3f19c4359449d823a127270ec0291af5386e08d801c9c3313340aa4e178ea215226ecc4b706193726017817900c5371e01080709b43072c0404d9580520c02695cced03e1127624e84c1090d348e0e5808299d301340424ce78c220b441384c97898a0c520b9c173030608da3cac04d00fd1e4e0208d228f1f114c6ec478d867a0d423bfc5dd1b291df60cb8d408ef70ed469545ed8bba339a25fc5dd097d12f62ee84bc8bb317642f646598bb6196232bc5db0cad08060fa8200840b07d41024775856e33a23b6c1fb1b8d1c3664b833d1b911c0638687008e4f1e3c39347578eea1d5a3b2c7950f251d563ca87548e7f1db439f473d8efe1cf238fc77f0e3d0d9e3c683668e4b1e34392474b8f1a1d9239cc78d0e95162e3be858a8e531dec2c543678e720d9a199c72906651c9e39383328e571cac19947258e4a0cca6c5c2c11b1535c62f28d709b1b0dc46c64d3b8bc634ea6b6c25b1ad9352e2f28d4a9a67178c6994d2f8bc234ba692c5e11a491bf62f086fc922f178448b4d278bca349a18bc2f9062d0c4617c831099d70be467546698bc619a213bc1fb04ed09d60fd82748ce3178c338466b8bc619aa1bac2fb06e917e62f085f88beb17842fa45f38bc217ca337c5e30cdd02360ff808c841f07e410744d38bca134a4bac5e512e9135e2f284d6899f) (ReplayFast.packedGroup 6 0x5f40314e5787c2395a818cd8306ad40be19f8d868f1f3cb406f86d10e5e1e3c7cc420f8b9e083a792cf2500e140b61958314a057003c00d8136a053081c00650278b1e167c2575025809a1e5480e8316a047012c0405021862e0c9a80fc0ef055540762f3809f046d406e15680bf0569406631b8f0a9dbb179476e5017806a01fa80ac1ed03de094c0c7474b8e961cb2707c3471c1d274e25b85650ca6274a4d3c04102e6017c4d35013834a2f32808c5cb095d403e17381f2a01b0c0c805cd831fcd1c2e6b0870a9de307947784c0f8686303a804c33d1da911661a084589c4703547114d55804a37c2120c2411aa93f3e3448fce837306d40dc4f15849a3c5271cc02b1c711dfe0118e38857f0b247ab414789b6051a132c2bf04c9147e26f877e893b147c24e4d8d8bce36326b6c5c51ad9233e46688a10d1a233a803d00306a14016107800c99ff011c18d8cfea007360c181500186320d727ffc31f06b93ff63208ff69ff70c0c6c18f069acf359c2aa4eaf8ae63aba6cacd95082a3c8279ec03b1e793fe619e86d89fef0f5c07484069feb14642ab4dbd896e15226d9cdb31b79106e225838d0686106a67fc02f19fd3fce6d38f2f1b6914162c885c509ae14127f8c25d0bed230e25b88c29fdf0d047a84fed86f638b27f5c3f306753fa667681f29fcf0cfc221834e9fcb00d46f84fe387820fb2312c6c10f2218926e2c2fb1b893f8607c807e9d27039c1eb80750016003c7494fdf804a361a7eec32d069d3f6e42183ad11693f661a0856306a13f5e1e083430e493f562ab855b05ae1484215866c9fa71cc47a84fcd807637ba399c3eb067e346c3994ebf9d7e1c62735c0411b4135567e68d551371386e17c80511c3537be1a18e6a812f025c056470b8cde352416582b08bdb37bc3854147828e150c2f64fd184921762778c24309da16d434b8ef09f9f16bc27685d89f9b16d4100420d8b9e08327e5c6ab04ae34227e4c2d50cdd3f1e16682769f8b0b342ac47658eca1e0a7e1cd8306a53f06203830589120ddc1824fbf8baa34e27dec24f0ba604c41084fbb89121aea64bc319192d3ed62e48fb49f730b241784fb78afe0d427dac2510bf13ece12885c904193ec631b85369f5f190429b4fad85f20bec6d74fab8f6a00727d4c69d1a110bbe12b86a505dd3e9e3768d2f00c53b0e1e08ec29f4b00bc103817d026d3e8e07580729f4305c426481548c7f18fc2d54f9b87a23e6a7cfc3d90869099e13381d09f3b013400e4f9b88ca10e27ccc45b06a51bee16d80e10df53e5e08f801c9f0b013439a8f850ea20cc42a34f95808e019a7c9c389062d3e4619b801c9f1f072c7894de58012379273bc0231ced38c61a286d8857338c402c41c1857207027c6c00900ed3e2e0738dc29f13093c1054f87894e127c2d54f858e6a1cb43a88739083a106407c8389010a0c5c0de84b50a9912fe23c84be9a170094397872d0e621c4438d86c71a160c0a7c1c57f06ad3e0628685131c813dfe28c8f091bf60cea757c9bd1d5d38d62518d109c2b04ec006811d1bbf08242d54ba180822e82607c03b071a38d41854c07804a0c025d0cddf1b4d1b6601d830c882b033c70a410382062fbc36c841517c60d0c6e98c00882b3dfc55a80ab0152105458b8ba1180e009439d8bb51c72057c38c86cd00b52e8605481031f022fba20acf7f156a02a405582f902062fbc7c080a9004a1b6460381a91816303c0688ba107ae0cec28e8414981f02a401280710d761b4c363805b09d2211a20acc0702062fbc36c80cf01ba2f5c320853b080e10142e88377087e119423585f30dd630043348c0f082a17ac49a4f81863220f27bfc10317de3dd618d835c86b711941ad4dbd819e01c236ccdbd17c60d0c6008bf91eea2ad46d380f902022e8406a832d0db13dd60298bf9015602a41c0837b107d36f60818bef1b7a0c6c7ba4f7d813e0e6a7bbc591070936f67bb8c011b7a2fe27bdc4a30a7536f655a8f7d003e0dec7bd8301162e1c5468d8dbd1c593df61bd8f7b004a0c0458b871500ea346c0678e2c9ef70dec01083010e2a346c06f8e2c9c7b0fb43a4ce3d0e913de618c835a9eef040c5f78bf907020dec7ba831b06322ad4603802506021c5439f8ab50156115c0548905077a11a42f58c0e9eeb040c1ae8bee9edf022c1ba4f6388d20d62081c103178e3d8c0cd8b168207040c58b8f6386920cb439d8f2b176a3d8c03c819f019e2f5c7948ec117f139fe6bb807082070cf45f1804d06920cfc73f879502063dba7b9c2e703d53dc631b853a9edf2934527876f034a06845eb8bb51edb0b9c7b5c17703e53da61e884671d993d9e3ca842911453d9608087949ec72aac1a08ab49cff2fa41a08c00809f013c73f4f618202033222ec093086d0d5622e83548e671ccc1a74f5f8592041c11082f09ebb0be419d4f5b81a23c827acc04d06253d5e12a82f09b5f025c6d747558eaa1e0a768c86310b20e9442d40559da20152741c0091d053d561a0856f06a139ee0658e7b018d3d4e19e8f5188be0d3a7a7c27d110d3d36320863f09513d2e1fc85cd0c853d262158f4785ae19ba4bfc0eb00f525961cd83b0850b0a3c149828512fd244e489896909c225927a2c33f088e0d3a7a1c39b062d3d0659d8b4c9e733ce45a14091812a024400e4f3f9b060d3a79ec02500a9))) (q (ReplayFast.packedGroup 6 0x7f409b50ff85d238827cac31b1f2935fe6bf8f2ca1a3012416490d0a1fb037c55650fb81ba037c56a50f98196022c2d550f799da07b2868cedd21a143d6241833aa1a304f481ec1f921a137d66fa8070838b01340b681c48c3f187c81e50f381d2396c32650f181d219327f2cfe5010905560258154a187095c17846878c9e37b434086871179391e2c685970bc6430a48bc71b1c61180e7238603122e163c3384dbd868a36f2877c32706b943b63a887351fb131266248d7aa1d711341a650e9809e0e5c18b4d639ac62fd2873c5e30ab543961e083e8a107420c7ec429f853e032a70cc37b17b907160e28e18a1c7395c0664d859b0a0d42870c31d1f293126624870e9b2b1b443888d94a1bf087c05750dd8bb617742a350db87ae03a42024a65a0c62992747c4651d1d435e71c8d832099056686b8bc5035205624dec563068226f27f1c4451fc533f60208cfca1b30cac452506f87ba41ba86bc19b02b1435637381629d0f382c6744e7f81a239fc74350d385fa047400e45138a260f2c39250b182a61352743c0d11d0d3e061a090b08a2314447c050d1849a08da867c7131c7133f60178cfca197013418a90c79e26054c7975045868e4112862c5530a0542ce286872aa16314342a450ab8682361a852c0f90f293b6628a8ed89e6f12242814ed388a63cdc2b183411da5412e3978fe69f27095c2814ee19c521cba74cc6a11a7536ae39889be9b53363418b4a7b858e07420acc15914f62ef2624c71b1f9929ee0ce8bec94bb13cc18b46eb8a1a0d1439246d781aa0f1c760457591362324165866e869702c412e88a682b342ac848834b0206056453d857521663d422baca7b02b20d2c8628aa50aea1cbc3888d7b177d15d676a83510ac631fa20ac0251d5d0d2e0ac8a7b1f260d2c8258415004a15d48018497174915d67708c4e882b0cfc5e040a78a3e051405386d686973e4c53d8159209631240268a5d07120d2c22f81a3004a3a64626434b804a0f4485887150e2636c43988f511b5615d41a58bc91b52119c07c80a90dd610540874c49989234643898731214a3d42624c6b71891412e7c98a7b02b2412c026802514ba0e24862845f015242d437550c59f4642de0d38bb8a0973e4c0ac904aa14b0cf45dd504b8d6e2eea7c9c15915493b867e98d189b9b184c13a4a7b82b22f1252ec313062e131419546b788be009419e8ee08177034c13180ba894b0cf46c34159a1961294831819d0bc216642c68233044617945338159031212c452e90a50a0629ea0acc0250242431435b8a7320121cbc396873120961c4438d86c7180e0c0c2de81588d6f431454185e1045e088c0128fa3218e0bb42c08a850d6e389453b44a5833a1294647c197176512960ce90cb094a433c8698f55181512968658025219e43542bf90d31e8a3d4419e834b1b9a1294647804d17ee4344262831707123a6605490b69b9b00946638cd5194202a41bd804d098a3e4c37544a580622fdc868849d17c20be4026908f098a366c18b8397072204e474c8207001a12946e685ab0cc61552868c025194e0cac054837b009a434418950d59b56434e39787111af62fda868c3890dd5056619e803b0db2015c0ac84bca19f3e8c0cc8bd49d1b00d47464ec787a23b1a866c4c5062d432e0ce8ab2a193198c30b4e558bde140a25ec4791caa12f2862c025218a3d52863c0250f1a43167738730a187192c35950c18782106a85fc1a317553a6674e808502aa3a6285ec0ad00c53cde1e38f36a1770e7c1d84ead845a3ab285cc5a5095142de1bd86eaa16b0dec5df46b78cbe119c35b50b38e5e1c44858cd191749021e043801ca15f35642ec50ad83f207f409e4c6d867a0cfc63650ab9e564242854c02b1b0d429e25b90809fa71c4c7e950a58afe428e3c690a19b0638e284fc231043e02b284ec22b020d426e0be816f046d42660498236a12f346458240b986f60f1c06a80b8a12b0dec4575091a1222c1a849c2cd03a142460ce8b14a1031454840508f820a42360e78ce89bfb04046fe80cc87d70f1c1f5508b837a3c4a844c1bf0a950fae06a83eaa10f073c0828084a10b0f1c7cc90839e6e1cb209cc1710271055626381549e5f1e547978f12a10306fc2a4507f85be044a83ec041005e366a83dc041009a0c9a83cc1c701060b240f74b9b81a2037c5cd412d826a04b283bc00d1abe07ca72dc00b1cb541d60fc81fd027d379601a8e611bc941ce4ba831909a141c681c907101952e5606e8b94a0e3022c7384ebb80923aea837c1011bcd41b60d28ad8a0d70be419287aea0d30ce429b506780961dba832c1c70105418e2f285e720c3013418b505f81ae2a8282ec34120b715ac1aa50598342069462c505786820cfc66450558ace15ac668505386f628f2828c6410a75269e2f283168f273c4c0e387951cd601040c381830f26017c18a83130b3a027c67c47938306061c78981c703861e5417c8e6b0082366c3c9901d062e179417b89a6a09f0c84033504d8682159c1a64f23868a3c8a825c33d1a1700ec6855003a0063d12824c1a11755411e19f9045879a1c92752c3c10a2a3a92821c03b1bb141060bb9028986f0f1c1e08c36a07f010475e40bb879a03ec05d503d9fba0fb281dc1f903f60aca81cc1ff03f6032a081c341020540de03f80fd0edd40d6080807ea067) (q (ReplayFast.packedGroup 6 0x3aec79585d5008239ac0f98355144e289482d82e70edd0d562ea8db50386071c7e184d51d76010403f81010c063cac1a08f27227e1c4c58c873106a9180e0908f2b0c0607a47de914f22be05ca301cfa503e6453c8af82e489ab274c3c986031f8636d40e381c3037a3cac2ea8e6b141a19bc26a8b16941b36d44e986031f8600ac09081c71e5617547358a0d06be36748ac90eb0e1e2d540cf8b531d4a2c5a506cdb503d2060c7e18121038e3cac2ea8041141a282c8268b7e93a73cac2ea8e6b162e36d40e38e6b21fe19bc3018fc3038606f42ea84d51eea3cac2ea8b0c89ab13540908f2b13a60d7c238913f0e2e1c3c0cf85150ea22db4596914b222a2d528a5c64120a23fdc2e88eb8a22b2f6488a8b56965b2c9c5968b25222b15947074b6da08a2c424e9cb6d16d62d6c4e98b72a1ff180c0158f2b0baa39ac7d28b5520b62dfc6ce8b0f22b2349e752870e96ff067c5e646039f8604846da81c7037a3cac2ea80411cd6349c0c181e916fe180c5138a2520b6413681b8fbc8c0739ac2ea8f2b1b6a06f47e18d2716fe07a40e386029f7b3dc431b8fbd204e440a301d13f0c061c4c21f8731209a2c4a693cfc31b6a06f479585d51cd6349c5bfd13316fe2e24850911496ff3c9c5bf505b833e2d62693c34903e60bac2ea8f2b1f4a453c7e18db5038e070c020807f1cd6308c03583211a4e03f47a190369a4f041c04f8ceb1a4e134429d85a50b221ab4355838307613f0e7ff8f2b0baa2c3401585d521fe45848a5804100fe04042ea8e6b030e3cac58c8b1708c60d0482d856b1f8645628b0c18703e63cac7d282eb229e40fc8afc19f1405453e0cf8a04a0b70d0488e848906061c4c398914f20b62c628a7cfa50c6a03b476350ffa1fe452e18e914aa1ff3cac2ea8e6b162e00ac8a781871e5617547359133223a122418187130e6243fc2b58b1896ab067c5aa514f830e3e9479585d5033e2c22793c567229d2dfe87f872f0e6a1c443a88e3916fe3c9c5c5515d8082286c50f876ea2b7452407b80c6a09341246d3472b877e1caa8acc30122af0dec58751558baa2c128a7c56b171544fe71c8b12a2670d0419f8b82a22b43fc2bd8b90a1ff0d344df846317093ae629b853b0a3612ba690c0df22291b7675c86dc8bab17546d381a9209244e24a3c2b5203603ba2eacda7209234842ea835d07023ffc7358db503860c6c26a835f038e01bc76790eb1d5603bc5cd81a122662eb45d48bb506f612dc4a350eb88e20ba47d28f710c6e34b48138e1e9a43369c82485d51ffe06a489c8ecf0c8241447d790690912146c25785d11a4141266e48179227d40962bd90ea9e8716a42ce8f4287ef0fdc29c425f8be2097c109858f0b9e387a2ead0250baa453c0d490490642120489050498baa06a45f690251b9217546da81c7035239ac89090ff20923aec8ab50498cde11d46058bff181a117c32988c0a04b17540d491389eaf03445cf45d59b6a071c0e1914f0baa3d5c83b8179005e44048aa8dc89eaf17546da914f02f241dc0178dc903863d5a6d9c0290e2244c2690cd210d7517562ea9025008201fc0808b9b1d9e41240148e6b0d7601c46ba84890da2414c3978db3226606847838bb49b67061c76e81f305ce40fa2ead025008201fc0808db5038e070c8a780291cd63b3c32085d5030e41440f98faf09121284173851d0606084413b87191b660aca812d049204a11bc7678db5038e453c735845f22b20c843c981a11f4a19bc4608bb5176e194c5d751598052061c18e88790e1a0d3c39786d10e223cb41818125175940967678db5229e45640e381c31cd60c843c990251f4a11d28acc641030e3e9423a9116a2af3db405651558642418c3ca80931eda08da2eac64107a20c8417c833b0a3614742688277062e10a41c88401070616542ea901d05ce0ab2812c79521b6041c1108229204a349c268848322193d5e19090630f2a024c7ab50f5862e0be487a84d0a2a7027c18b4d7f9afe40228a8c0df17e5453e8a58e971cd644cc82481a1176a159c452514d8b4a134286dc64121b5452e0c3804100d644fc03f463f88520e6a317c62f0c7d452606680c7053607ca62ec1a918b9451e06f8be6a28b250c4a6867b129d35162cb8d44a28719148a0c5910a45315e0d48c56a27f024c056913d84aa07ca4dac3d701d926c6020808503e2024c6794913922626d44d884e512cd315e0d28c56a2770dec5fb513983422eca14fc00d1cb60a7a89bc17702da08da89ac37b17e944ce0d08bb0a2630c0c244853aa25f037c8948d749e330cf41a741519e32054411b512d81ba44ae06f8bce9d9f0694767512986f62f9a887c1a5221d41de0bd84a320ee3dea893ce9f17cd445e29d9069222e1012892c1a517b1448e0d28aa6a24306945ea511f9eba0c9a88ec53b0a6a34440f981ed0a363f2c4ba8502a23714ec31e8e6ea2330ce4203470389121c0a88bc0cf1f7538062328e00a22b034461e4c578342315a780cef51e01444e244900298bb068462e5031a0620c0a888c6270b55443e0d08ac0a21b190429c510b81ba2f5a7abd10103da07cc16382e51ead44261658558a20f03745e651059cd62ed21c3c5eb070d141e2f285e10a0d3e9617481f2890337243ca8f130126071c0568fa5040e0b9c82084810952163c2e5901b220709dc156510183f2) (ReplayFast.packedGroup 6 0xcb43a3472583361c925aac4a31c0d2cb6392873b032e28c2516c34902b1221e443888d0506227a4f5c227044a086c11489bc93d318dc15649e38e221b3471b49b1867a26c2392ca2d16aa28cc0518725146e1adc4ed81a91afe27ac4f189e88e4b1c944fa80a30352291c4ef8a3d08b6037c7968eed0d761b5419684891a3614ec30c83ec8e4b29043928a4713cb06a44fa472587a2028c74089f50206117c0d28b2d146a033c39249e381460d244f285191f5e06944f14a2d96aa28cc5168a4d9f1a3682516c1fb145a1dd45204a2d8146086c11480b1145a29345b681fb13be28f40548f291072098c51a4b6d868213c25aaca3306920894114840b16aa041c5b64c479c521c724f6c0211cfe03440038df493cb028c4f6805913c92db66918795149a016451b4b559466028c5aa8a3d1fce1cbc39686d116da27d403b80091b423a945264b7f83963fd25b6ceeb13bd2d56051873d019e039c227833f165b277c4fa8d811b8d292e0fe81ff05f238aa512c0fb079a303a3bac3dd1bf91c1e11d827b0e0e1dd2503c0e90e791d7e429885104f6215239ec3d720711ca607587258c8240ea373ce6f0c7614ea264c04d05f23d6418a8d8d09923e5a364c6411ef5151e2508e688a271b2402d416d809a418c0b681771d3601fa25fc0f91bb512561cd848d8b423b6a1e7c0ef10650de624184d0816b0de450380b5068200940d48eaf162502d605a8379814606a454440b5940e016405a811783522c2a05ac5630682143401281a909aa0d4439787110606125424689f3004a0d041a8872f0e220c0c39a875121ba301c39b86e10e621cf4363872d009a13640e9845f015235541bc805b007200dc3928117097e2c4481a8b03016a0f3c08a87290486435225fc72521ba144c394875f0dce12fc0b185470492104c1dd4117822e043c12182bb1a05281e0d48b0c8f8b1284623471f9d36419411b44f19db23b521a2c17b09464472036c4891ee101663e2805900da1adc22c8345014600ac5588515096e159c2498e3909e21c5c0ab87511a02152222cc0a3154501b6512871f0f8a016403680a3140e2acc5568aa30a2a01dc0048a4b156e11643978e671e660f1c55790351541292e05189df13c214f40cf8aa70c6e3e941748f710a6e061427e851d00fe3af478186b29477147413b4a25814601643e286b7141b1354551471f80da1f140518a0715463ca438f4a078d6e01663e28a3b00b22eaa4fdc2e503e51f1639d806d80da1f1458649bf9abe07aa3e2c06d01461f145554911820202123e2c7c500da06a45f58bed20861c7436889111e4236cc32091069223451c79047c5922201b483b81a917d901b603687c4886f0f74080843680db028c01489fb137e26d40368ab11ff6448c244905080db35fc1a290fd00da2baa4fec6411b6527ee05181a9122226fc6bf8ab3155a128c8289122937f00a41a28ee2936b06a4559491192222eac05189b50d6e2a324dac345014626c4551406d8ace01b24d8c0291dc524464888a3b00b124460d087c581461da635b8a888e9f18d429d474181462a22204c9b508111bae1a2838d1f9a194c390874f0831016602c87410ed21bac5f6807900ee002c5bf80e5173200ac1a28a3917ce14541e387270e4a1c743878f2306060c041c4848906ee3c042c9911a8ed33ca45bf4445888a03ec20e47418e82449c586476787ba0404063474180b21bac5f68b7f161a190401d802b1b6637ca375c0a315550cce1998fcc890307c402582e488ff38ec82143bd81ca01e215cc03b02be0ae46ec40598352028c0558525060e42fc23f81a3154602a40128481175a0e046bd837b08ae1c3c38a871911f21f1438d86eb0e7e1b3419383bf077a0cec2f480588e3f067c553447f95122c140548d190e1e1c6c7e68b111ba62c3c1c0837b08ae242c482856108d22c6202cc90b0a7a00ec7188059096a15040ab89110a06183423f85228c073a943a08fe28bab00046f7453f879a03ec068834700e21b3c3688739208e1cbc20e853f137d12ae17b811f1cc60c5a1aac47f0a46163c25541738ace39cc38f8daa814741241aa91051e56028c6da81bd1ffe05cc2ea860319fe2c542868b131616123c2af8345096e15243b387690e221c7c18180011bb1180e1aa915481473cac05144819e520d360d38ba681471754586860302e60d542ea89fb13622c1474b845f01460c840d384811611028e0de856306820d3439a87511f0212d4398873d0e5a1c6c39787110baa27e44fa8355160a3724051817921c22c2c4fe8b11227a40fa4fec38d1bde0eec00085e91e6e0c0a4d8c3550baa2c140bc89b11b9127ee1aa85d5005e2c124deca4b148e08da1aacf2b06a91e4e22f90d68c0705cc2ea8b1489ab26f468c435582e617540d18b14857f27f44fd823683070bf419b8537202214d20b9c1731e5617548248b0482e7010403f8db5038e070c79585d51cd600ac7e184d51d76040430182bf02ae060c3c9915d140e124c0b984b709e2159458c4173944e28940b942bf8baa36d40e181c71f86135475d804100fe04043018f2b1cd60d541af835d03e6109418d913f0e2e1d4458c8b13162e36d40de804100fe159415f82e71846018c007833b0a1636f4503ca09140e40fa15fc2bf00c6003c19d850b1b7a274e0cf8b5086ab3cac2ea8b0d09aa)))) (q (q (ReplayFast.packedGroup 6 0x3a961b78f869cb321840f188548977119c25d4d059bfa041a67eccfd02b1024604880ac94a70ba43594a478a323eba520c10705ae156c2ac848309a526e61af835d03963c4c4dc4a3d87ca2e6c6eb4a3786563d6251ac1cb02aa05ec6d0808303e2002400990d09467020402481ed20f244da518c84f10c2079442a42bb83ea0aec682828c93d71a7478545f584ae17d24a9c2d321310a362dd828d04010946128895293cb172472c41bb8b92094410840a1814206ea4e5c7570ded1ca62da8d610a6d1bae07586411d49112622486ea815f07f44fa80af0e76291c51889cb20a61ca40cf8a349397272c05485950b520e0c11490eb043602c441f49cba1d6277a0fec1fd1d3e28f20fec06f21d6279451981f9139634640198959005207f46e989df1482389451b49cb92b20d7c4e5835c93cb02bc4f549cba1d628cc19389cb1e85243e1fc837e857f089c112821b04520afc06a8a0e8c87037c0688a52815f43ac4ef8959146627942d385950a4a1cec25890eb043616a411480af070602a429285a30b2a3bb46db8dd30c86414c4874eed8a4a3bb2487c9071216149c4874eed8b4e168c112822900f201dc004800f00fe368408385231dd943d633e8914a1d7028c51950e18a1e12d41a085630a913d860fd81ff07ba3d821d5c3290755437e1e0841a9e8708a40268da11e8543762f580a91091435e27c835ca05b013481650d58182041a85fc1d101053f4613d824092b31c9451c493f92b2252c49f894892b33f444ac868f12a942b630b8dc49d733ae40595093863e02ca839d1191f5d419e7d9819b0342313282dc2cb0cd9413616586a505e9412e5cd9047161d41263078d149a9f00bc6a7504781aa2c0a62bc19d18ad40fe0cd8c569a9f05bc08d4b279a9e40fc06f8b26a07f03546a7503b8466419a7f6cbfb01b22c627e8c68b10c93ece5a38c3b832e2cda4e7c9bb087127361d787bc8a8b25142d9894a85831514160494d977206745ea494189f63ed2438c4ed1fa121b64a08287129921ae5ea81991699103e436840f10e21034435440f881e104445b49738592041a49fc689127d036e5938b5701b62dda08dc11b0275254e2e490051f6522d606b80e318751d963b2862090db230445a841710d925462f085e30d611d7e3af893f0d1e19dc4a7493f92b21a544a6493d9c36134249dc93f12a224ec270893c92a313b44a8493f927e2554271895292d7034460944eb89d625cc4e7896b139939b6025807e9b1f3fb47368dee93af15942f589d68aa30ce421e8d8f0aa20b54234866a8a43148419d503988b63f8e06f832c9f6f359c78549b98a3238340e58b7f1e76020c2ac8cfb0a651e0e2f98d250b8614ca311c3f9070116c62d884e70bb116d63068668865b0dec1968d8689770f4431a8f69080a0ddc7db405d88b6017476a44b98f2a3f8c03f44a18b6a26e431187828937126c7388631094214ea24dc5350a6e128424d9110828312e425d8140a0230be41934fc389d23f0a7bbc5a50b3e0f8a4e5cf13038641ec3ca81cb0852109487a497189e6156a4b7c6af08e125b62d28f7692d7138c4b744eb92d613ac4b684dd12e113ae27584e513953e167c285d892d713b427084e712d526ce4d985d88f3b15043ce4ff58a7a25d27f1c0a1073d1e7632b85850ee61e727e7c05301613f0e0938bb09f7b08ac10e81889f6f033c6ba4f9d8da2412a29fc44f005214fa6a9c0fb01a2354c7ad4f978042389202ac03b00a9260e2e68d38839f073c042428f851e0a5c14989828ebb1d743b84f85936616126aec1f9049e08da6a0c4f31c8534fe1718d5d1371315e6a08d3e930309f4148828913012cc65ea8c5703462cc2289c0a90a2531a66348f8382b605845d84c6995ae05745604171834a31a20aac17102a93e060a99072823b127c08e423f8b8208fa4f4c2e913d133f618f8cfc9eeb00247594e9584923f3a703c09f1c0d026e04d8e949e6f0d1c7c24e15a15a3852799c60d06753c9e7a48fc9010535466a88f208573008c15c4f238e5e3e0a634c1a9033631a2776c0c10675151e8508fb686db126c2a3411d823a132c1b64ee39b4201240e5907921ed015619e80549c5715546b38dfa9c0f10a471f4d3585aa19aa59dc23d1c5506e60dc8b3a93b337f40e849b78d021a5c4db48cf919e3b8c69a89d91c0d3b8e33e86850cee26724ecc6970d021a344ec4edb845216a41cd48fb91f6123c2498b3c9c67153c0a98378883737bc719841a9d4b41a42024e97843e0de273fc0e51bfd39ce81a81010eea012c84980829cdf171c2fc4e6b820210e23a2c3d907b60ce432f8f0d0a6a155431887449cc7007c6c34e3b8c6e3c3271bc42506bd12160728072829f053c24284d29c63095c2e286af0bed38ae1008ef902cd08fe11f820492af16a42ca837e8ebf255c4aa867f12910a16142875e812b024c04a807e9c0f19d444f44878d0e23021b6c51b090d02f611890de8133026405e836c9bfb0204169807e9beb2fd406f8b128847108c19d4df38c6a3c326edc33d1dd937261b8809b011936f62e385f69b5721fc43a81dd10e5360616582c50c2d0c5602683149a3305ec251800c83fb07f40ff82f91f39340e28c8f089a030e343d94cff8316018a5b6c0a302b127a60fd81f913d12cb63c289b89407066c0cc8a028e4b1c9459689f4865b) (q (ReplayFast.packedGroup 6 0xcdc19a82571b020bc21d7c3af105620a434687f88cf719ec3428691106119ee416867b10550ed634287c0875f0ebc3fe86890ff50ebe34b8691105d06d63de86890f7d060e4fa8c0d03060cdc29a84a313120ed40da81a1159506d64c48029066e14d424483030e321b3410c86f483070ed44c381b5153e00945c589f5171e28ac51482f90dea0cdc17d85350a6e060c2448f870c0a0d641d78b90836b25a44fa8337036a29fc5408ce121fe280a0dac3b512d22f2401486f5066e06d429a853709120c0c38c86cd1bd2280c4f889ef21d506d64b481b5179125a61da89f50dea26944b48cc30d6e2bfa4b4c1d3015e269450d8985076a201401486f5066e14d424483030e1e1c6c4b490430ace2b9a50dc9f50dea0ed419b82fd19822bec5408ce11bb614dc7028cd0934b0d744c2c2f9076a27d419b82fd002a0c944c28ce10a6e02046fe89b90f7634ec4ba89a4930b0be41da832505f227d417e8015130a020403f87bb1b420d7c4ba8ce51e92267a4c2c6f503a602bc50d803b00520cdc29a848906061c3c38d8dd912d325a44c24a1b93ea0ed44f88aff130b261489249f5835227d44c3801b001e286c244848f092e2e2c7088b409437261c1da8a9f004a0c0c38c86cd130e1bd41da8a9f004a08624fac19d17910ed61da80a3179127366b887b8876b1eec0f181d703c21eb43d387a504a633ba1d4c2fb05f21ef41da83a90f3e36bc3d949a5933e338a4d1c01501011f7627084e30fb9267e3dc85410f81262658c8987801e01da4b4c33712d1261619b90fe810f092404349698ef62a1a49dc2f906461eba0dac1b518191bd617c8be48d3b003c00a8fa68cb327347d5452187b61482304c2211af910861eb8e8084071c4c3988f1883fb0e041ba4135826a39ea0e7c025201904d60ff808b1f0d04ce0e784210a6207f434e82030c6e04d4099803100123d7432c831710ee03dc2f286f50c1234da0e7c4a3039e00bc193442184061ab4210491389462c4a101c20308430d7c21046098c124412452c33f2049172e0cd8bbc88ff15ec5e4420383fa080c2384421839e00bc251832a8407073c017800f0012128c298869d13ea0cec1938421062d073e0998203039e11fc35485ca90ef39ac06e80e1161d1bd6142893a88ff14c425182030266229443b84ed0f06229a1acc1531a961552101c1cf03fa00c4007801f094614c430c820306b211fc50d8a1f134511fe21f833b1bea0efc71e435983fa128c5fa4203839e07f4018801f094618645fa8b13087e2ff41e08df51c79073e2518203039e0d645f541cf840607f4018801f09461224392847f039e2fd437a90ab17111bd66fa86ba88ff2fd4181900b17f9073e0e7853113ea15521d7c47f0605080e0fe8135094614c41c083af0f063f2c31b820306b22f34894898505122622101c53109460ebc3c18637039e3f2c0fe8381026a080c5e7845f130d080e1bd89851342267c4d289890afe110c15e828904050ebe0fe83810266244c25a85e506b20ebc4b486f493eb1794007853113470cec30383d91f0d25a6017872503fa007c24483030e1e1c4c38d873106f62ab47838ff91e8a2fe45ee8bf313ea3a044b0c3db1f0d0ebe1c083ae8deb1bd44b043af875e44a437ac9a109da268a2e5c87716ae22920fec1330dea25a460489130bca127c2e5803119ee0d640fe8e090a622c82604c96919ee1bd431a81cf0946302445188ab0cfe229a67bc00f0a623faa5abc4ed114d282e1f983fd1cf1280e5ec81b117911bd62e58531094600c401786f50012127c88f86591c12179481049698c6a128c29887828deb190450180ae839f073c34ec6f5015d073e30285e3026a04cc018800f0012127c25185310b9612247c389690d3a0cec1ef8a0b1bf60b5c0e74a0b8c6e18d435080f519ee0a142f686bb161124ee0f98a3117711a7630285e30062002c34e8d611e0619c472286370c6a1a84871909901ea17b4142893b16ae18d431b86050bc600c40058f031c8a438c2f686ba83fb1c94505819b03f91a7634e8d6b043a34ea4fac00906260dbc74049698bc6412419d46f58e76066c4fa46598bce182475243af92d225841d7896284071a1411d82e30e121c1437a87990406162432c50998456198426846458c0a170c34e86449df30b640f28daa9cd744ac8938b52810f42bc0b540438086021a164c3dd1cd5091e16482c70105059e12381671df208fa677c2c703d20bd24e5c1e921311d7610089cb19dd1d3634881e505c518fe04f863e8b0b1d3420e454389ce04a412041478a86051c3ae85849d0b0f44202404f809e0c5a472ce850109238e47283a911c5054e2aa81530ab1449e0708b08a247053c26982fd003940fe28c855498af36d40a48ff28efb315c81f877d167925360d3894ca23b14643bd8dc51c12345a4e4d1111a2d270e1ea8607080d27064e089c30d1a263a188c5e70bca0c424e3cdb30e5d26564e389c90d1a2652717c5a10b1e185471751158a620cea839c64120e544461e9836ca20b0f7c7c350ffa1d614da87bc025200d43ae316863d1b894346115821d03213df62178f7c930f261c144898a9fbb14643c14ee58e2a1c4c68d87311fba0fa2011c0231dc91cce22183c10e650d168008344885b0dbc21683e28cd71a94335509984a605240c44f4387220c5a776c3d90675) (ReplayFast.packedGroup 6 0xbec1af87bf011e11a41cc89a302920d7427e83490ce6051c18f8061027e062c10e823904b6093c35983a90b5a424c81385250ce214f405287bd0b7226cc2c145b989c2203c1d687c6814b20a405288108b5b268c0a4814706ba0c7c09f818b04b613f41af87bf011e11a419b85330b7208062d68201105116e62dc85278f6e149c3dd45b985f20bec1cc8ca71a023352100c5ad1042137440c413f86ba14b44d1814909fa1efc0478d9d06be051c19b80151fe61dec2aa865d00fe1a8c100873b027e04c44a3413f85fa006c00782fb027e41d46ef42018a5a1efc04786b319ce1efc0478d9d066e0cd4007801900ee14dc07b80cb040217b43e64201840214ac5ea45ad8ff6136c270881a8a5b0d7c3df808f134605241ae84fd028e0cdc16386a70aaa074227ec2fd05f214b210ac4fd042914b627c84d28a130884118819089530bec17c809f074112660298326875316ec2d787ea821b006c007801500321eb47d5810d0f3d09261d48faa848707d433987bf0f721ef43db87ad0b5e091429684790bb21d5424c4215866e0bf42e285370951061e3f3852b0a5220720a3c2150f7e090c0c3893b09b2023c3dd867303a60d241ae84ff0a0213e43db87bd0f72149c0a385870f4e1dc40f487850f5a09142d8424385f2028c877906a842f149c3db421583a61e943df821502d31ef43dd82f91d2a13b43c08799042e05a4029893b06ba090c1934217811e19cc17e82f9042e050c0a285ad0f4e1ee43e089750a7a3c42121ce950f161afc3c4877309da16bc124808f0ce60d241af835d1f0a161c234853d0a4e1edc279899f0d4e39143d682430f550856047867303a6085426c87bb02ca24ec1a4835f06ba1abc35184f70f5a1f0428487b882cb13643d2800f002a014c03384fb09ee1edc3dc85b70a4e04947798164842b003c00a82f9042a3ed43d487a50036003c00a82f90f760d741938063095a17143db813d1f8516b617e82f9028605143d389d10f71147e17e85ad0b6e16bc258881a82d309240b48d591d29090e12182b704fe1d32284c5ff057a1e72283c3391df90a1e114828682130b2c08444df8b8a1f4225ec0a318ad109e17d8eec857f190c15f43e7814633f21d7c5e320910e0e0518aa6839b00a41814155839a0552028c0511f410dfe1b78f7c86c70b2c74c408f8c32023a12fc21d04bd0aee2b19084850f0884874423f9ece3d6211dc5070a1106d62f08e4682cf0ce483841298f7e023e0c18167011d02961d687c8811f023c0c181b51051023e04782570bc2029417e82f902521bd4178822504560b2c16289691b8a397c3f787f109ae16b42e2828310121bb411d4129811e095c052833704f21ebc34e86ed09ee13ec72f85f70b5a163c11d82cb209a34f4335412382461f6409487d4847720b43f08827103e1fbc293823d040b049c3ae408f934a023c10287e50b76060c3fc87f30d3a1bb427d84d909ee1f5c3fa87f7047a049c0a2852708f21b942b684bc840b397c4d24201852e0a1c3e541f5811e1eb20b3c6890f75058e2148106814b02943df882f0305042619b8335045e0b1485640a58306006c0078163047604240b38e5f03ea1fb42e086fd1c621364052880683eb060c11d810902ce16e433b81630036003c37e8e3109b22014052c6ed09ee04f40524167901a19dc40540a58306029440e882b0fda1f7c412823d024e150428f875b0de60812052c64f066e15542ed86770bfe1fa440c87db104207d411e812708f205140528fad10220d8c36086f10ea6080430e8498814b1fa411e81f50bb61f2411f8167176a1bc432a80a50df108ee11d86770cf2204a11dc82b0d0620520b1c08f03061ff433b87f8811f060c047864f0cf5023e16c8183075e023c0b1880709f61a720b1c08f030620744158109101a16f4403869d0dda136427b87df1cbe209412181e5028a1fb423c812702c61b943ac86e282130bec1c1408f830627c404783e70f86042415d81830d220bf417c867b1016206421389d10b72201440888210dda177c1b184df08f21f6c72f87e903ea049c11d86f10dee1b043ab861b09310aee0c186910b8a3fc433d880b0f92109c4c2408f8f86060c04782bb0cf6060c3488f49100a1a7427b8fd4857727c40c1408f8306023c4f8410985f6171c3ff87cf06fd023e3e181830d2219ec3f187d3084e20442ef808f057620642e28ff102121f2215dc1830d22201437687db1cbe090c0a187e9024e0aea3ffc2fb07f626223e1c81703050f9e0c182d9075e033c0c186910036003c4fa83811cbe1f0c3ff84fb0a02206409e880b0fd21f6c09383e717591ffe41881828f87033c4fa83810f861a7634e90108f87060c34988030ffe202469784270f860e9c40049f5866a0bec1c1840693e327c4415869b102927c63488693102527be2e682fb06fd26961d78182884f0bec17c84268eb31d642b0851e9313171c1bf47d185fa12a425884fd20551f3e0c1833505f61f44203868d0f9e0e0e2e38382930b0e9c4084969866e243e16391088fcf2064296882a842b413c835416b80a60c8a0b2c16b042a0592091c123024a1f9a418c6911009208e40585cd121d205e34687bc884f109c1cc47fb9046139c40b47dd8fba1fec41444df89b6137c3ed428d8bc618146e2423b84760a32417c6750f791fee27287da8deb))) (q (q (ReplayFast.packedGroup 6 0x13040c3420d894e127c315911c840b10fc0b442019d3623920facd191ef605ec0e589be837337cc5e4418b9c72384c73b4187801e14644e48e528307114c1bd8ee51af505a631a9116828f0dbc1b88e81127905162e88dea827b0fbc82e4129801e37ec799866c824f03443cd410d809a3c4c0de90e1062d04262b98d92811f3e0c640816102be313a043c4ed010d01ee16582570d4a0bc2033c1490aad006e1108dd48033034c5ce401581ca01ea007c00f0306042403387ad0f76005434b87bd0b860a3410d8fa8802b003c0c181090f5a0ed43dd400f801e0424033833705fa0bec33986a90d3e051400a84b50aaa0064122801b03f2173c04781270f761f044cf82bd021a0b8c13c81290b56182c13e87aa8253088c52f8a7d1c420832093c4b505fa13643ee8201026212ba086c7050f321c243c28145057a0064122801500ce003c33985d90b1216cc32b85410371006e00780670d3e1f040a281270f52051415e8019048a005433987bb09c20a2469f4019801e019c35487bc802b003c03386a90f7a1eec00c80150f72006c0868145001e019c34f87c10f521e9415e82891de1043600d81450ce613d43d487b70512150a047c1270289006e00780670d3e05142f285cf05fa0bec0fc85ab0c1605a42fe867305f2006c3c087990f820b0432b8ff50f4d006e03385e50b9e0bf417d81f90b5618a40a282450ce617642d9865b0f61005600780670d3e005200cc00f00ce1a7c26c8015827a1ee2007c1090f5a0434033801b001e005400c8fab0252060c31a810d00ce051c1ff87b105fa0bec0c186330c52062c3d4808f04f61eac0fd85ab0bce17840c387b2811f019c08686290c6618e40474147821a019c19a87a1080617340a381830c7218a431a818b0f520a2c047c08f17aa02bc1af87bb0af22f320c5c067021a18a4319863905fa0bec0fc85ab0446083a0b4c2bd056e1fc20a3c1290f69049e0f187ba821b0424093810c828b04243d6412982121eb434d87ba811f006c00c800f002a3eac033833505fa0bec14685ab0f82368c0478bd0824f019c00d800f002a00647d58fad13de1ecc1d187b08213019c09487b10b9a05a43d08127001e01d417e82fb0212051c0a2818b05ea08bc2d5862f0cb5062e152822304a643ac815877c828b019c007801b002a00640a2414782d2006419a8067053a032c093800f00ea086c11282f50c720afa084c2fd05f60bcc0c581470b56086c0844147844608bc1764127801e05a403a812900ce0cdc19a82fd00360bec00a801903a6051c35086ad05d202bc3d88fab0f821e843dd85cd011e062c2d585e50ef6368c093418b866a00643058629019617b20a3c1d300ce02bc0c585cd051a051a0dcc2fb1045062e09487b082d3019c09482fb0f6217341ff838482cb09544a9413d85fa0be40dc84ce825304a403382fd0036003c17d8015003204f40c181650bc618140c58fab0f7605a434a85ab0b861ef20c5c7bb00ce059469987b30c0a178c09482fd05f605a42d585c3030f0e943de416983c202ba0b2c13d028f060c03387c10f7619f47e587bc827b019c00d800f002a006435686ab0cb1049e4cf8a78811f023c093412980ce006c007801500321e9409483630f821eec09e81458d5a1aac124413d80ce060c33e87bd1a8e14043d741298f4a0cdc09e81b90252155209ec969027a094c03386a105e904f619b82fd05f207a42ab8d71025313e43d74123834a2ee2084c22505d902962498497190d023e205840d09521eca033c10900ce3ed4052813d011e1efc3dd81651275042609e8128814b02940fa8d9d06be11a41ae813f027a019c0fc808f028e0cdc19a82fd001e0bec03b853702461acc2e489410b5609440c3861704d60422091c0a503ea0d7c09e808f0d46048a084cb4d190631f40148d211d61029619b8067014a14dc14c8019066a0a8c0658987027a051c3df818b0f422d340688c28814b019c12681f9011e051c17e82f905da08b4115810912d233cc2e985c909ae140c052406780ce04f604787a503c21eea033c0670253023c091c7a502d21efa052c08f001e0054031901106ba41aa033c08f014a048c2e2800f002a019c03184fb0959048e052812306ba13ec8084123a0d613ec3d740a5824609e4052412788221e8a052c08f0036003c09e83370a66051c03b81870149048e0478147066e14dc81584df024e061c1af812318a20514357812883730cdc007801500320be40a991230aa905163d287bb03ca1eb2093c08f001e005417c893b00a6019c19084d909f61efc27b81270f4a1ea43db85270f7208f42dd8204824f1f6c40c87e91042049c2db81451675062e29587ba811f051c04783370a6e261c3be40a597aa06e44d48f40811f1efc047867305fa0be409080a5042a04c43dd87bd0f520a5412084d909c2273209fc5e10bc61aca052c3370a6602940a38158814b268c0a4835d09fa14b417c80a5064e136427f8501027e0484121413f8f760d7417c80a5064e14043de89a30292051c052818904721efc1ae808f05f20c9c280833709fe14cc28f852d0d660b5426c8d9d06be11a41a486730bb21e243b9813f0cb619c429e82170b0504fe4d18149028e02940c4824f04361efc1ae808f05f20c9c28084ff0a5a1acc16a85e305fa0bec2eb85ab0cba0742052c52d05f2) (ReplayFast.packedGroup 6 0xf2e58b90a7160d0156397872d0e621c4438d86c700a90ca619480a306970a2c3b44329945a016c106c72500460176688820d1e19016e1458b0f07960c1c02e833d1daa1cb438d86d909b20d2402983290e621b1c22d844308de3aec054805b107a13941a5449d80b216e2221c32911450f2e1458741060e017414584d906920c841c08b0722ae15fc4d040578796015a1e2c44321c909d62b78b06836714740d942038a2a06fc733854b077e193c21e418b8a2a4222011c02304ea1272011c0230316080a186c3c500ad080e011830d0ace008c13a828b09be2a54292857b0b5a2a5c22382031c7115ee2b3802304ea0a2c3c98a9c8acf137c051827500461364145833d060e174c2b3857f0af62d1c5a78bc90a3215541b982c106b20efc5a48f390c9e111c20c8d731e31174e85180228b9b159c2bf8b4e8b73028c54e44df83460a2c58a82759362068422c819b03422e920dbc3d50549008e18381b7004508562b588ba836f1adc0d08bb1036e06a405181d3015e0d2456380591afe2b2410a8ac482eb05d40c28200836f173426f85cd174a28b42e685b904ea19040db8bb88b9b0c1c0cd80228b931cbc38891588b8f361c5bd45c185162c622dcc33d005216e22ddcc651ee231522dccd870516419a2c4c28b162d137e1458b06899f18c429944a585162c4a24ec28b1609108e1458a8887db38bc13843e7880a366473c439388e6228a186c33d21423b5214fc1a718590a2e14f828b0e7601bc19e8307082a137a145c28b053e1cec051828d83462a8a145c29f051a0a2c5528dc301d642da177c19f17a90aee564819f07050a7e14f828b0692293439d8059176a3ca40cf8bd6853f0a345e2873b051a0a2c14f8ba500561e4c2498bc720060cec5e0429f860e01bc39d8022851b1cec146805306920c1c03784df09b20c940b081d300a6136472e428d8e7601bc19e830709be3cac2a38aa285171cec037830700ba0a341458bad0f2629345fc428b851a01bc183805d09b20cf41458bbe851b01bc183805d067a3b543978d0b0e2238e4267428b975a151c5fa4267867632020d9c3db0549046e0d38ad8814f069c649405d84ce046c01180a703662c4c19e8ed501460f9c489828b0302116c19e8349051a2d547bd8ef51ee21864154829f08e6411c4a4893900ba078485a428d88b60d2407b8877070211bc8ab89448517060476e849d0e4a05541458b551ef63bd472d8209040e18b42d5828d1d3a0e4c0fe428b8e5a1c6c0c0845b067a0d2407b8877051612d4186800109490a2e281903f05de197c23b84111285099e01180a70ed206ce0d98a4d051506ce39281b3149a0cf476a872f0e86116c516851906e601cc1df80cf1dfe0fb20d9c34904ce3cac0d94267999a29cc7718158836738d421140a78236008c053873b16220cf4804872d0e3617546c34055869201540ac4187804a400a053c11b014e008c39d8b17067a0aec1a480b5160e2c0c0d981010eea2c240418e6d04cd046e011873b161d029e35b80230e762c3c1a480a712262c4c1a48b1700b22c5c804872f0e4a046c0cc8b0682371ba419e8a8913f22c1c584802f008206045aa811b1cb6081c104813b21a614540df8e9b02323b240ca8b0304c2438a011c02309be061c2c445b781f2193c20f41879ea61cbc388909716261adc39283490b6e061a02ac1d300a916de2958b6c830f2a6c4ee81868b670cec5b645ad86762a6a2c4c4df160a0d2458b80590b07065c583457988c6113c5c2452d89ea2e3226fc02309be15e435b852c8af31c941a48a4d0a5605622aac5191c99150e7ba8da08a5b3cac558452b8a321dec0c345278692148605580a9064620f227ac05902b1029e5b680a702b1137e27a84de882310445e482df1771147e016814d9d6a01046da81d11ba2087c0a6809100c513d635b834909ea3cac28bc059156913f60cc8aa689eb3cac0cb8aa489bf1adc267cf2b15451306231844f19b912a6320897f003e44c2206c463089e319a1f7c64101d63a12053c05915f9015e28b872680ab00ec01280551ff2015c053830280470fbc051840d09522ec40118ab089530cf41a49009064612a48548aa289531cc4363803b004a3984254440d87de028c20644a98e5e1cb4388871b06061c0c18644238d6e2baa206c6b715590fbe19e83ef08463cac20644239e563eca206d0a916090fbe19e83ef21521adc55143ef881a3d4c39886c707de2ab2208c2db1c05103635b8ac488071dec68a82a487df34345df43b58c5a3c32021c2e905ce08046a4400f801e010a1d4c00f0a410e8e00791148733003c4e14385801e3faa04ec00f0139054600781508143003c0504091801e02421b9c00f1a2d0db60078d0e86c7003c211433b801e340a19bc00f06d904b6007812c866b003c83e42fd801e39a217dc00f1efd0be60078d9a85c7003c30342c1801e3c2215fc00f1d210af60078d12856f003c67a42a5801e0cea00ec00f00390a7607b8860851b1c9474d808285171494516427d8c8209d66d9872f1e3210fc88b426b8106012416b810684a3003c7c58eb7008200b46d38e0d0e76340c0838221046a02540c38cfe8493185413a424586f6114c3a3424386e63e1a0c3c00f0a32345c6818187222213042998e4d1f6e40fa11ec5e521cd085e38e89e30e45085628c8b7f0ef6)) (q (ReplayFast.packedGroup 6 0x131481f8d6705f5035e09380271f1e06e421084310a3206b456784930d76035c7d78bb8886306b455c41b98372010c0d08b0a8373049c392852b08620cfc0d081271f1e2c4c3bf87130e6222942a381b888630684093833b16210ece52383b285f714643bd82a505f61f142aa423f86560c4a0c1c107013e28da093c027024e2a8c0938bad024e2c1409380431752049c7c78021205e009c0c18bb108620cac229823e8863313c2bf878e8307418c0268725098a40fc18b84310cc60e446b7853b0c32060a218c19b189d10360e5837319d210c470b435188660c5a093c1a1024d0cb62198a3684cf0e2420c4127824e3e3c2c14245804e2a22093c12700862f72093ce9f09bd009e7958127048a009c0d68baa848b009c0518bbc824f2c34013cf2b004e146409382451e2e2ec42bf826704c20cec582832d18323d6c6f986d1081a3c8a196c029067e113c79281b11f5e25aa133c027048a049c78b8bb10afe028c582878f20cd091602180271751049e0518b2f024e3044122833b189e03447988f44848b028c0148c11048a3132093c0a304c2129462640279e560d4426384f51e2e028c0d68027024e124c61380d11eb6117c368832d0e5e31ec7a28266824f1aec801812701a20cec612450b9a0a01fa122c3c701b2091227ac19701462c1a263c351008613d426385b3035a028c0158c6b024e1392263c4f5035a028c27a83510e4a010c61084c71eb614ac36990cf18dd13d6015835100862c7c27a85b308462d7227ac0a3168600ac3928b5f067e151c5b0852b1b0e2d7226fc04316150d46051826106a2137c83344e588b60cb226fc45b00563f8a263c043014600ac6358c6d1b0d1296014903888ff0cfc78244439d520c5a211c45b01aa0cb21e5c463089e32921e2c21f05d90ece1d98b33034a314a1d9c1a113a5085e0cb8bbc841b0ecc45741f58afe11fa0e6c37f062d05d639787430789053e2f588fe814b14642ab8e17029e198404e8cf880bb14ec77a8eca80870834526820d0086074c05781f500ba0292021c3cb041a14642528faf014a074c0578023039a108c369871303962dfc051823d1c2e131c0ba906f0cce010a0bace1d042d010e021817503d5108e0d08f2d18bd07361068519094a3ebc05281d3015e072c5bf80a3047a385c2638423041a14647d781cd042d108e33381751ee608020e6c64f004600a477486cf0da61ce4363871308461de40ab81cd03d6122416590190a75108e61b8abd08462b8a10bc02318be2b8410b8442894b008c58680232025110e106802319662b841a1803b1c922dfa1d4c45120fd09861eb8372841b083439d844307950836106826084a30ea46b78d10841b008c5de830700460944106427d864a2572106c20d147214aa128c44304fa00b402082f904a109f6011827c893b0dcc1ea8555093e129c88e44459aee02ea221c023177a098401185191f5e06c45e6426184c2008c2e544038752100a130c443088a14640118bbd1556008c5d5815b007609842448534888b008c7958b0c888738d4052c02317ce14940528023225d10ee7bb82a488731a7c7854329865237ea211c3430889101e18390ee867b31a45dc420d864a3974106833d159910161c0915710b10f2e0118b0c875f197c2348438869702e4594420d9f0631cc0af8c4a816f086c113819122010296052820d014602dc5268b3d15362e1c0af803b11f60982106c0b70e76072c5108a23146502de01189b9149a2c32052c0b7004602941064261804a3afc18140a580a606341a582610166323c6288c8702be029443d4261860e0d4403b82611b590d46583819716090d2e0118bbd032e2eaa106c307041a0d2c7958077001201fc1308ac7032e2b421a5c77d06962a340cb8a8e869709846d3420d841a09f4795833d832e2b0a13ec197166902de05b873b162a1cec6888489122609f458343298456352c6b3427d804a389c6f440b7804602dc39d830715121cec6d38b1504c3344428c835f06b233ec786420d959a3cac5a240b78e762c3202dc5191be638ac1b940238d6e016c01181a9016e2aca02dc261016e008c1a4827d00b6083402c906c80b702dc02d8aa484c31adc13080b715590a8e1d7843a82a30544472428b83362a9213ace71054909866bf8022816f028c05b413b93b2020205bc34902b202dc011827d00b6048a05bc05b004635fc5df405b8336008a02ad0b51b11008e05b805b0a4a0ca4011812105160cf41a484f502b22e0c24e844f1e8a105402a405b86520a2c05b84df06520d24145852d0276016c1a5420380020c0202dc0230946080c7b8805a84070a2c583818183322c2202dc5c1069211d4145857900461294251805b065219045aa910d1376397c2da8405054626543298b1082770ca4145813b0b9a2e242b78b4a82771e3439a875106520a2c19e83cb162502de05b852506520a2c1a484df02b102de22183290516137c05b828b04ea129205bc33d06a21cdc37087350ea21cbc374802309b21adc02d83d106520d24145852d054a142c4898725084600bc0c084a508be27e458381bf1cce0664584864116aa3dc409d8d4f1cb6082410385c102323a6c17081950406098469c80cd080e2c0c06780b702251296194858888871294194828b09be1734221874b0f19137e1a486b70939110e194828b067a) (ReplayFast.packedGroup 6 0x91428c91011a4a0964096822d1e1a18b47c38d671d02051c1b58152851f11cc0a9c0ad076104b6013811d094e00bc09b82592202011c12285191e1a18b480c8f8702a608dc04482771e5604b480f4259843a081c12c862d04ee0aac39d80ee837318b40dc426d9d0218540dc4259855a09dc30a8e80849f078c5e44243872e02240fe423f872e1172033c5190a6a019c4ac802706560c4411f8e80812f025c12186910d2e232a121c89d0d12227a11fc3d912c1083e129902883ab1ddc698800c839f1a6c34a889c826b1a3c1964127804a00a45444067801e049c09a80671c760134304850a816f412c42e4067801e38ec23685190a6a009c39d800f026a02dc71d848900cd04d6013800f023a1464740906307be0f844ac8e571f0e0bea05bc519016e14d2099cded0d0e121c34c88cc816f049c013800f0a32073c3168133016e1dec7c381351d01073e19588a911461a4c4494127801e38ec0938f0c82bf3ed4359406780ce3fb45d14013802621fc0ea8882812323144648675118d01ee44b88bb0d0a2302032c6950d062332009c1e103ae21ca007c0270e76009c009804700f61464007890f02bd003e0328027094e004c017800f095a011c6968062801f009c009802f00ca01ec43b80f7001e073c0be812b0121073e1c08a31041d003e07b8877008e009c01780630702256415b800f1b923b42007c12b008e0914253811d0a32395c00741b9808e09140178a4b003a090c740415f805e0bb46df9032826f011c1228a4b0371004e07b801281b3226c448827f118d019e0e78bf0802714643bd802700ca129c03d895901b2355c033815f02660e8c17181371f0e004c1b7823e82bf009c03284a701b2355c28c807b12b2019c0af824f05260a5c445424f90a20a54432415f977221dc43081e1109d036601389590a321dec03280d907460b8c7c3813586de28da06cc06502be009c09889e500f614643bd80d910ee09b206cd069004e093c06c86b30cba04d20afc07b004e256428c877b00ca129c08e815f04b20e8c0dc824884b309645e68bb91cb210342bf90d882bf009c03d89590a321dec03284a7023a0a145dc81b90bda396206ccbcd177228c406c857f02bd019e868825300cd0966147885505122142127cbcd17722f6412c85811ada057e44d81df10fd003e0be802f001e426c127815f019107260e483630d2e1a144664363918a1a044644291919e07ac5ec426d90aa0a444324259979a2ee45ec8581012f231c462868d11350196032807b012d093e1d9861104da054c6a2409785e621dc07b841110a90196032824f008e0d8c12c8061012e0c4a1b1c07b00ca21dc07b83631462006c67943638702083e85a885880cb146429d8627004e093c017804700c605f410783b30c62019478e807b10ee03dc1b186a1085a0bb21b1c6730242217c430885510c6214442984e71fa1093e29d86270ce601ec01381210a3221dc07b895910be21841b190d100ce096c127825310c6214442a84e7048209ec1d9885286c7218442f8631023a146442784e9178628c46af801b1d060d8c201850a885b0b1c2ac440d9ac62c4a1b1c5190ef618c43138e57076643e2196c6950d362672192c15f21190b4e4e082d3138a1a5c4c942d38d221a3c344899085670b5c0944281979206645ec427d87b64322130c8a9114e19d445542458bce269a10bc21705023d3a10bc885051222320e4c89b113a19f445040db8d72197472740d981b622d461580d91921019e28480670321057e16b82d30ab1019e67c806680f703dc03d8027042e072429d40c79cae031a03dc87700f6057c5e642178b9e355c7b5820e83d7260444341cf8d762e145be81cf153d072625381311aae07ca0afc15f10a20a5414088650eda214a0c1c889052a0a0445f876d111d057e0e48e17059607ba03dc0a3039633a470b82d700f6060c0e58e1719d2028c196407b804e072c70b8ce719d20b5c0e285190ef6074c05781011c1605dc0f582eb00f611cc785821710ee03dc0af8ccb10d9085e0e58ce91c2e0b5c0808f0b17b2057e43b80f7127d056e35686a706b226ea06bc08f043a0b146a182b4811f0acc158824d1a85009e0138bab004e085c52680d6804f1c94122852b004d016e1eb82a4804f010c02d8ba9048a14647d7805b004e010c55480d7149a023c19f815b02be151c1b9824504c20924013818d00b6010c5dc83251841056e06b8373048a098412480270086016c526818d191a30cc637826302b609f2047c373048a09841248027031a016c19d804317a230c4047832584c609f205dcf450db602ea02dc05b04890bee31e853884a318541384245848a1c9417d82510a32009c0218d1106b20c941b18bdd08b6228a128c519054a0f643bd825085f7009c021840d05f62aa2206c2fb00863444244818717bd05d60ba8fe6848b009c17d8e8106da0134122832b1eb210bc3ca43b399ce3f1413842fb85f63a040268245004e0cac7ac837f0f290bee392802705f63a041ef83e120c635bc77a42fb88be11bc19588a2848b131481f83170c1e10b2093c1cb081a33a470b82d71e15035e09380d7175506e672b8e80835b133c72b412781ae068458640d78086035c5d4812700b71c9419d90630a3214dc02d84cb1c09035e02180d70766049a06bc1b9048a049c392851901ae))))) (q (q (q (ReplayFast.packedGroup 6 0x23e0328673001e11cc600856b08c622ea03dc01900ca01ec5b5819b18e101ee0328019001e023c03d8bd101a606645a440d381ba04f203dc00f00ca0064047816f0c82417439786d10e2201ec588408f990a066c5c1401980ca2fa4069817900ca003c0a98673011e2f4416f801901ae118c011905d0e6e1b8408980f90f2a2f7a06bc73b004601dc65180090271023e3208faf20a23e8c075808f01ae28ea069c06517d205e4032867301a605145e88df700ca003c600813d1621034e032800f02fa2f440bf81b901ba034c59241b986822f4416f8463027a028c54b834f0e6e1b846e0413d805204f20bfc1a5170505f6007806502f241442448c01014615ac1a08127200d05e60328673001e11542398be9042a30020b7c06516220194007816f0052454409e416f97061294664415381ce01e2032c065001e2fbc339865308a211d400787291181052e23a86eb02a5051e2da86690c1e0a9203dc0291e42033c29d90691f810196032858100f504e60518f130f2a142c0e18f5f0442027c67581f31eb213e40c7406580ca01ee3398475029501960a38139001e15ac5e3856b089a19cc007816f0e523ca403b80790012039c03283fd0a7601fc7af81f31ada233a032c077001219cc394867300ca01ec12b8fb91d460bc20b7c00f162d051e3398473028e052a0a9c2f30822263a0a5c44d1175051e33984730272003c2b58bc70ad6051c22686730e52019483c90c300f5051e0518ab5067e11343398025030e122429d8d610b8e01e4153807a82730cfc226800f0272054c0a38bc700460d4c0988bba828f00a419f844d001e052c02c813d06a6051c06e8bcb02630134329833f089a04c20a5c029067e052a098c72d02623cdc39c81bd096a33a479a831682a704e42b5802902a6003c0d28bd682a7444c828414780520d4c792872f019e1c440a3414b86a63c9439780cf0e22442c0a3d051060a41ca0a2c47521b504e633984730272113410a4139801e2fe4014847e826301342b5844d068e194c39a872d1e6e1d4439c84b51c1e0c5c1988266825b003c5e3412b825604b40988c72826f146c26b41318ada32fa097c1271b09010e6d5812f1df2010a097c89b03b2220a033c33900cd04b62b2857d18ed04ae2c081f50ad6322207ac2510549009e348824e801f003c71a802680cb03d403288c50cfe232207ac8c1117a19f445d40b7a0c63a1a023c00b008d029669281d48127179c0a2404f844e013a044c3d91d15021e292894c809f08c481d404383b62202007c0270e76010c0078f0d016e013c31b8088809f013c0138f0d016e18c431b80930d420bac0438e1703d24012043c0b70126003c78686a1010d024e0138043001e024c78680b70c4e18dc31a851907661dec6fc81cb16fe07cc0a5817711ca0294705812f01ea0a145e540db935a26dc4c540b7816e3442063c2d5010502de021800f0126009c28c849f094e100c00780a18a320dcc194835881271c94531408981122ee40cd8b50808b00bc118821f02de33cc0224089833206945a1404786e2011a043c51906b1013e39d8026808f02841d0400f804e003c0238959098a40fc30285191ace1dec251811d009e0a1c32f81390a06397c2e18e831e8616aa027c519098a359c81f877b0946367c08e8f0b087227ac35090c501b605fc09c8395009d011e0078519004e128c299400f804e003c19a804680d33efc200406787aa0f4c7c38532801f003c19d800f084201a40238229043608941138725015e279c5378a51020e0644538816101f6219a023c00f004e047428c80471c0a003c28c8539004e011c08e84a700cd01a60078027023a14640e98f0d015e1dec70240679c123a02023c5190ef5003e0138519001e019c0178047048a01a47b880890126083c05b8179010d02de28c800d1cb6357c14c8381137609f47458e148127009c7b88477005e41d40238245023a024c333812d016e16ac1c88f9e816f082431e82ad059e273a049c0271ee211dc049817d005e41d46a78047048a047411b853b0c7a18b42d583d90485024e013802f20ea011c08e9029001a082403180ad18460e5c151823e8113003c0348f7108aa11cc0338131011208b404988bd016e01847ed839b06d204aa05bc00f00d23dc422a83928127022410e822d00ce011c013802f21790226013800f00d2019c0179075008e091408e8093213602dc29d863d0c5a16ac0448ef503f902de023809f00fd024e013800f00d23dc422a847300ce00bc83a8d4f008e091408e9029001a396c11b82091e56018c049853b0552031c05b4131804e003c0348f7103a904b628c862d04d209f2095c8bd041a210a034c06700d2009c253811d0a32051c2014069804e019c0078e3b0a3204ac034817902fa021e48782f480d3009c0078e3b094e04ac2fa8067005e1464043822d043a0b2c163855d008e0e040568069061e0a3a043c027001e019c01791011c76129c09585f508e6011c12280870c120bd412a8e81025a3e1c1b7836b076104b62d0865b12c9021e013800f1c76019c0178455094e04ac2fa8473023a04dc029812103a63cac1da8f0d20b60a9c1c0904b127225242a2894f129619f4043412b801e019c0968027025606e4013812b026209b41564147805e292a096c027001e38ec239811d00ce129c0178137008e) (q (ReplayFast.packedGroup 6 0x2a419580ab1201014658a906317fe061c7a284890e5e1b4479080dd17aa3d5c0d08bb302f641048798e0b0386014204cc1a901b6026419f84151625036e0d4804d16220cfc7a2844f0e5a1ce418881cb219a131467483890b6e156a04cc1a9162100e678385151dad00de011803717c2008c08b4037806e00340578039028602647b2812506920cac05480ab20c63d5c06d88d3021203b204cc341015e05b404c8101004a3d440d2872f17aa1c4473290f281330d0404c414380722c5206dcc4319be3d6c068845f0da61b4435d86c70e5e3774274835680730d24057803702da418c0d480b5162e072c0e28215211e0804674840b0692117c054832b1eb210a421988fd12c625e44d7825d0ec2050c06d8192806f008c01b803917c100de01b91391629049610a8c0a8073008c0d481a3166500de1a480af009a418c0d480b5024a072c10a908719d240b447d80b301f213341008239004a0c0c38c86cd0e2a36c41a4845f015235541958179022a00e401b897b143a28640e0412583462cfa084c04d0396071410a908719d2080481681012082081c1738d4d08fa3d342c79102814f0fbc254843f1e7d0036012834900460034053800f1f1e3274084902f1941042669180f900463e3c1a4800f020202e461a40a7801a042405780a703720d24237845f07024252053c02317ba1cec78981c3009a37f43ca81b90692029c13c8bf700f203940838267013e0c4c18b801908de117c27c8d41117221e409285ba814f3c4c0e1804d1bfa1e540dc802314ca0d2411f80fd1c16029c03c80c1054a060c1bc902c83070d247f482eb049a11542398183048506e615e824f0372075411f41b9804639fc0dc810309e22e5a127cf13038601348318ebd0692093c17382ef065e40b47218f1b0b4a446c605432f809a37f48318ebb1fd10bbe19482bd9d76008c53282bd193e01dc39d80790012316c6fe8ebd206a03c43c982e71fd2326a15ec24f17f20a7e0118a65009a3af41738f13038606f46fe8ebb06920d045fb8fe9205a145425a8e4306f23dc415290550e55093e0269035047d029e1778c62801b04245268109004a0a7c006824506520cca04ec04d0f2a142c04f8443013900360579057001a0cc403980e517f2008c53280250a1a158c7ec90f70e5a1cc424486c7208237943b7807f013e043464c9045185d003682b80af057a029c5fc80251d5e008c53285631fb243dc39884890d8e37940408dfd00fe40dc0e180fd02ee003481e8e21034e3242053c023049e029c61f8c2f009a1e54086832d813e142a14fc109004a0cb414f8e7f048a0cbc199c1a317690cbe76984d517250a7e01281d5048a0a7a0eac02503aa37fa14fc32f053e0094211432f9da613540d38c12865b008c08480af14ca0cbc1988bf9004a0d042b18fd921ee1cc424486c720820cb2198cbf909aa2eb2197c32f057a03c4039432f804604043ca8bdc865b379475e40a7879a420c053424f834e2f42122c07303ab033c2724179804a0752084c24f021205e40e580df048905e60d48349001e008c7c78c9c8213093c084832d02f107562b981d4865b3e3c0118349001e2d7c19f83c11fce1cbc7148b6282f3008c7c78b5c8213008c0e58349001e0cb40848b6319d203e4080834a82130cb4197802302f204245b04179865a0cbc0e58ce902020d24012832b1eb210a422984e502f22c9a197c0d7042b072c026821519d10cb601181cb0692003c0128b7916ba0134674821516ee40b420a8d1f0ae6123c25a832f0e2e40c43b186bd087e118c29784ef16fa18642f48cba849f0c44196824f17ee2fe40118bdd06620ccc19a834d09121cbc3688f21225a3dc45f9813117f50d367838f4519890cd60128ffb030e3312199c3311eca412c79086d10e5e3c1c5fa4331a0ee06845d6432d865a0ca458b432d96f60d0401285c91ea10ca61a08fde862306a41888b168213347c6c1810886230d2405a43058156210a17bc447178101a6816832b05ee01a47ac42fd8546414217dc51715510b2e1e6841a84f72374478827b11cd0af60d1834c84db09b454e42b7888e2ba2158c0091b410aa6044849a848b117c01082451b8d02667a8872f0da23d5c6e34069809a0f441c881b3054a146c7198e7119e233a431d8429052a01a415e809901263e4400680328547013419b8391053b29747ac429985261ad214bc23121390a561e8839108520bf431d8400821b43b408642939c8a1c2c31b82b0851f0b3407a4131a0ba15ac098428786fe0a16863831684fb2a440d38a9a84db02d454d426987ca43f20afc63702be0ad2133c795009a099a107c613041d099e2858231013e0c5c2688379087503d6138861301e909660268f130f2a070c07e84aa84a321dc14e424f9dd61b4439781031da9091636986d50d8e36c40548df11d1a043a121c34900322f6211fc0f100f1085626283510ab5083e30a82a4841b12d48404209833a05c443541d5891e40c20b9cbc1178e2f0c0b98bba8373008c5f1417f8c6e3dea0bec0011b1d05e62b989aa82df0d0c199414b8d720b2c358413d86de0dc40654139809a3cbc8638da91c35035e0118b0a811f3a9c25c4065854a011e7198316802f005c023401980ca2fa403d80190ce6118c04780d70ad6052a06bc0190ce601ec047806508c6003c64285810295) (ReplayFast.packedGroup 6 0x12240189051001a01b439d819900f7065c5d3406d801a02ec0c040318692003c03d80e3009a0034012852506920d042b78f5521ee361439787350b7a1ba43a88329024a049c0908031090a06fc28a90810e4e12d41df8365062a0c5c1528dc91f2204640ca81f7011201b2093c19717590496006856f068200946c280bb22ad040e0e9906681c700341a4800f01c6040c0cc8c928207038c006810302360094122411b8692003c0cc810d832e3162081c0bb001a0d24007819916b1038e006832903322f3a03dc07b17f102ee0cd800c80f700941a4800f00f501b603685110e4e152c2a4860108f23902036c5db0bba1532034c037001a01a40368a89136a2a243208349001e36cc3978f4515ea0d0482e834f040a2bda036c069006e029c006806d01762a5454b845b020502ee00680a7006e01a403684a502f5022626c832a80db0d24237806d152a0dec54b8349001e2a7409881750e662a7c30c80cf05d20a62036c0290692003c0448ae915de04c4036408980523c1406f834101c501b65748af100da400a034c037001a02bc0448069136a2a22034c349001e418c17e8068811300340448aad04d22a22044c12709ca2ab202bc453056d0146019801c806f00dc02b8e9300a1015e097800d034a2a22028c0af001a029c01b80510046015c7c78aa880af008c02b8aa90e760e0c0268f130f2a142c0e1826f0442027c1058f59062e350404482bb021a2aca044c74f1ebe085a02bc02315521cec1a480891566283408d4051801a05e40118037014e00340578aa9069201441368b9500ad014683180bb069201a4028910f151102ee05d8abb15222b6429f8bd0817702ec54e8abf15ea417c0c340bb8682117c1a7872f01761b4482f8f2081772a2c05d8a9680af3c84368872f03523fbc57e403782aa00dc00680a7015e0e0c092802300ee036c03c800915520d2483187951e2640dc6fe80fd0182060c02b82a4806f00340b68155014e003401b80230396050c5488ad31e5a01347ce891117a1050e0e58349001e008c22d8143152601344888a9702070cfc081414381c2116c0e58349001e3cb436a86d11a361cbc0a18349001e008c0808ce90c3e2b6a01bc0a7001a0d240dc803715b202d45ea40378692029c006803704d906e600681b9152200a487d84e483730554053800d01c206e40e085b922662a5c30183c10c3200e454c819f1ef62a320e0c0e11bad06e607080231bae3d94549419385ca3fa201bc029006d055611f8154830f1114790417b952a06a45764155801a05540bcc349001e09f40d4912082ab05540b6cad5034a2a520aac15515162afc01483411e09055622d815520da2a720aac3411db20d3a0a1c1a91e422bb47ce8af2825f029c0068382824b069c55941099da62a82081c3c115363b841a740e3953a00a42728aee81b706cc0808e7f0eea3a8404140a7954a0036006834902b200341a480a701b600645e440db801a036c0538349001e034c0718377180e1c4c39882f7069d038e31a80250a76122418187130e620d3c21f9069080102f6756850a814f00341a4800f178e036c05e8341014e003405480ab01c62f2417984110ad623c2071cf6906ee3f4c60340bd8692003c06d800d017a2d3c25d8bc908c60d240078124817b00340118bbb001a036c1a483d1054a146c1a0800f015e418c3ca804d218e3cbc18b80bd015210cc14a8845109a0ddc2a0812e81b700341a48159001a2efc00680250692003c8558bc681a70d0419f8c8480f7040c6c3403781c61392006c349015e003401b807b0a4102de1eb80e707cd01ee79483491f1e013478987951bfa3a4c0e1807b00f20224083809f19d63d646a0874f1ebe026471983f70549026627c81f2811301dc00580791e260b0402b906305461b9c29d83ff011101ee7948e931f1e1cec055807b0666302a03dc04d1bfa12cc03d8bd5015220e41318b9e80f7158c054884680af38cc8164037801a00941a480af006e003c02b8023016e1c3404c83cb069e1cbc36887110606122403d8f2101ba41445e5407b80460d2403d8b6681330d24007870d0046026458540b780ae0d2400780db021202dc06984c1024b040c1a4800f069e1cbc6d986d10c82045e8858f2081a7045c09880d320ba2f444fe872e822f009408b872f1e8a3c1c66b41178da21c44790830301ba12248288bd8816f418c1a4807b0692003c05b84751ea21cbc6ca83390f8a14d2084c0990692003c08140db80ae0d2403d8b190692003c89980250c6a117c1a7872f0e6e1c44370830106060ddc2448e4d2232033c25f8794816f0d0419f8cdc813318d40b4843f138e0d3a02bc0570132008c1a4800f08be040c1a7872f0da236cc790864101ba2f2a04cc0231616015e1a4800f20c601a4151805120a23b3c584819f1609014683182a307a20a940d9816d1ef61d3c3738e5b072202241fc8506806f02bc01b802300a22f840118025069206a405a8b5f14122d9419f81871e8a072c20a8489092e1cbc5b08b331c5205541e68b1f1dde00d40428e0b2082069c5a84051815e003401b8099162a01445ff89ed030e3d14244872f0da23c8406e8bd5173e30142498bb32082015c60581cb038a02da02bc33f1e8a1cbc02b8187180a122c5248a4517aa009438883010b7a0f941a48131007230341e486390c4a))) (q (ReplayFast.packedGroup 6 0x2fd2081c319219501160228103024a065c56241258e760782081c1df0a7a3cac0cd81251b6a3ffc5bb8103005e2e8418d8b5d216212dc25e887c82073cac0814045955a066c29e84bd00823cac0928dfd142236d46d38a0f03a6057443a9067005e01140b2806282bb14f47958fff1b6a2ddc0ae8b37005e3e545ae90b1118507860cd8a9483af3e24105824d03e506c61ed860d0549035e28680d682470b8c8a140df83fe022c72b827481af158470740398aea232416c8d611e3e025a002c0390362037c06b80a30702001415440d78146115c0df80ab01ae3d9423781e081af028c05581bf08ae01346fe906303a602bc06b8381000a07840bd8123057611bc75d8ced1f49035e3ca80f903ae069c05c80d683af028c1c0800503ae0aa619180ab037e23e20ebc077000a0e0400581d3015e028c8318457037e02ac0f082bb02460aa4237417582ea02d40bc40df8362075c00680a300aa028c0df80df08ae013477586d51b623f8408741e18702001448241d783c2075c039c17900b201ca0f0c0a305f5075e0108eeb0da63b9c04e40bb822e016405d41b1836200e2091c12308ee24120d8c15900463a7c0d882bd000a0e0422b80ab037e241415d84770c6e3dec48581e303c2075c47688d51396235a15dc32b11f106c601181b105760af6795800c857705ec02a82b78df6373c6bd41b1804606c40bd42499b9a092415242a38a321094152429f8a320a946e183f503e90a761ac866d040a08ac6a5420d86f6083214cc4650d4209f421a429590de219c0f2886884fb38044c1818a84df11941e8839d1f3509b60d3812c848b0e34122426981522a22133d157107d09965568465155d093e0c784ea848b0c2c390873f0775090e06f8b068247118422b8122842f395c7ae42159ade446a106c7491c590056029801482bf0ba40af420986863b0a103c1d30411081619c8e2a809f087c027420187be3dba0fbc9b9001d07d61af800e83ab0d7400741c58aca17ac32988c51e3e23220e1c6531099070616383c4837f02a402a41b9908a211c2a0884c832b25f44ad81e512ed062e2328e84800b00148944187800a172a0c1c005220d060600286fe82f700145e64179800a2dc20bac00516dd05ce0028b7282db00145f54155800a161a0a1c005197904e60028ae48263001465b412f800a330a096c00517d9049e0028c74824b00145b44123800a32d2090c00517d1046e0028bee823300145f84117800a32e2084c0051731035e0028c3881a7001463940bb800a325204ec00517b501ce0028b5a80db00145d54069800a2d1202ac005155500e60028be6804700145de400d961a0016002819b001900160028038801b01cc0028349001e01a45e34005800a066c011800d0146117c002834100a9008e002819b001a028c0028341024100160028f2b001900160068341000a117c091856f06a61cd43a880d7063a02ea002c09d000a0d24039800f00462e2400680a303363222011c005013a0d24039800f001a008c654873b1b862ec4067806d00561394667409d800a0274069834900e6003c00680a303363a7c63f40d3813a0034051810903360d24039800f01a60482084c00d014600141a48073001e027401484bb08be07d4818835709121cbc82886d1022d0276002803980e60d240078039013a042201cc197069200340518038813b1cec58b406d869200340518073001e00b47c5851f013900e60968072800b04640cd8341023215bc08d806d0e76117c7aa872f0e861cd43a887110dd2455c5898d8505fe27dc4f98b0f000a122c2488515037e062c0cc8039061a0fac0ca83c30e020992036c00d1e5601b208dc119024a1cec0e9802302362c2a092c349001a04640e98073001e0104036802d0a3e3e2c04e83211a0e08c46cb411b801a00bc1a48073001e053409c4119868201a408d845f00aa046439d8122823300347958118823701a41a0811b0242048a08dc73b0235048e0348b06823701a41a0811b02320486039845f069e1cbc6d986410245046e006807300d20d24007802d0a3e3e2c04e8172823301a45a58793165d044e2f58653119904260398349001e2ed205dc20d0629029e1bd83b8813316342cc84b11db901ce0348a2c80db2c4c3c98b0480d3028c00640378d5a07ca018ce33054900560e98f83031a21fa006c015069200c40068023155200dc00680a71f1e2ad202bc0e707ae372a01bc349006e074c00a8158806f00dc02b806900da0394039800d141901b602b80371e5201a40068109155901a600680151565015e00a83490062008c00680150692029c03480b515b5003600a8349001a00c60e98158802b00c40118aa90692003c0188ab500da00547948099006d00560188aad00da015c05d856f0682114c7cc872f0e8600c46c3837b003e0fac00a8aa08177015c04cc03109f9015e01880bb00ae0d24237806d006e029c1a0834f0e6e1b8402687951bfa01e445180f9019e03941958113020e0b6404f809919d502ee0368037014e0d0429287250692003c03b8e63053d02260688aa080db01b40188a8880db066c03440318a4e00c4392806d01123e8c07586411f5e14ec839851b0ba202ec257406d81121cec036811b0019038e0cb8bb081770134831833706d20a72044c349001e01b405d8b1680db00342b7834121ee) (q (ReplayFast.packedGroup 6 0x5a48878a8c82d30154015835f08ca0384793801f068a02940d28a9d152e194c4eb8a9880572a9400f805500060a2c0148a9902d22a7c01581ad014a02ac2f58269125906b60a1801f03362a320b4c05502d200e20c7c04f0c6e3ec41748fa520f214740c7825b1c3d050e0d08038823b11c41af40e183ee000a044d07b06b900ae0158afb0ad22c02015c56d0afa2be2001c00306da00ac0448fbb1a2100ae00185190ef6007c4ed82a50e8a000c1b68aa1003e0cec54a80d500522a6428c8aa51fba2a7c170857d0bd626644aa82f3054e14da001c1af03aa06bc1b9801f152e37cc225801f13b60efc28c877b152a0dec0018a8b07c20f7c71d8a9101c237840a1802b15262a3408e8f870359075674f8aad02d311ac0b441af80523f741b98519154a007c0ea81f5064e41ec23883250842142c1c283d507ea19b455085090c1228c446780d1153d00a68008028826f146409b4029805200e600f8a88805300a4205835f1d3e0992014caa5011e00a44ef852b1d3e2ab2014caaf005200e46ce90fd041a029a01cc147035e2b7c56e86530ada00e20d7c38d156e08d455a413986da39ca01bc0f501fe0b34041401f835e00dc00f8aa4806f0a1c0a68138803f007c39d828d002a0d7c0fb807900ee09e40538dd31b3a039c0eb8009049207ac7af807e803f0f94146801500f201dc13c80cf003e00dc7588aae851b2acc143c73b0519048e091838483d701e41fe81ea835f1cec5518287035e2aca143c1ab00290a161af804f009a1e542148425062e0de488f424d858a0a6c07a406587e2381c032424b81ba2c620d8c3390aa206c421e4163809a1e547ac8dfd013e058a11ac653116d08561188049027508263ba82d1059108160829064808f107420f83bf0712011c88f41ff8ca6158446441fd82021dd473f828f010507361ee8101075d057671d80a11a21053639d814d0029056e02980aa829b067c036410d82ee005413c8e9281c7138c276899681b714640ad40bd85aa04a200ac0150a3a0b8c29b4015802a02f4794817a817b00547948e931b3a02f405181f700f20d7c1ae804f00ee374c1fe80090a7601fc2858d411ebe027c67581f309fe43ba05ec0151e523a4c05e802d00820a7c0a681cc817b00547948dd317a22ee46ce8bd91d261cec17980bd20020d741af807b039a08d4025817d1f7a03ec14a807d008501ee28c83731c1a08141c2807a817b00546ce8f2905e6374c5dc8bd90e76063419e80bd0a320dcc0fa82051b560e142a98783119d02f639d80151e5236746e98e93067a06345dc82f3017a10444af40bda0f602f46d5401583fa005401bc0db047d00560ff81fd0e7600dc28c8bd1179e00545dc8ba707062f4c3bf8d2717ad005639d851903a604340ae801501c5057639d81971581043628c815c802b04342b4801483ff07f40ff821501b62f448008fff0e7608245e58c49154d08261048c54846b2ee41798c2d0ada104444d421583fa08fa104cad51d8a322a063cf03018e19c20fec1ff006e146c28c833900f201dc072800b0012020403f82090a1608a411a809f06ba3e0418b824b03fa0852125cf2b064d082601b81ff00ee002403f80810a36146410490011e36082e18b842906bd082601b81ff00ee002403f807901ca02047e3800b1e56146419c820b0412074c1af835d015e10a41c0832706ea293c10a420b83fe01dc0048081006e146c28c897500fe03e403c80e51f8e37f40058f2b0672082c1af835d1b6e10ac21480ab07020c9c1ba81d30496061427f824d015e28fc75e424d83a60934057911a849b02e4517424b89b20e04292900f03e60a9c78a853b09f6092c0e980a91a520934142892f11ba24b42ff84a0850b05542a0877112562cb446d424d812234a42a0867d1255092e0e980af13c23af2105c07700121464104c13b0466089c1048077001201fc005835f0a7610a431e86231e01082628c8077001204ec10f807f0e7614c46a18db71ad20ab20ffc0370a32001201bc03702ed01ee79d8532806f0a9401b842707be01ec11f41cd817a02020e0c04d050905f609d8049020e42fa03dc35f0a6e18dc2384037838201ec152817d006e0a9403c80770a6a14dc0048d5b1bfa020403f8db71d5a435201bc35f06ba14d429b84ff006e356a0e0c2a500f63cac20381c100ee0d7402790ef001214d46a081cd0f29070639d817d1772070402682870f2907060cb8c5282fb01e403b80e500120f8c71b807e814f0114577407b854a07d403d807900ee039400483e3054601fa03dc1f717721cec03d403f85c63d2a01ec5932171001e1c6834306f611041e0870f0e2a1c6c39c873f1a3637bc184820908320edc05383e9000e00f401f82c30bfe16bc1258fd706ce1b7c23d858a82870f040be87468007035471180030e8d049e0e08a7a80d306940cc806880ab049c02a412b88960482093c0a30046066c15e40d38256003c09381430aee034a093c57d0ae2049a0f0c00d01a2042208dc11b11660eb441f411b874e0e94424411785b603b442a409d825a016604e800f00b2046a05ac0b5022d05de0078004808b01145df80a3155905960278e0b01fa11c40bb89fa824b01346fe8795009e0c647ac809f03250116556812500890576020802d1b6a12f46fe8063213e0742092c569024a14f400241259ffe) (ReplayFast.packedGroup 6 0xe94048803f121504460d48b5e81c3035c1af843f0146000c0ff80a901be06a45b240df80760d0c1c68245122a19f448c40d78146000c01280cf016302a406b8b6301622e3206bc0a91f2e070c65640cf99423364054884d0432211c3618541122d024e06180511806047400e80a30006054c8008093171e3e5c657409383522c6203ec01d01860174066808b009e028c001823720c601f46018a8514da06a46248a2b02a629d203ec07d0117012407e807e80fb0174066804f1a8a08dc2f085e700ba030c337801d0146000c054846100fa022c53c8a770ac206a448d8a1702a611c2045d0630bce194c534803b06860e3487a824480fb24c4694893512421a247a5893680a3074c05780510f2a016e05190ee80a303f403e805b0186007402780a3092a014203ec07d0e7603f402e80c30cde007402780a308e20d841939063046e3db432480f710ee022c238875f0dfa11848a240898186047203ec0a3011203f4061804f202a01f408e804f00ba030c337801d00b6054c1af837903fa035c2f9809301d20b9c1cc85230b4a0e6c18b81c90146000c60180a9041e3e5c62e409380b6035c2f98355006e048c109829104a613ac5d8819f1661022607e80c3009e028c71f80888117028c0018bd9049602a40e6408980a211c44b6836109a2033c193405180b643bc1bc9060803b017402780a303ee0d7c1ae801d0186022407e801f00a2022c238805b20a23ff4503851b06f2024c87780cfa0f60c5a062c0c1018a0aaa00fc3e1003d02c61c680e080a3028c044835f018602c4238805d003a013c0fb805b06f20f5c0a980fd01f20d7421f800321de41ec83183171db6363415f8a0b019e014489b853b03e60b64012848901521b7408840518146096402840b18112017400e835d03ee013c051832720f602c4152837f062e350429a40b186ba028c02e801d064e418c83d8d9d0ce600dc04480fd018607dc292804f0672146c1bc83171db636341cd8e3f203a0b9415f8593047202c425780f7002a084c0f98f1d014602ac001813f0146000c0e980a904f6037c09b81550ee21e142d8890d11be23a4479837d0e0d04fe0548bf5026f09ec06f811f89b6139c49540df91b20a2447740b18112030c0b2835e8113017400e808900fd022e0fb80a3031e27a47d2863705d204fc89b405d838e03fc041401d81860d741af801d00ba099427f8fa508e23c3c7fe405d80ba01fc07e80a3003a088c05885e30bca0d140fb80030116416405481b88117028c00e80c320020d14001808b01be047c0cf80151409047e52d8c4914ad037e52c819f14c1022e02e807f01fa028c00e82230162178c2f080c32002023c0fb800302a6367450b8a2714563c3c05486531a510076800834500ba01fc06680fd009e028c11b8ced032607b402d851b0a3a04dc019811f003a022c06f8d6f1ca907b602e807f01fa013c066824c8327017403f80fd009e033411b8ced201e030c1af8e93032503360e980ae80bb074c02e80af040101761ae835f044616342cb8269006e004406684ff0a760174505864700fa1ab40f740cd802207cc0f682f100fa1ab483480cc84d30044061826509fe3e9423881ed07ae01f48a44265a0a23dc423842018092013c11b8ced04020936061835f0327064c2384201a01e00dc00880c32002023c1af804f00b60f5c76f8137019a0fec03e820103e20cdc7c941e59af21ae20d8c1051e5603ba082c0ef020a3e3403f4105800602a40778079004e03c4055838106be20fc0778425054a10a413c8015020a3aec0d881e500ee00246d0900f03fb013c6a285230b32169c3b741e5885211a41c080ab216a07646b482570237046c42041d9908e20ec0f28834836311a405581b110921bb41ae41b181560e9442040ef804e03bc82581b1080907360518e7c836301bc1c081b100063aac5cd80ef039a01145fc81d910b22fdc73a9135063e215a0e6c37b10b106c602980ab004e02a40378b9b079d05c61ee82a5020210dc21e81b108d20b446f34027804e026e0618e72810f05c4043886a804f09941348f651d56073406183dd02020a940d8809b0ece03340fe824d015609dc425883b004e211a13bc0a9000509a6080808284cb0db4061815883fb0a8472840c3818607f400281011a4507f60619035009200441ee81011b4a3d8410281fd04ca33b48ad4265811240d2107cb6717162d0415c8b9081871dd46ff80c3041d05d60ba8235835204b204ec1a90139083e3b380e902020f7401b80cc841b03b470041d986be0a8c6d341d5870a14ca0d7c31b000506b61a18c471f9905a6722840e8287248c2708926824b04a4467411383b2259a070c6531231031616780c5020d035e2c791408073374c02a4003800600e455940a7a0c60492023c653068e01343ca8f13200203e40de80470ed6035a01cc1a9007100ae1078276803f147415240038006050c5514003807200ac00f805500063a7c053402b803e00ac02a81d301c20d7c1ae80a7068a02bc83d832700fe418c07c816501722a82015c05501c20d741a28285064d007e02a8d9d0056007c0a1845900aa4144523835d009e35040e986c91eda02bc877907b20c61e548a9876e803f01540158143003e2f6456080e106be2b642328f27068a2f44052811315ad007e00f8169034a2a7a0b4c143003e)))) (q (q (ReplayFast.packedGroup 6 0x368401a81f71f1e08f4023804f00162ca45108b631d360b2c5c04009802e00ec6d080090396020c00580571ba601dc077403b80fa005c01d807500e6011c00580a3000602a4055807707020024040807f0a16027c1ae8071062e2f840608bfe80fb005c01d8073008e302c023803b002e01cc03a8f2917fe028c0558003015236740058c0d04922f540a384610ca624844758123126e0b7c14188f711c2091c68e403b808e2c5400b803b1ba603ba01dc01706ba0d7c027800b014600ec02e83268077005c8008b0b0146000c01d8b111f9a1c8c3668d5480bb01343ca8f1300ba0cb418b40738e76002c1af801500f201dc03a8279001203c412481d700fe36747af81ea80bb35041bc81d500e1016e005831902c63de2023c04700b601ca023c05b008e017400580a300062dd436b8b2480b7011c00b8dd300ba2c4202cc00b00b1011e02e8017009e002c051840b00b601347c787950a16015c04f8f5919d60c6425a8d4106f213442c885f900fa36741af911f087e0efc0238b89070e2e42023c01706323c4c0de80a3068e011c5c5855f216501f6005840b002e016c3ca804d0a16027c7ac8f8f19d601c4789405b80ba02cc00b805b013a03ec0498d9d16ce0d7422583cd0132143c0d18b33016a01f41a380a6816b072c4b88a34816702741e680a3035a000a053c6530b09027602e800b1605026600b840b00ba002c05180030122072c7e48d9d00fa143404c8b1f18922c8a04cc3cd01f605bc049c0b916b90246005826b010101f6225807c8117013c00581cb1b42020c0248a4080fb002c0518003165628945b2405b80b6005a039c05d01de005a02ec01703461cec292804f0016028c1ae835f00ea01745d38f2900ee00240408da100fe142c0388057013e33ac03e8073176202cc127407386ba0d7c00580750e7601745d38f2900ee0024285807f013e02046d0807119d601f402b80a30156000c26c84710ce60ba47d284ff00e602a40488241011501ce1088d650b1e01ca048c9270a5224b2045c8d90a52237203ec0a312de0c9c28081f280eb374c0d8405d801609e402e823e80e7031c35940719f02120c21d405d8a4a09e4051835f01561cec0018d9d176e187402e83fd02460ac403a405d85be02a402e88f51e4e04a4332905a80bb09e405482df126e24bc47a867d048e0bc412b893280b302040f88083009225ca00bc017001a2934136805902f5015e1108e88803b19c430681b6802f0534006400b803a017400b8057001e01cc3ca801d002e017402b800b011605ca02bc01d00ad005e00e801702f6002c0518003004201f400780dd00e21b546d8809101f204040d4812f075204c2048c01d002e05ec03e80dd0146000c01080710da61b1c0e58fe480fb007404e801d00ba05d43ca807d003a022e080801880fb0074005811880bb00740868057825a007400b81a702f5005e00b80571b4203946dc405780ae00740064017803a005c02ccf290009015e03e806f002f00740ba801d002e030c0058144807f0b4c09a803f0d261a2c4cc403f826a266c34c89d4802f0074002400b83a60074057800b000a072c11e805d018611bc0518da11f1e348c70684811d4e03fc048803e801700741eb801701160164049817501ce3acc02b800b01fe032c50583ec8127016400e808b1e5205d202cc08b018618d402c82e901d20a4c15a815f14a63dec0dd4059814600740bd8059000602a40a68017087e003406e90a500a1016600e8058811700742a1800d00fb0074007823480a33544087401780fa030c00e80a3002e03a4055817b00a2024c3ca80bf0116028c05581d3015e024c027906305ca028c00180a9108620ec41c844b04fe02d442586350261024e0518003017602a4225884280a3074c05781cb1c1a022c11e82e503dd005e06181d3003a02bc051801701fa03fc02881cb1b423e3c706808f047a1204705809199da364412d83aa80a3005c07e81d3015e028c001809120c6013c1728051015220cc421810b1075024600e80c30146000c05d80a908960c1200bc3d7018600743ca864d0192004400b8da102d202ea03ecf29016d0176110822d01fa239201fce0b11c9007601f80c301160244049804d01320c6400e8edb0b3a0c5a00ec093003a022c061803f0122026418c8f130f2a418c0268d9d00ba013c172823700fa0c5c7c08e330b22167c06380a704b6357435982a5018a192a053c093011600fc027906313f501f6045803f20c60074061809907360c3c2c985a500fa085a04cc04f1eb20c5476d839b014e4532049c0a30156028c00180a9018600fc6ce80a3003a0d74193808f011601740278093137a17c404c40c1871a44ec48140998702046a049c0c3007e367406680a3003a0d741938091011601740278093077a1cec06f8d45046e166404c81b50a4607a41528083018201e206fc2eb030a097a049c3810352099a048c03f0116017402780a31f1e072c11e80cd05ca34ac877403f83a602bc01f408988c2037a01fc03f0112072c11e8ee281133e3c02d407d809a125418b403f807e014605180aa807f014402e80c30cde022c00e807d0472024c044815306ba0d7c800839f01ae038408880a3000602a40d48a151706284c2b08931122a1954328838b071e00fc4968e5f09ee13ec46e8929124a16fc0a0403f8bd2) (q (ReplayFast.packedGroup 6 0x792002c027000a006c02a4005836200e400d8465000a056c07680a91d0a09f417180091dee09cc47188e88037008c0bd8181007a03b416d8094800b006c002802302f6060408b400581160012004c3d108ca10d404c8644800b0014048800901330b041e88465086a18341b986350a0d022e002808b012303b40c5408b800a08341ff827c8037001401c801b013e022c0bd8181007a03b4419408b800a03b403e846707a20a647424005800a006c045809f01e617b40d8803d1065022e0d88054800b00140488041015601fc04580f901722c72045c0ab008203cc2f6826300fe2cac045845705b6250c1518206812303cc2f6815b012202645a982db01522342048c00b0bda0242055cb2304c62d4a04fc2551f9d025641980bf10a9024615b8ec1078e2c72002c53d03620012036c21f043a0242029c041010100c60d780308067014c019405d80a601b202dc05300b50166029805880070174001406b80d6000a030c0610005017e02f800281270c7c001402d805a000a017c02f00050106020800280f701ec0fa4089855a0a42032c6730249018e282823a806f00dc124405d8082018a014cfff0051015e33980cc809b0584005404784a601ca01ec053037d007e06980948017002c1af80228017008c005806f200200c40268dfd1e261e5401e809308ca01940238057003e3ff407e827101ce04f431f4057a0021e5414b805c808f008c005806f2002024c28c842100ad00f6011800b00de400401e846b012500f62fd8fdd043e02ca005c06f009a008c0058c9701c1002e044806f009a008c789879501fe03ec2a78317013e0e6c01e8053015601bc3ca8023009a0c5c04f80ff0736164c71f80a9020636742f9800b008d040e05d890b1212241c26d804681f702240378f5d00ae0f5c0494057804601bc1af80ff009a37f43ca8057012636741c280bd00e603ea07fc0ff0f2a38dc7ae40ff9e261e54026854f041503f6011846b07fa02f403e81248127014c1c080a9015602ec41f408980de008c3ca80e706fe3d74246863f06bd01be03780fd012a008c0298d9d017a374c05480ab0126005c047808881fb014c01183e51892041404940fb8bf60492078c3390f8a07541af40ef86e6037205fc247017d020e12382570105021e2358ecd0c6a1022004c009010d03a6004817c81cf00240e040e18012040a06fc009024d0376004813a80d300240344029801200a206bc0090271034e004824281a3002453d40cf80120a02066c00901a5032e004841081930024848401b8012006a062c0091ba1030e00481868183002430440bf801236fa05ec009179102ee00490b4816f00240ac40b580123ab2059c0091e5d02c60048f38814f002450040a5801227fa051c00918f102760048c7e813300245a3409580122efa049c0091781008e0048022812300240e8408b80122c6a041c00905d901f600482f280e7002417a4071801231aa037c009177501b6004819080b700240c4405980120632028c0091691013e0048b42809700245e2404780122f0a01dc009042900d6025814901010086004821f04560bd200bc2b3017a020a005c00b125224b426e89248017047c0a14009808e013c01a835d06be07dc00580a300120d1402d400980b2028c0018009006a011c0fb800b002e36746e98021183a306460f8f97038a30548008bb08043016402380171ba60d7c21f803b175d005e00480a30006011c1af843f001602a400b8c1701a2008402890a518b5016e193828500b9011e0518003006a07dc02380050012016402d817b015601b405486c909760cac0b680a5029e046202dc1a5001101660d08008808f0484005806f021100c67ac83151e261e541bf80308043028c0018009004203443624035801206a400581d3015e00d4027805914aa011c61a805b18823aec38f405b8012028c7cb8002808f0164005812d002e30f46ce8c4503a602bc01a80471886295402780a300060134789879500b63af47e489530ca602a44264059825a00d400b81d3015e016402690631d7a01c46ce806f198d01c602c805b00df112c01dc009014600ec001405b806a04b40e980af00b63c4c023804d1bfa013c3ca901d062e3c6c2c885f920c6254c75e80a30006336c86e8cd480b304b40278035002e074c05780591d76081411b859b0bc609bc539405983a602bc01a812d008e005c051800300b229dc5338a8314e60f342248d9d150901660e980af006a04b4023804f002e01640e38237009201fc0378f471b3a2fda037c12d009e074c057803500b2071c11b804900fe03e404a808f008e028c00180090042033c6dd83cd025a005c051800300de303c6ce8c9c80df074c0578035025a011c004806f0146000c1e68c0f016232ba02cc12d0106028c07c8003001201640ab835f087e03442894047809e072c7c78083047a3a6c045809100b2435c2ad4035825a005c004800b0146000c01a8047187a34847ad80a908c2014436980f90d8e1e5479e8c9c808f00d4339821d01460024037800b1ba6015c09484b90f2a020c0e580ab01ad00d6004800b0146000c01a8d9d1ba60d7c6228cdb087e00ee0548d52806b087c11182210146000c00b81d3015e00240058c3d19a63d6c17286d30d8e37740ab81f2802f002c51e80098012293401d4009801200ec0e5808301f2) (ReplayFast.packedGroup 6 0x11c12a806a802f002400881b100120044339811c802700240d88011801200360bb80b68013012c0068d9d0026002413c8015163200341af8019002e00dc00680a90ce61194011801b007200447ac8d310bf60184037401b8dda002c0ec803b0105006600b867304ae017a00bc00d001200dc23080a90ce6190400c80c1013e005c48f891b0d12247200bc67308ca005c42688490cea212a00cc673001a0024320803f119e11940118f268027006400e8673001a0024320801306c20d6c0108023028e233c03c8011808600e47ac80090c820084339800d06b60d840118147119e178472f8037003609e400a86c9002236f42fb803d1fee164c1158297011a00cc0a840118bc200341b0801b0012190410e85ef00da0124042801121e200ac15783fb07ea0dd413a4049843a00341ad80090c82406c083403d807a17da021c0391eb2002432080210ce600341ad83610046051c4678037044208c42fd85f70d9200f602d8062807300341b0835b0042008c01c839f1d4e012405a80848073003401b80090c820084339835b06c2008c0a388cf04f2005418a803d0d92130c01c403d8f063a5c2fd40238ce6003400d80090c8214ac7ee8064804300341ad867300360304010802306e614ac05083d307363d62011c00d06c20084718867306b60024320814704c100868288008802700243208f0d003200840068037003a19cc00486410076008c01e804701a2004a01ec03b0ce6374c00b88cf00861bb40368fcf01520762010c00d0ce6374c00b80090c82087c7368021052e233c6de8ffc804700346e986730012190401140378ce6003400486410052014c6e9835d035e015c03d802101a1007600c8673001a002432091171f5e119428c801d001600ec0148023807a008402b401d86ba003200cc00d001219040cd80bd08d6445a006c00904f20054061800c801f056c0f18846801314941f280370012008c0bd805505b6003c00e867300ce02a40ad884b108e01a435786a70032212442685af0bfe18843cb87910f0a1e644388d8b106a20dc129805c80d301540ad80a90256210a033c009004605ec16d8090803b0024011817b05b601f4048400f829a003c04d81e101da3b1c03e8854801300dc03b801d08ca0cec0d9835b0316022400c80ed20f605c448882c9001234d200ec35f00ce0074065807d012600dc29283e50bf60194601835d20f6005c0408dfd00d206bc047807b216202540628874812b226c0718895071a32aa034c095113a226c450889f10ea16bc0348e9480cf024c110821f06ba00f683d850b07ae03ba00ec03708d600f4358814b1e1a007201ec0370126026423589510036127403382a5012e147401e40998a76171475c409792a2019c73784008127006401b835d09f614ea03bcd9d00fa005401680a902b601da044c4651d1e062c6bc843701d9010e1ae8501008501e62fd8d3100c301b4030406580ca233c16b82d51e4e1994674851906e60a7477d405786ba005c83d88cf01023f7403685fa807b087412b8e4a806f18d403e803d001e00dc31a8057003234240368635007a00dc02b80191a12096c021802280af05ec08c802305ba015c230898e807b0d7c01bc03d07e60dcc1fe863b0c6a0a941d1807d006e1784684821f043a03d40b380e8807b119401e405d8292017201bc6351a22051c01b8133019d00de00c86351a2214d431d847507fa0d7401b803b20f6142c06e823302cd006600c835d007901a62ff8764807b05ec0a68068803301e4007814d0032032c03e8023113600f40bc856d02e500f6065807d1136060c42a80ed007a225c10481cf0896300a01ec3fd012e046200cc07902f605340078019011201540ad803d108a211c04c8183012620ca04cc02302f2150416d80910d4e2132049c0790112119c1fa82a50a3a18d400780c70d66037c789808102d60102044c63500f20534007814b0d62007406b878680f3367400d852b063200641af8465011e01e431d83fd07e60fe41d18503006a03bc0088e791e0208bc0744079803614ac014846500fa3c9c4678c03011e00dc03e88cf17b210fc06c80cb1132228444a85410826105c6078cb080330064044801b063214ac03c40898032003c044830f01cd0226007807992ea408c26b401989e617942d3851b1c9a01e408c851b058217942d3801900f303c4152405f848e01ca023c247008d006e1af801b0b461654112821b045207ec0fc846508d619b42fb807300be0104285873d07fa022202fc01b08d6089423285a30cda009410d82291f9e01cc2ca85f71db602bc05481c9180638945358f59063202540ec401b86be006c10d8229015a255c8298078803716a4020807f0c7e006c02082f9005e169c2ca822704360d74049805f0bf2134c25784eb1485025601a805c812301540ad8de28117056c41a407780160b6c41d402d805a01da03cc0a9107d012e02580770e7601e4016800b033a06640cb8bd501d6039463180871835012e06481a90192066c0254087878e02e406a80f91d82010403f408384ba3f3a030c19500c2044c4c6406183b607744af403980661322013c04100fe21dc07b8101005200c41c0808f004e020c768402786ba010403f8101005200c4047838110ee03dc42c80bb1462018442d83a71065006e0d78f5880131194043863501be))) (q (q (ReplayFast.packedGroup 4 0xa006c015000a00d40098017003a112c006801901820084679803b2175009e07c8026802b00546fe4027802a01fa00fc00500a5005602080058096007c00280a908ae35ec38a87191b621b3400a8d5501f2405a008c35f002100260088009004d00c60188010807706bc0084017802e300a014c029002100e60048044806f36dc008403580120e02006c00d112d00ce006889480570024051402580122dea011c00916e900560068114801f0024038400b80122d72002c01700220024005830700de003c5be80251c4a2dd47b18005093205fc61d400f802e002400880250e760054712800f18ca36dc630400f860e06ac037400b8012002c054815b0702386441f400b801e422c005400fa0020042005c009002e002c0118b7d002a1cec13c807d001d008e0118009001601347c1873b16ed008e00680090152002c6ee86cb0dde079c0118b77033215a45a98e3b16f5008e39d8022803f066c005400f801a01647c18874801b0024006801f0152007c007800a8047002c02c8f830115007e016800906ba0e0403a81af011e008c015801f115a35d4058402b83c622c2011c00900960d740d7802900ea010405d81df03c621fc128803502ba0372001c0411bfa0374062909f0005008612b8072803b0024238401b8012011404e401980be) (ReplayFast.packedGroup 2 0xb400180088003009c0028029005a003c1bd803100020c04387873921822c2a000c027000a00a4016800f0062000486f8b0a800f00340028027005200dc016800f0062013c05380a500a20dec003820321bd003e002800d033600a40188037011e004474f802b0036003c009c373071a036c01940039c76)) (q (ReplayFast.packedGroup 1 0x4401b8031005a023c00780010072008c0058013004900060068005006e00b4007808700022c940038b39005e000a003c197000d000e006801f000a) (ReplayFast.packedGroup 0 0x12c00680050052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23217 : (runProg 6 (evenMask 217) (s23217,get4 s23217 0) p23217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h22 h34 h36 h38 h44 h71 h72 h74 h80 h85 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s23217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4560 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1329,Z6055,Z1329,Z1329⟩,⟨(R Z2376 u102 102),(R (R Z7285 u10 10) u74 74),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u57 Z3117 57)⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R Z4815 u8 8) u72 72),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u22 Z1505 22),Z6700,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u121 Z2523 121),Z7678,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3271⟩,⟨⟨(R u71 Z765 71),(R Z5019 u36 36),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z6883,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,Z2693,Z3596⟩,⟨⟨Z1031,Z5596,Z1031,Z1031⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z7028,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,Z2879,Z3858⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4696 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1381 91),Z6090,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2409,Z7334,Z2409,Z2409⟩,Z3179⟩,⟨⟨(R u91 Z558 91),(R (R Z4858 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1536,(R (R Z6748 u10 10) u74 74),Z1536,Z1536⟩,⟨Z2578,Z7788,Z2578,Z2578⟩,Z3294⟩,⟨⟨Z883,Z5041,Z883,Z883⟩,⟨(R (R Z1865 u98 98) u108 108),Z6924,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u101 Z2740 101),Z3647⟩,⟨⟨(R u22 (R u21 Z1101 21) 22),(R (R Z5757 u36 36) u120 120),(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨Z2222,(R (R Z7186 u10 10) u74 74),Z2222,Z2222⟩,(R u121 Z2940 121),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4743 u8 8) u72 72),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z1398 27),(R (R Z6214 u10 10) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2436 44),Z7389,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3204⟩,⟨⟨Z648,(R (R Z4888 u8 8) u72 72),Z648,Z648⟩,⟨(R u27 Z1571 27),Z6795,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2621,Z7814,Z2621,Z2621⟩,Z3341⟩,⟨⟨(R Z935 u86 86),Z5131,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 Z1961 37),Z6958,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2811,Z3742⟩,⟨⟨(R Z1173 u7 7),(R Z5847 u120 120),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u37 Z2278 37),(R (R Z7233 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z2956 57),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R (R Z4764 u8 8) u72 72) u120 120),Z187,Z187⟩,⟨Z1447,Z6512,Z1447,Z1447⟩,⟨(R u44 (R u16 Z2454 16) 44),Z7552,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3246⟩,⟨⟨(R u16 Z687 16),Z4990,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u16 Z1626 16),Z6857,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2652,Z7850,Z2652,Z2652⟩,Z3475⟩,⟨⟨Z1008,(R Z5373 u36 36),Z1008,Z1008⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z7005,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,Z2861,Z3799⟩,⟨⟨(R u22 Z1214 22),(R (R Z5964 u10 10) u74 74),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u101 Z2322 101),(R (R Z7262 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 (R u91 Z3029 91) 121),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4588 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1351,Z6068,Z1351,Z1351⟩,⟨(R Z2381 u102 102),(R (R Z7289 u10 10) u74 74),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z4831 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u22 Z1511 22),(R (R Z6714 u10 10) u74 74),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2541,Z7683,Z2541,Z2541⟩,Z3275⟩,⟨⟨(R u16 Z783 16),Z5024,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z6906 u10 10) u74 74),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R Z2699 u120 120),Z3616⟩,⟨⟨Z1036,(R Z5708 u36 36),Z1036,Z1036⟩,⟨Z2170,Z7032,Z2170,Z2170⟩,(R u57 Z2915 57),Z3862⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4712 u120 120),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u91 Z1385 91),Z6098,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,Z7340,Z2415,Z2415⟩,Z3187⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1545,(R (R Z6755 u10 10) u74 74),Z1545,Z1545⟩,⟨(R Z2588 u98 98),Z7792,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3302⟩,⟨⟨(R u22 Z901 22),(R Z5047 u120 120),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R Z1869 u108 108),Z6929,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u22 Z2766 22),Z3665⟩,⟨⟨(R u22 (R u21 Z1105 21) 22),(R Z5765 u36 36),(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨(R u44 Z2229 44),(R (R Z7206 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2944 121),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4748 u8 8) u72 72),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z1403 27),(R (R Z6223 u10 10) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2441 44),Z7503,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3208⟩,⟨⟨(R Z668 u69 69),(R (R (R Z4900 u8 8) u72 72) u120 120),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1585 91),Z6804,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2630,Z7835,Z2630,Z2630⟩,Z3355⟩,⟨⟨(R u91 Z967 91),(R Z5174 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2011,Z6977,Z2011,Z2011⟩,Z2829,Z3749⟩,⟨⟨Z1183,Z5852,Z1183,Z1183⟩,⟨(R u37 Z2287 37),(R (R Z7237 u10 10) u74 74),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2976 121),(R Z4108 u120 120)⟩⟩,⟨⟨⟨Z191,(R (R Z4773 u8 8) u72 72),Z191,Z191⟩,⟨Z1477,Z6596,Z1477,Z1477⟩,⟨Z2469,Z7640,Z2469,Z2469⟩,Z3258⟩,⟨⟨Z707,Z4999,Z707,Z707⟩,⟨Z1647,Z6869,Z1647,Z1647⟩,Z2660,Z3519⟩,⟨⟨Z1014,(R Z5379 u36 36),Z1014,Z1014⟩,⟨(R u121 Z2093 121),Z7010,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2866,Z3821⟩,⟨⟨Z1232,Z6006,Z1232,Z1232⟩,⟨(R Z2350 u38 38),(R (R Z7267 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3052,(R Z4456 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4636 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1357 u74 74),Z6080,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2392,Z7308,Z2392,Z2392⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u22 Z1515 22),Z6720,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u34 Z2555 34),Z7719,(R u34 Z2555 34),(R u34 Z2555 34)⟩,Z3279⟩,⟨⟨(R u16 Z800 16),Z5028,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R Z1812 u103 103),(R (R Z6912 u10 10) u74 74),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u37 Z2712 37),Z3633⟩,⟨⟨Z1040,Z5735,Z1040,Z1040⟩,⟨Z2207,Z7036,Z2207,Z2207⟩,(R u121 Z2932 121),Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4732,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1390 91),(R (R Z6178 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2424,Z7365,Z2424,Z2424⟩,Z3195⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z4872 u8 8) u72 72) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1550 u86 86),(R (R Z6760 u10 10) u74 74),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2592 u98 98),Z7796,(R Z2592 u98 98),(R Z2592 u98 98)⟩,(R Z3311 u120 120)⟩,⟨⟨Z924,(R Z5053 u120 120),Z924,Z924⟩,⟨(R u37 Z1885 37),Z6948,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2784,Z3691⟩,⟨⟨(R u22 Z1109 22),(R (R Z5779 u36 36) u120 120),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u44 Z2236 44),(R (R Z7211 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z2948 57),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4755 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1424 91),Z6262,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u16 Z2445 16),Z7509,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3213⟩,⟨⟨(R u16 Z673 16),Z4910,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1592 91),Z6826,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2642,Z7839,Z2642,Z2642⟩,Z3373⟩,⟨⟨(R u91 Z979 91),(R Z5183 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6983,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z2847,Z3756⟩,⟨⟨(R Z1196 u85 85),(R Z5863 u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2304 101),(R (R Z7243 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2980 121),Z4184⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4783 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1495 u85 85),Z6614,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7662,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3263⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z5008 u120 120),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R Z1655 u80 80),Z6873,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2670 u36 36),Z3563⟩,⟨⟨Z1019,(R Z5408 u120 120),Z1019,Z1019⟩,⟨(R u121 Z2106 121),Z7014,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2870,Z3828⟩,⟨⟨(R (R Z1252 u72 72) u120 120),Z6028,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2356,(R (R Z7271 u10 10) u74 74),Z2356,Z2356⟩,Z3096,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4680 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1377 27),Z6085,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2403,Z7315,Z2403,Z2403⟩,Z3158⟩,⟨⟨(R u91 Z550 91),(R (R Z4854 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1527,Z6727,Z1527,Z1527⟩,⟨Z2563,Z7782,Z2563,Z2563⟩,Z3283⟩,⟨⟨Z830,Z5035,Z830,Z830⟩,⟨Z1850,(R (R Z6916 u10 10) u74 74),Z1850,Z1850⟩,(R u101 Z2729 101),Z3641⟩,⟨⟨(R u22 (R u21 Z1097 21) 22),(R Z5747 u120 120),(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R Z2217 u108 108),(R (R Z7180 u10 10) u74 74),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2936 121),Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4739 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1394,(R (R Z6202 u10 10) u74 74),Z1394,Z1394⟩,⟨(R Z2432 u103 103),Z7374,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3200⟩,⟨⟨(R Z640 u5 5),(R (R Z4883 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1558 27),Z6767,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2606,Z7810,Z2606,Z2606⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z931 u86 86),Z5081,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 Z1901 101),Z6954,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2804 u86 86) u102 102),Z3697⟩,⟨⟨(R u22 Z1114 22),Z5789,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7227 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z2952 57),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4759 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u91 Z1428 91),Z6380,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2449,Z7520,Z2449,Z2449⟩,Z3234⟩,⟨⟨Z680,Z4985,Z680,Z680⟩,⟨Z1606,Z6837,Z1606,Z1606⟩,⟨Z2647,Z7846,Z2647,Z2647⟩,Z3441⟩,⟨⟨Z995,Z5190,Z995,Z995⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z6990,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,(R (R Z2856 u103 103) u120 120),Z3784⟩,⟨⟨Z1206,(R Z5871 u120 120),Z1206,Z1206⟩,⟨(R u101 Z2313 101),(R (R Z7247 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 (R u27 Z3003 27) 57),Z4292⟩⟩,⟨⟨⟨(R (R (R (R Z297 u69 69) u72 72) u86 86) u102 102),(R (R Z4792 u8 8) u72 72),(R (R (R (R Z297 u69 69) u72 72) u86 86) u102 102),(R (R (R (R Z297 u69 69) u72 72) u86 86) u102 102)⟩,⟨Z1500,Z6684,Z1500,Z1500⟩,⟨(R u57 Z2490 57),Z7673,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3267⟩,⟨⟨Z724,(R Z5012 u36 36),Z724,Z724⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6879,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2683,Z3572⟩,⟨⟨Z1027,(R Z5544 u36 36),Z1027,Z1027⟩,⟨(R u44 (R u34 Z2119 34) 44),Z7024,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,Z2875,Z3835⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6036 u10 10) u74 74),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2367,(R (R Z7281 u10 10) u74 74),Z2367,Z2367⟩,(R Z3102 u108 108),(R Z4540 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4564 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1330 u10 10),Z6058,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2377 u102 102),(R (R Z7286 u10 10) u74 74),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R Z4822 u8 8) u72 72) u120 120),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1507,Z6704,Z1507,Z1507⟩,⟨(R u121 Z2525 121),Z7679,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3272⟩,⟨⟨(R u71 Z768 71),Z5021,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R Z6901 u10 10) u74 74),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,(R Z2695 u120 120),Z3613⟩,⟨⟨Z1032,Z5606,Z1032,Z1032⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z7029,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,Z2880,Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4700,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1382 91),Z6092,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2411,Z7337,Z2411,Z2411⟩,Z3180⟩,⟨⟨Z565,(R (R (R Z4861 u8 8) u36 36) u72 72),Z565,Z565⟩,⟨Z1538,(R (R Z6750 u10 10) u74 74),Z1538,Z1538⟩,⟨Z2580,Z7789,Z2580,Z2580⟩,Z3296⟩,⟨⟨(R u22 Z894 22),Z5042,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R (R Z1866 u98 98) u108 108),Z6926,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R Z2748 u85 85),Z3651⟩,⟨⟨(R u22 (R u21 Z1102 21) 22),(R Z5758 u36 36),(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u44 Z2224 44),(R (R Z7187 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2941 121),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4744 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1399 27),(R (R Z6218 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2437,Z7395,Z2437,Z2437⟩,Z3205⟩,⟨⟨Z650,(R (R (R Z4894 u8 8) u72 72) u120 120),Z650,Z650⟩,⟨(R u27 Z1572 27),Z6798,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2623,Z7816,Z2623,Z2623⟩,Z3351⟩,⟨⟨(R u27 Z941 27),Z5141,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1969 37),Z6973,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2813,Z3743⟩,⟨⟨(R u71 Z1180 71),(R Z5848 u120 120),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u37 Z2281 37),(R (R Z7234 u10 10) u74 74),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2973 121),(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4765 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1455 21),Z6570,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u16 Z2455 16),Z7554,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3251⟩,⟨⟨Z691,Z4994,Z691,Z691⟩,⟨Z1628,Z6858,Z1628,Z1628⟩,⟨Z2654,Z7851,Z2654,Z2654⟩,Z3508⟩,⟨⟨Z1011,(R Z5375 u36 36),Z1011,Z1011⟩,⟨(R u57 Z2067 57),Z7006,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2862,Z3816⟩,⟨⟨(R u22 Z1216 22),Z5986,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2325,(R (R Z7263 u10 10) u74 74),Z2325,Z2325⟩,(R u121 (R u91 Z3038 91) 121),(R Z4408 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4608 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1354 u74 74),Z6070,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2382,(R (R Z7290 u10 10) u74 74),Z2382,Z2382⟩,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4836 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1512,Z6715,Z1512,Z1512⟩,⟨(R u34 Z2544 34),Z7699,(R u34 Z2544 34),(R u34 Z2544 34)⟩,Z3276⟩,⟨⟨(R u16 Z793 16),(R Z5025 u120 120),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z6908 u10 10) u74 74),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,Z2700,Z3619⟩,⟨⟨Z1037,(R Z5710 u36 36),Z1037,Z1037⟩,⟨(R u44 Z2172 44),Z7033,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u57 Z2929 57),Z3864⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z4716 u120 120),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u91 Z1387 91),Z6100,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,Z7349,Z2418,Z2418⟩,Z3192⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R Z1547 u86 86),(R (R Z6756 u10 10) u74 74),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2589,Z7793,Z2589,Z2589⟩,Z3303⟩,⟨⟨Z913,Z5048,Z913,Z913⟩,⟨(R (R Z1870 u98 98) u108 108),Z6930,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u22 Z2768 22),Z3668⟩,⟨⟨(R u22 Z1106 22),(R (R Z5770 u36 36) u120 120),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u44 Z2230 44),(R (R Z7207 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2945 121),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4749 u8 8) u72 72),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z1404 27),(R (R Z6224 u10 10) u74 74),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z7504,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3209⟩,⟨⟨(R Z669 u69 69),(R (R Z4901 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1586 91),Z6805,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,Z7836,Z2632,Z2632⟩,Z3357⟩,⟨⟨(R u91 Z971 91),Z5175,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2019,Z6978,Z2019,Z2019⟩,Z2830,Z3750⟩,⟨⟨(R u71 Z1184 71),(R Z5853 u120 120),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u37 Z2290 37),(R (R Z7239 u10 10) u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2977 121),Z4144⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4776 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1483,Z6598,Z1483,Z1483⟩,⟨Z2475,Z7654,Z2475,Z2475⟩,Z3259⟩,⟨⟨Z717,Z5001,Z717,Z717⟩,⟨Z1650,Z6870,Z1650,Z1650⟩,Z2662,Z3539⟩,⟨⟨Z1015,Z5403,Z1015,Z1015⟩,⟨(R u121 Z2096 121),Z7011,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2867,Z3822⟩,⟨⟨(R (R Z1249 u86 86) u120 120),Z6018,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R Z2351 u38 38),(R (R Z7268 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u44 Z3069 44),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4660 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1358 u74 74),Z6081,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2394,Z7309,Z2394,Z2394⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u22 Z1517 22),Z6722,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u34 Z2557 34),Z7721,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3280⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5029,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1813 u103 103),(R (R Z6913 u10 10) u74 74),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u37 Z2714 37),Z3635⟩,⟨⟨Z1041,Z5736,Z1041,Z1041⟩,⟨Z2209,(R (R Z7174 u10 10) u74 74),Z2209,Z2209⟩,(R u121 Z2933 121),Z3874⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z4733 u8 8) u72 72),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u91 Z1391 91),(R (R Z6186 u10 10) u74 74),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2427,Z7366,Z2427,Z2427⟩,Z3196⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z4873 u8 8) u72 72),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R Z1551 u86 86),(R (R Z6761 u10 10) u74 74),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2593 u98 98),Z7803,(R Z2593 u98 98),(R Z2593 u98 98)⟩,(R Z3312 u120 120)⟩,⟨⟨Z925,Z5054,Z925,Z925⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6950,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R (R Z2800 u102 102) u120 120),Z3692⟩,⟨⟨(R u22 Z1110 22),(R Z5780 u36 36),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u44 Z2239 44),(R (R Z7212 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2949 57),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4756 u8 8) u72 72),Z141,Z141⟩,⟨(R u91 Z1425 91),Z6270,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2446 44),Z7513,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3219⟩,⟨⟨(R u16 Z674 16),(R Z4911 u36 36),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1596 91),Z6830,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2644,Z7841,Z2644,Z2644⟩,Z3375⟩,⟨⟨(R u91 Z980 91),Z5184,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6986,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2850,Z3775⟩,⟨⟨Z1201,(R Z5865 u120 120),Z1201,Z1201⟩,⟨(R u101 Z2307 101),(R (R Z7244 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2981 121),(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),(R (R Z4785 u8 8) u72 72),(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨Z1496,Z6664,Z1496,Z1496⟩,⟨(R Z2485 u80 80),Z7663,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3264⟩,⟨⟨(R Z721 u80 80),Z5009,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1656 u80 80),Z6875,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2676,Z3564⟩,⟨⟨Z1021,Z5409,Z1021,Z1021⟩,⟨(R u121 Z2109 121),Z7015,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2871,Z3829⟩,⟨⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R Z6033 u10 10) u74 74),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z2358,(R (R Z7278 u10 10) u74 74),Z2358,Z2358⟩,(R Z3099 u108 108),(R Z4516 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4684,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1378 91),Z6086,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2404,Z7317,Z2404,Z2404⟩,Z3160⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1529,Z6728,Z1529,Z1529⟩,⟨Z2568,Z7783,Z2568,Z2568⟩,Z3284⟩,⟨⟨(R u65 Z859 65),(R Z5038 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1851,Z6920,Z1851,Z1851⟩,(R u101 Z2732 101),Z3642⟩,⟨⟨(R u22 (R u21 Z1098 21) 22),(R Z5748 u120 120),(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨(R Z2219 u108 108),(R (R Z7182 u10 10) u74 74),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2937 121),Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4740 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1395 27),(R (R Z6204 u10 10) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2433 u103 103),Z7384,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3201⟩,⟨⟨(R Z642 u5 5),(R (R (R Z4885 u8 8) u72 72) u120 120),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1559 27),Z6768,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2613,Z7811,Z2613,Z2613⟩,Z3322⟩,⟨⟨(R Z932 u86 86),Z5083,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z6955,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,(R (R (R Z2805 u86 86) u102 102) u120 120),Z3726⟩,⟨⟨(R u22 Z1115 22),Z5793,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7229 u10 10) u74 74),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 Z2953 57),(R (R (R Z4036 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4760 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1429 91),Z6384,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u16 Z2450 16),Z7533,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3236⟩,⟨⟨Z681,Z4986,Z681,Z681⟩,⟨(R u16 Z1620 16),Z6853,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2648,Z7847,Z2648,Z2648⟩,Z3446⟩,⟨⟨Z1001,(R Z5330 u36 36),Z1001,Z1001⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7001,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R (R Z2857 u103 103) u120 120),Z3786⟩,⟨⟨Z1208,Z5954,Z1208,Z1208⟩,⟨(R u101 Z2316 101),(R (R Z7257 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4300 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R (R Z4793 u8 8) u72 72),(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,⟨Z1501,Z6692,Z1501,Z1501⟩,⟨(R u57 Z2499 57),Z7674,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3268⟩,⟨⟨(R u16 Z728 16),(R Z5013 u36 36),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6880,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2687,Z3574⟩,⟨⟨Z1028,(R Z5545 u36 36),Z1028,Z1028⟩,⟨(R u44 (R u34 Z2128 34) 44),Z7025,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,Z2876,Z3839⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z6038,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2368,(R (R Z7282 u10 10) u74 74),Z2368,Z2368⟩,(R Z3103 u108 108),Z4544⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4576 u36 36) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1331 u10 10),Z6060,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2379 u102 102),(R (R Z7287 u10 10) u74 74),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R Z4826 u8 8) u72 72),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u22 Z1508 22),Z6708,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u121 Z2529 121),Z7680,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3273⟩,⟨⟨(R u71 Z770 71),Z5022,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R Z6903 u10 10) u74 74),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R Z2696 u120 120),Z3614⟩,⟨⟨Z1033,(R Z5608 u36 36),Z1033,Z1033⟩,⟨(R (R Z2168 u74 74) u98 98),Z7030,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,Z2884,Z3860⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4704,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u91 Z1383 91),Z6094,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2412,Z7338,Z2412,Z2412⟩,Z3181⟩,⟨⟨(R u44 Z574 44),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1539,(R (R Z6752 u10 10) u74 74),Z1539,Z1539⟩,⟨Z2582,Z7790,Z2582,Z2582⟩,Z3297⟩,⟨⟨(R u22 Z896 22),(R Z5043 u120 120),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R Z1867 u98 98),Z6927,(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2753,Z3661⟩,⟨⟨(R u22 (R u21 Z1103 21) 22),(R Z5760 u36 36),(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R u44 Z2226 44),(R (R Z7203 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2942 121),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4746 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1401 27),(R (R Z6221 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u16 Z2439 16),Z7396,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3206⟩,⟨⟨Z660,(R (R (R Z4898 u8 8) u72 72) u120 120),Z660,Z660⟩,⟨(R u91 Z1580 91),Z6800,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2626,Z7833,Z2626,Z2626⟩,Z3352⟩,⟨⟨(R u27 Z945 27),Z5158,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1970 37),Z6974,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2815,Z3745⟩,⟨⟨Z1181,Z5850,Z1181,Z1181⟩,⟨(R u37 Z2284 37),(R (R Z7235 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2974 121),Z4088⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4766 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1470,Z6580,Z1470,Z1470⟩,⟨Z2463,Z7556,Z2463,Z2463⟩,Z3252⟩,⟨⟨Z705,Z4995,Z705,Z705⟩,⟨Z1641,Z6860,Z1641,Z1641⟩,⟨Z2656,Z7852,Z2656,Z2656⟩,Z3509⟩,⟨⟨Z1012,(R Z5377 u36 36),Z1012,Z1012⟩,⟨(R u57 Z2070 57),Z7007,(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2864,Z3818⟩,⟨⟨Z1219,Z5994,Z1219,Z1219⟩,⟨Z2329,(R (R Z7264 u10 10) u74 74),Z2329,Z2329⟩,(R u121 (R u91 Z3040 91) 121),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1355,Z6072,Z1355,Z1355⟩,⟨Z2388,(R (R Z7291 u10 10) u74 74),Z2388,Z2388⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z455 u74 74),(R (R Z4838 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1513,Z6717,Z1513,Z1513⟩,⟨(R u34 Z2547 34),Z7701,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3277⟩,⟨⟨(R u16 Z796 16),Z5026,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z6909 u10 10) u74 74),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u37 Z2703 37),Z3620⟩,⟨⟨Z1038,(R (R Z5713 u36 36) u120 120),Z1038,Z1038⟩,⟨(R u44 Z2175 44),Z7034,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2930 121),Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4720 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1388 91),(R (R Z6170 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2420,Z7351,Z2420,Z2420⟩,Z3193⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z4868 u8 8) u72 72),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R Z1548 u86 86),(R (R Z6758 u10 10) u74 74),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2590 u98 98),Z7794,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3306⟩,⟨⟨Z918,(R Z5051 u120 120),Z918,Z918⟩,⟨(R u37 Z1879 37),Z6931,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u22 Z2771 22),Z3689⟩,⟨⟨(R u22 Z1107 22),(R Z5771 u36 36),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u44 Z2233 44),(R (R Z7209 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z2946,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4750 u8 8) u72 72),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z1421 91),(R (R Z6226 u10 10) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2443,Z7506,Z2443,Z2443⟩,Z3210⟩,⟨⟨(R Z670 u69 69),(R (R Z4902 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1590 91),Z6821,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,Z7837,Z2639,Z2639⟩,Z3359⟩,⟨⟨(R u91 Z973 91),Z5176,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6979,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z2831,Z3752⟩,⟨⟨(R u71 Z1193 71),Z5854,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u37 Z2291 37),(R (R Z7240 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2978 121),(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4777 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1489,Z6600,Z1489,Z1489⟩,⟨(R Z2482 u108 108),Z7655,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3260⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5003,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1653 u80 80),Z6871,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2665,Z3540⟩,⟨⟨Z1016,(R Z5404 u120 120),Z1016,Z1016⟩,⟨(R u121 Z2100 121),Z7012,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2868,Z3823⟩,⟨⟨(R (R (R Z1250 u72 72) u86 86) u120 120),Z6022,(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R Z2353 u38 38),(R (R Z7269 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3074,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4668,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1364 27),Z6083,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2399,Z7311,Z2399,Z2399⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4851 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u22 Z1518 22),Z6725,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u34 Z2558 34),Z7771,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3281⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z5032 u120 120),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R Z1814 u103 103),(R (R Z6914 u10 10) u74 74),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u37 (R u21 Z2716 21) 37),Z3637⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5737,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2211,(R (R Z7177 u10 10) u74 74),Z2211,Z2211⟩,(R u121 Z2934 121),Z3875⟩⟩,⟨⟨⟨Z88,(R (R Z4735 u8 8) u72 72),Z88,Z88⟩,⟨(R u91 Z1392 91),(R (R Z6190 u10 10) u74 74),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2429 u103 103),Z7367,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3198⟩,⟨⟨Z622,(R (R Z4876 u8 8) u72 72),Z622,Z622⟩,⟨(R Z1552 u86 86),(R (R Z6762 u10 10) u74 74),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2594,Z7807,Z2594,Z2594⟩,(R Z3314 u120 120)⟩,⟨⟨Z929,Z5055,Z929,Z929⟩,⟨(R u101 Z1898 101),Z6951,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R (R Z2802 u86 86) u102 102) u120 120),Z3694⟩,⟨⟨(R u22 Z1111 22),(R (R Z5783 u36 36) u120 120),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u44 Z2242 44),(R (R Z7213 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z2950 57),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4757 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1426 91),Z6284,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2447 44),Z7516,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3220⟩,⟨⟨(R u16 Z675 16),Z4943,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1597 91),Z6833,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2645,Z7843,Z2645,Z2645⟩,Z3376⟩,⟨⟨Z985,(R Z5187 u120 120),Z985,Z985⟩,⟨(R (R Z2036 u8 8) u36 36),Z6987,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R (R Z2853 u103 103) u120 120),Z3776⟩,⟨⟨(R u22 Z1202 22),(R Z5869 u120 120),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u101 Z2310 101),(R (R Z7245 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2982 121),Z4264⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4788 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1498 u85 85),Z6672,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7664,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3265⟩,⟨⟨(R Z722 u74 74),Z5010,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1657 u80 80),Z6876,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2677,Z3566⟩,⟨⟨Z1022,(R Z5412 u120 120),Z1022,Z1022⟩,⟨Z2112,Z7022,Z2112,Z2112⟩,Z2873,Z3830⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6034 u10 10) u74 74),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2359,(R (R Z7279 u10 10) u74 74),Z2359,Z2359⟩,Z3100,Z4532⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4688,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z1379 91),Z6087,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2406,Z7318,Z2406,Z2406⟩,Z3173⟩,⟨⟨(R u91 Z555 91),(R (R Z4856 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1530,Z6729,Z1530,Z1530⟩,⟨Z2571,Z7784,Z2571,Z2571⟩,Z3291⟩,⟨⟨(R u65 Z866 65),Z5039,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1854,Z6921,Z1854,Z1854⟩,(R u101 Z2734 101),Z3644⟩,⟨⟨(R u22 (R u21 Z1099 21) 22),Z5750,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R Z2220 u108 108),(R (R Z7183 u10 10) u74 74),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2938 121),Z3884⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u27 Z1396 27),(R (R Z6210 u10 10) u74 74),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2434 u103 103),Z7385,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3202⟩,⟨⟨Z645,(R (R Z4886 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1560 27),Z6771,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2616,Z7812,Z2616,Z2616⟩,Z3326⟩,⟨⟨Z933,(R Z5084 u120 120),Z933,Z933⟩,⟨(R u37 Z1959 37),Z6956,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2806,Z3727⟩,⟨⟨Z1148,Z5799,Z1148,Z1148⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7230 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 Z2954 57),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4761 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1430 91),Z6392,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2452 44),Z7536,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3239⟩,⟨⟨(R u16 Z685 16),(R Z4987 u120 120),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1621,Z6854,Z1621,Z1621⟩,⟨Z2649,Z7848,Z2649,Z2649⟩,Z3470⟩,⟨⟨Z1002,(R Z5353 u36 36),Z1002,Z1002⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z7003,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,(R Z2858 u103 103),Z3787⟩,⟨⟨Z1210,Z5956,Z1210,Z1210⟩,⟨(R u101 Z2317 101),(R (R Z7259 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4304⟩⟩,⟨⟨⟨(R u71 Z343 71),(R (R Z4794 u8 8) u72 72),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u22 Z1502 22),Z6696,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u121 Z2516 121),Z7675,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3269⟩,⟨⟨(R u71 Z761 71),(R Z5014 u36 36),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6881,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2688,Z3575⟩,⟨⟨Z1029,(R (R Z5547 u36 36) u120 120),Z1029,Z1029⟩,⟨(R u44 Z2129 44),Z7026,(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z2877,Z3841⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z6040,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2371,(R (R Z7283 u10 10) u74 74),Z2371,Z2371⟩,Z3105,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4584 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1344,Z6066,Z1344,Z1344⟩,⟨(R Z2380 u102 102),(R (R Z7288 u10 10) u74 74),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4827 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u22 Z1509 22),Z6712,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2537,Z7682,Z2537,Z2537⟩,Z3274⟩,⟨⟨(R Z773 u80 80),Z5023,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1765,(R (R Z6905 u10 10) u74 74),Z1765,Z1765⟩,(R Z2698 u120 120),Z3615⟩,⟨⟨Z1034,(R Z5610 u36 36),Z1034,Z1034⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z7031,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,Z2885,Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1384 91),Z6096,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,Z7339,Z2414,Z2414⟩,Z3186⟩,⟨⟨(R u16 Z582 16),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1542,(R (R Z6753 u10 10) u74 74),Z1542,Z1542⟩,⟨Z2585,Z7791,Z2585,Z2585⟩,Z3300⟩,⟨⟨Z898,Z5044,Z898,Z898⟩,⟨(R (R Z1868 u98 98) u108 108),Z6928,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2764,Z3663⟩,⟨⟨(R u22 (R u21 Z1104 21) 22),(R Z5761 u36 36),(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u44 Z2227 44),(R (R Z7204 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2943 121),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1402 27),(R (R Z6222 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2440 44),Z7501,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3207⟩,⟨⟨(R Z666 u69 69),(R (R (R Z4899 u8 8) u72 72) u120 120),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1584 91),Z6803,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2627,Z7834,Z2627,Z2627⟩,Z3353⟩,⟨⟨(R u27 Z954 27),Z5160,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1972 37),Z6976,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2827,Z3746⟩,⟨⟨(R u71 Z1182 71),Z5851,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u37 Z2285 37),(R (R Z7236 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2975 121),Z4104⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4768 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1476,Z6592,Z1476,Z1476⟩,⟨Z2464,Z7560,Z2464,Z2464⟩,Z3257⟩,⟨⟨Z706,(R Z4998 u120 120),Z706,Z706⟩,⟨Z1643,Z6862,Z1643,Z1643⟩,Z2658,Z3512⟩,⟨⟨Z1013,(R (R Z5378 u36 36) u120 120),Z1013,Z1013⟩,⟨(R Z2086 u33 33),Z7008,(R Z2086 u33 33),(R Z2086 u33 33)⟩,Z2865,Z3820⟩,⟨⟨(R Z1226 u8 8),Z5998,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2348,(R (R Z7266 u10 10) u74 74),Z2348,Z2348⟩,(R u121 (R u91 Z3041 91) 121),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1356 u74 74),Z6078,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2389,(R (R Z7292 u10 10) u74 74),Z2389,Z2389⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z4842 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u22 Z1514 22),Z6719,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u34 Z2553 34),Z7702,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3278⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5027,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1799,(R (R Z6911 u10 10) u74 74),Z1799,Z1799⟩,(R u37 (R u21 Z2710 21) 37),Z3632⟩,⟨⟨Z1039,(R Z5734 u120 120),Z1039,Z1039⟩,⟨(R u44 Z2179 44),Z7035,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2931 121),Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4724,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1389 91),(R (R Z6172 u10 10) u74 74),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2421,Z7364,Z2421,Z2421⟩,Z3194⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4869 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1549,(R (R Z6759 u10 10) u74 74),Z1549,Z1549⟩,⟨(R Z2591 u98 98),Z7795,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3309⟩,⟨⟨Z923,(R Z5052 u120 120),Z923,Z923⟩,⟨(R u37 Z1880 37),Z6947,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2774 u38 38),Z3690⟩,⟨⟨(R u22 Z1108 22),(R Z5773 u36 36),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u44 Z2235 44),(R (R Z7210 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2947 57),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4752 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1422 91),(R (R Z6228 u10 10) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u16 Z2444 16),Z7507,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3211⟩,⟨⟨Z671,(R (R Z4903 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1591 91),Z6825,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2641,Z7838,Z2641,Z2641⟩,Z3372⟩,⟨⟨(R u91 Z977 91),Z5177,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6980,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2845,Z3754⟩,⟨⟨(R u71 Z1194 71),(R Z5857 u120 120),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u37 Z2296 37),(R (R Z7242 u10 10) u74 74),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z2979 121),Z4180⟩⟩,⟨⟨⟨Z247,(R (R (R Z4780 u8 8) u72 72) u120 120),Z247,Z247⟩,⟨(R Z1494 u85 85),Z6610,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7656,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3262⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5006,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1654,Z6872,Z1654,Z1654⟩,(R Z2668 u36 36),Z3550⟩,⟨⟨Z1018,Z5405,Z1018,Z1018⟩,⟨(R u121 Z2102 121),Z7013,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2869,Z3824⟩,⟨⟨(R (R (R Z1251 u72 72) u86 86) u120 120),Z6026,(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R Z2355 u38 38),(R (R Z7270 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3093,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4676,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1371 27),Z6084,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2401,Z7314,Z2401,Z2401⟩,Z3155⟩,⟨⟨(R u91 Z548 91),(R (R Z4852 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u22 Z1520 22),Z6726,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u34 Z2560 34),Z7774,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3282⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5033,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1817 u103 103),(R (R Z6915 u10 10) u74 74),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u37 (R u21 Z2720 21) 37),Z3639⟩,⟨⟨(R u22 (R u21 Z1096 21) 22),Z5744,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨Z2214,(R (R Z7179 u10 10) u74 74),Z2214,Z2214⟩,(R u121 Z2935 121),Z3876⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4737 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1393 91),(R (R Z6198 u10 10) u74 74),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2430 u103 103),Z7372,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3199⟩,⟨⟨Z634,(R (R Z4882 u8 8) u72 72),Z634,Z634⟩,⟨(R u27 Z1554 27),(R (R Z6763 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2600,Z7809,Z2600,Z2600⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z930 u86 86),Z5056,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 Z1899 101),Z6953,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R (R Z2803 u86 86) u102 102) u120 120),Z3696⟩,⟨⟨(R u22 Z1112 22),(R (R Z5785 u36 36) u120 120),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z7214 u10 10) u74 74),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u57 Z2951 57),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R Z4758 u8 8) u36 36) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1427 91),Z6368,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 (R u16 Z2448 16) 44),Z7519,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,Z3233⟩,⟨⟨Z679,Z4970,Z679,Z679⟩,⟨(R u91 Z1598 91),Z6835,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2646,Z7845,Z2646,Z2646⟩,Z3380⟩,⟨⟨Z989,(R Z5189 u120 120),Z989,Z989⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6988,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R (R Z2855 u103 103) u120 120),Z3780⟩,⟨⟨(R u22 Z1205 22),(R Z5870 u120 120),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u101 Z2311 101),(R (R Z7246 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z2998,Z4272⟩⟩,⟨⟨⟨(R (R (R (R Z296 u69 69) u72 72) u86 86) u102 102),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R (R (R Z296 u69 69) u72 72) u86 86) u102 102),(R (R (R (R Z296 u69 69) u72 72) u86 86) u102 102)⟩,⟨(R Z1499 u85 85),Z6680,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7665,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3266⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5011,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R Z1658 u80 80),Z6877,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2681,Z3568⟩,⟨⟨Z1026,(R Z5532 u36 36),Z1026,Z1026⟩,⟨Z2117,Z7023,Z2117,Z2117⟩,Z2874,Z3833⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6035 u10 10) u74 74),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2365,(R (R Z7280 u10 10) u74 74),Z2365,Z2365⟩,(R Z3101 u108 108),Z4536⟩⟩⟩,⟨⟨⟨⟨Z35,Z4692,Z35,Z35⟩,⟨(R u91 Z1380 91),Z6088,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2407,Z7319,Z2407,Z2407⟩,Z3178⟩,⟨⟨(R u91 Z557 91),(R (R Z4857 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1533,Z6730,Z1533,Z1533⟩,⟨Z2574,Z7785,Z2574,Z2574⟩,Z3293⟩,⟨⟨(R Z878 u85 85),Z5040,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1863,Z6923,Z1863,Z1863⟩,(R u101 Z2738 101),Z3645⟩,⟨⟨(R u22 (R u21 Z1100 21) 22),(R Z5754 u36 36),(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R Z2221 u108 108),(R (R Z7185 u10 10) u74 74),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2939 121),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4742 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u27 Z1397 27),(R (R Z6212 u10 10) u74 74),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2435,Z7386,Z2435,Z2435⟩,Z3203⟩,⟨⟨Z647,(R (R Z4887 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1566 27),Z6777,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2618,Z7813,Z2618,Z2618⟩,Z3339⟩,⟨⟨(R Z934 u86 86),Z5085,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 Z1960 37),Z6957,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2808,Z3729⟩,⟨⟨(R u21 Z1152 21),Z5820,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2276,(R (R Z7232 u10 10) u74 74),Z2276,Z2276⟩,(R u57 Z2955 57),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,(R (R Z4762 u8 8) u72 72),Z183,Z183⟩,⟨Z1446,Z6488,Z1446,Z1446⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7540,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3245⟩,⟨⟨(R u16 Z686 16),Z4988,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u16 Z1622 16),Z6855,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2651,Z7849,Z2651,Z2651⟩,Z3472⟩,⟨⟨Z1005,(R Z5363 u36 36),Z1005,Z1005⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z7004,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,Z2860,Z3789⟩,⟨⟨(R u22 Z1212 22),(R (R Z5962 u10 10) u74 74),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u101 Z2320 101),(R (R Z7260 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4308⟩⟩,⟨⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R Z4795 u8 8) u72 72) u120 120),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1504,Z6698,Z1504,Z1504⟩,⟨(R u121 Z2519 121),Z7676,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3270⟩,⟨⟨(R u71 Z764 71),(R Z5018 u36 36),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6882,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,Z2689,Z3579⟩,⟨⟨Z1030,Z5587,Z1030,Z1030⟩,⟨(R (R Z2164 u98 98) u108 108),Z7027,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z2878,Z3854⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z6053,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2374,(R (R Z7284 u10 10) u74 74),Z2374,Z2374⟩,(R u57 Z3106 57),(R Z4556 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23217 ok23217)
