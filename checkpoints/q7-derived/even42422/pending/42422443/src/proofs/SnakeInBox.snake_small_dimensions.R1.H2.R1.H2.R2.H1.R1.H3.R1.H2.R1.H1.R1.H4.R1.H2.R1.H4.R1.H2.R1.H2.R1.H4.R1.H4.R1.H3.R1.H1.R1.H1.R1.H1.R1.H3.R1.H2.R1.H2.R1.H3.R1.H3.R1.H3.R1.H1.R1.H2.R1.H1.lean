import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s27572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12081004596) (lf 57349) (lf 57349)) (node (lf 163831125229602) (lf 1144019870012129344) (lf 163831125229602) (lf 163831125229602)) (node (lf 14832853147) (lf 87970325725196) (lf 14832853147) (lf 14832853147)) (lf 114852675792889672658419772)) (node (node (lf 11543879812) (lf 7895909108658213191704) (lf 11543879812) (lf 11543879812)) (node (lf 103916265447589) (lf 1144050658216755320) (lf 103916265447589) (lf 103916265447589)) (node (lf 141302345375905) (lf 8781587015776552484896) (lf 141302345375905) (lf 141302345375905)) (lf 141304358772929)) (node (node (lf 18143888236557) (lf 8855446045267516456984) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557138605) (lf 990890333708189708) (lf 106115557138605) (lf 106115557138605)) (lf 132507057823917) (lf 3244337)) (node (node (lf 1008911880453079196) (lf 783720904437121064) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15302459524) (lf 1153035865829670992) (lf 15302459524) (lf 15302459524)) (lf 111830139851395718072385586) (lf 3309953))) (node (node (node (lf 1335443) (lf 131953475846196) (lf 1335443) (lf 1335443)) (node (lf 1062952877965025444) (lf 1035953270164340836) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 123709890977949) (lf 140746884644876) (lf 123709890977949) (lf 123709890977949)) (lf 139104664395965)) (node (node (lf 5704687645) (lf 8264898033328603856920) (lf 5704687645) (lf 5704687645)) (node (lf 1466519) (lf 9150666047623862812768) (lf 1466519) (lf 1466519)) (node (lf 7852630117) (lf 140748495257636) (lf 7852630117) (lf 7852630117)) (lf 3260675)) (node (node (lf 6241361933) (lf 6420223628153316507676) (lf 6241361933) (lf 6241361933)) (node (lf 4362592287) (lf 846775146974248992) (lf 4362592287) (lf 4362592287)) (lf 132507192090799) (lf 3522881)) (node (node (lf 99517145063587) (lf 8855247895680004816936) (lf 99517145063587) (lf 99517145063587)) (node (lf 1712209) (lf 8707556831907562078216) (lf 1712209) (lf 1712209)) (lf 9224480056518695862450) (lf 1144052852273938499))) (node (node (node (lf 1543577607) (lf 15302459492) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622121) (lf 8265006135112823734324) (lf 35737416622121) (lf 35737416622121)) (node (lf 8523620383) (lf 103364428267546) (lf 8523620383) (lf 8523620383)) (lf 1153061708850118846)) (node (node (lf 1253401) (lf 6862999526919656341528) (lf 1253401) (lf 1253401)) (node (lf 12953526441) (lf 806229004821676040) (lf 12953526441) (lf 12953526441)) (node (lf 6913040425) (lf 8781641067768174051376) (lf 6913040425) (lf 6913040425)) (lf 3178773)) (node (node (lf 990895282651873420) (lf 8855220867485170778140) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 70922862567457) (lf 990890335318802468) (lf 70922862567457) (lf 70922862567457)) (lf 8657969263) (lf 3244381)) (node (node (lf 8412526037914533249156) (lf 8855401018067335692328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698569875) (lf 7674638242969750470664) (lf 14698569875) (lf 14698569875)) (lf 2040055) (lf 138548666662936))) (node (node (node (lf 92919001325701) (lf 136354743648356) (lf 92919001325701) (lf 92919001325701)) (node (lf 132504104607913) (lf 9150666030031676768320) (lf 132504104607913) (lf 132504104607913)) (node (lf 8657838161) (lf 7674584212968361459744) (lf 8657838161) (lf 8657838161)) (lf 70926889525345)) (node (node (lf 10404369013426501156891) (lf 963880281621315608) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 1153057303420731400) (lf 1548349) (lf 1548349)) (node (lf 16846282987) (lf 140753327095916) (lf 16846282987) (lf 16846282987)) (lf 3326241)) (node (node (lf 10625756967207516225564) (lf 9150593952646429409308) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197695665) (lf 14765416540) (lf 141300197695665) (lf 141300197695665)) (lf 141303419363565) (lf 3260783)) (node (node (lf 3288670217) (lf 9298275998224501112872) (lf 3288670217) (lf 3288670217)) (node (lf 6510272537) (lf 8707854069482969071624) (lf 6510272537) (lf 6510272537)) (lf 16980599019) (lf 11544100904)))) (node (node (node (node (lf 155655) (lf 14362706006) (lf 155655) (lf 155655)) (node (lf 1342130966965370914) (lf 963886880033259604) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1810525) (lf 6493992581253686394892) (lf 1810525) (lf 1810525)) (lf 141304224768237)) (node (node (lf 11678236806) (lf 8855139800492854706200) (lf 11678236806) (lf 11678236806)) (node (lf 1098981675520925874) (lf 8412724220483030745172) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1153045214430625952) (lf 8781713116566119088160) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304224686305)) (node (node (lf 4093878299) (lf 8486529178191163850776) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472877) (lf 1153019920293822476) (lf 139101174472877) (lf 139101174472877)) (lf 1080994218402152620) (lf 3522869)) (node (node (lf 303139) (lf 954857690277511208) (lf 303139) (lf 303139)) (node (lf 13960290440) (lf 6051162634893771505672) (lf 13960290440) (lf 13960290440)) (lf 2007251) (lf 12482797626))) (node (node (node (lf 73733) (lf 125356808634426) (lf 73733) (lf 73733)) (node (lf 8707709976289488437388) (lf 1117024660526923888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 139103322218709) (lf 9445669791436188024844) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513900345000124)) (node (node (lf 10182981059645284696068) (lf 9150341748868272947224) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1368215) (lf 9372063005305799114848) (lf 1368215) (lf 1368215)) (node (lf 15369789605) (lf 9445669804630327558180) (lf 15369789605) (lf 15369789605)) (lf 3383707)) (node (node (lf 103914654638235) (lf 8855193845887406506012) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575599) (lf 936847139521822752) (lf 12953575599) (lf 12953575599)) (lf 131407411994799) (lf 3293515)) (node (node (lf 125906229436579) (lf 8412580081105698816040) (lf 125906229436579) (lf 125906229436579)) (node (lf 1513271053890756686) (lf 7674566185375712411656) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980582645) (lf 11543969816))) (node (node (node (lf 11208302727) (lf 131955623329876) (lf 11208302727) (lf 11208302727)) (node (lf 1369155862660497448) (lf 9298167918430513791028) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 8523538463) (lf 129752707727386) (lf 8523538463) (lf 8523538463)) (lf 70927023841393)) (node (node (lf 2214797321) (lf 8412526029114077249560) (lf 2214797321) (lf 2214797321)) (node (lf 16711622825) (lf 846775145363636232) (lf 16711622825) (lf 16711622825)) (node (lf 8121098341) (lf 129754989428796) (lf 8121098341) (lf 8121098341)) (lf 3293461)) (node (node (lf 88521357615255) (lf 7084387479601361141788) (lf 88521357615255) (lf 88521357615255)) (node (lf 96718788228420168508112928) (lf 12013928496) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 70926084202545) (lf 3162463)) (node (node (lf 15503532199) (lf 9150593959243499175976) (lf 15503532199) (lf 15503532199)) (node (lf 14832804051) (lf 103363220307976) (lf 14832804051) (lf 14832804051)) (lf 2039929) (lf 102265050841116))) (node (node (node (lf 900803497552822404) (lf 136355548954736) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1080969475564880044) (lf 9372062987713613070400) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8657838173) (lf 8117360113933724549152) (lf 8657838173) (lf 8657838173)) (lf 70926621089857)) (node (node (lf 120407194837147) (lf 1144024266716463128) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064504349) (lf 1112477078286237708) (lf 33539064504349) (lf 33539064504349)) (node (lf 13429788193594314408036) (lf 9445723872015111913552) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260709)) (node (node (lf 106113677910173) (lf 9150620974244193681436) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595545776) (lf 15972810803) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 141303419363505) (lf 3424627)) (node (node (lf 97318121824393) (lf 864790096044884020) (lf 97318121824393) (lf 97318121824393)) (node (lf 8120868889) (lf 9445795890026731372552) (lf 8120868889) (lf 8120868889)) (lf 17114816731) (lf 105564391079976)))) (node (node (node (node (lf 548883) (lf 16107536496) (lf 548883) (lf 548883)) (node (lf 103915728511117) (lf 1008923975818674262) (lf 103915728511117) (lf 103915728511117)) (node (lf 68725718556701) (lf 7674638245168773726220) (lf 68725718556701) (lf 68725718556701)) (lf 139105067049149)) (node (node (lf 11678236806) (lf 7822131139562495524888) (lf 11678236806) (lf 11678236806)) (node (lf 93696104730989123072213014) (lf 9372026969911710318676) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15772459235) (lf 8117360116132747804708) (lf 15772459235) (lf 15772459235)) (lf 141303956119745)) (node (node (lf 51131384569883) (lf 9150620972045170425880) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905906333) (lf 1112485875318915098) (lf 139100905906333) (lf 139100905906333)) (lf 1957999) (lf 3440955)) (node (node (lf 1017911383462019235) (lf 1116987276863143976) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876611) (lf 7674476113383164837896) (lf 876611) (lf 876611)) (lf 2023635) (lf 109964048228416))) (node (node (node (lf 303109) (lf 13423345728) (lf 303109) (lf 303109)) (node (lf 11142328850567662002214) (lf 1144052855360962684) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1135030266232520916) (lf 8117288053041151606810) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2089087)) (node (node (lf 10671562903) (lf 963864888458526744) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 9150666049822886068324) (lf 4362543157) (lf 4362543157)) (node (lf 16443547813) (lf 114361021104176) (lf 16443547813) (lf 16443547813)) (lf 3293449)) (node (node (lf 121508719730843) (lf 864785696924631068) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325087) (lf 1112518861070893088) (lf 12819325087) (lf 12819325087)) (lf 1144046262788374702) (lf 3244369)) (node (node (lf 125906229469349) (lf 1035937876733116456) (lf 125906229469349) (lf 125906229469349)) (node (lf 15034097864) (lf 6936714436824497684488) (lf 15034097864) (lf 15034097864)) (lf 16980549861) (lf 105563317338136))) (node (node (node (lf 22541666164743) (lf 131955757547606) (lf 22541666164743) (lf 22541666164743)) (node (lf 106114751783085) (lf 8265006138411358617658) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843297) (lf 8707800036183045177370) (lf 1843297) (lf 1843297)) (lf 70927023808609)) (node (node (lf 87971199107208) (lf 9371756720948718764056) (lf 87971199107208) (lf 87971199107208)) (node (lf 4094124059) (lf 16577003528) (lf 4094124059) (lf 4094124059)) (node (lf 1925227) (lf 120960238452816) (lf 1925227) (lf 1925227)) (lf 3244315)) (node (node (lf 12819112095) (lf 9298023790048298139676) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744801) (lf 1112503468981616688) (lf 141300197744801) (lf 141300197744801)) (lf 7584194609) (lf 3178861)) (node (node (lf 15503515783) (lf 8855464068462118993960) (lf 15503515783) (lf 15503515783)) (node (lf 16510542034) (lf 120955406614536) (lf 16510542034) (lf 16510542034)) (lf 1153058410315284664) (lf 123155772080156))) (node (node (node (lf 900812294652502148) (lf 139654620758136) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 483379) (lf 1080987069293920352) (lf 483379) (lf 483379)) (node (lf 70925010313249) (lf 8117414157129253093408) (lf 70925010313249) (lf 70925010313249)) (lf 116061638510497148122693696)) (node (node (lf 120409073901723) (lf 9150539907251877609496) (lf 120409073901723) (lf 120409073901723)) (node (lf 11658630518499585720348) (lf 846775145632071692) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1639378441600868452) (lf 9445804943405474496604) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3195179)) (node (node (lf 123708011454623) (lf 9298275991627431346204) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602263833815416992) (lf 17181335680) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 132507057660081) (lf 3187075)) (node (node (lf 101716705222793) (lf 864793394579767354) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794139) (lf 6936669403027247153164) (lf 1794139) (lf 1794139)) (lf 2072701) (lf 123156577386536)))) (node (node (node (node (lf 1204357) (lf 131953073193006) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 1080987067414872160) (lf 130304812884133) (lf 130304812884133)) (node (lf 12839492372788973043740) (lf 114358605185036) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224653533)) (node (node (lf 14161207443) (lf 6641584554839210524696) (lf 14161207443) (lf 14161207443)) (node (lf 1515671) (lf 9150666042126304673878) (lf 1515671) (lf 1515671)) (node (lf 15772442787) (lf 114360215797796) (lf 15772442787) (lf 15772442787)) (lf 9482770506747171569856)) (node (node (lf 33537319477261) (lf 9298275989428408090648) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298023808194401632412) (lf 1112503467505221658) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 110621361578709332567834702) (lf 3309885)) (node (node (lf 10773348921001831055364) (lf 8486285992607378423848) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1917146) (lf 6936669400828223897608) (lf 1917146) (lf 1917146)) (lf 2056371) (lf 1080987063388209219))) (node (node (node (lf 11074117765) (lf 131954281152576) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 9150611976940543574062) (lf 16040452263) (lf 16040452263)) (node (lf 1135030266232471708) (lf 7674584209669826576410) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304358887615)) (node (node (lf 14429642899) (lf 1116987275789402136) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 9372063014101892137072) (lf 12953526453) (lf 12953526453)) (node (lf 135255434215590) (lf 140749300564016) (lf 135255434215590) (lf 135255434215590)) (lf 3244301)) (node (node (lf 121508719730829) (lf 1080958479038808092) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325151) (lf 846775147242684452) (lf 17114325151) (lf 17114325151)) (lf 7584211053) (lf 3227993)) (node (node (lf 125906229436549) (lf 8265096200508301541416) (lf 125906229436549) (lf 125906229436549)) (node (lf 14698586323) (lf 8707601867903835865096) (lf 14698586323) (lf 14698586323)) (lf 16443547829) (lf 123155503644696))) (node (node (node (lf 9740061028098481635332) (lf 136354475212896) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 132504104607919) (lf 8855446067257749012544) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510321697) (lf 8781713113267584204826) (lf 6510321697) (lf 6510321697)) (lf 70927023611969)) (node (node (lf 101165808427144) (lf 9371783742546483036184) (lf 101165808427144) (lf 101165808427144)) (node (lf 1126004373065261234) (lf 1112518859460280328) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16040960235) (lf 129757136912476) (lf 16040960235) (lf 16040960235)) (lf 3178785)) (node (node (lf 1318945) (lf 8412670146501176623132) (lf 1318945) (lf 1318945)) (node (lf 106115557105825) (lf 16577429564) (lf 106115557105825) (lf 106115557105825)) (lf 8657969233) (lf 3309933)) (node (node (lf 26940786647049) (lf 9150620980841263448104) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510272597) (lf 8117504215927661133832) (lf 6510272597) (lf 6510272597)) (lf 8523849851) (lf 117658348077086))) (node (node (node (lf 17985404941) (lf 6641530511643681980440) (lf 17985404941) (lf 17985404941)) (node (lf 1466515) (lf 1117018065336205412) (lf 1466515) (lf 1466515)) (node (lf 70925010214945) (lf 130852622024736) (lf 70925010214945) (lf 70925010214945)) (lf 141304359002337)) (node (node (lf 981886983818403986) (lf 8855401009271242670104) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139101174472891) (lf 9396215820) (lf 139101174472891) (lf 139101174472891)) (lf 139104127639781) (lf 3326251)) (node (node (lf 123708011454617) (lf 1008900885134966814) (lf 123708011454617) (lf 123708011454617)) (node (lf 14295834757) (lf 1062963873282097232) (lf 14295834757) (lf 14295834757)) (lf 1085498367919390896) (lf 3539325)) (node (node (lf 828755251310133384) (lf 1008911881190768704) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6241869851) (lf 8781343810401557757964) (lf 6241869851) (lf 6241869851)) (lf 70926889361469) (lf 136350717116456))))) (node (node (node (node (node (lf 155653) (lf 12483657786) (lf 155653) (lf 155653)) (node (lf 163834346455074) (lf 116561655726164) (lf 163834346455074) (lf 163834346455074)) (node (lf 14698569883) (lf 7674566187574735667212) (lf 14698569883) (lf 14698569883)) (lf 114852675792889672658288700)) (node (node (lf 11544002701) (lf 8264843990133075312664) (lf 11544002701) (lf 11544002701)) (node (lf 134702591025317) (lf 8265105231896812109908) (lf 134702591025317) (lf 134702591025317)) (node (lf 140752589652176) (lf 9445669802431304302624) (lf 140752589652176) (lf 140752589652176)) (lf 141304224751857)) (node (node (lf 33537319477275) (lf 9150593950447406153752) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557138589) (lf 1112510063635562508) (lf 106115557138589) (lf 106115557138589)) (lf 139104396091565) (lf 3260721)) (node (node (lf 1008911880453079192) (lf 810742502201393192) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125358554284164) (lf 1153042462899437660) (lf 125358554284164) (lf 125358554284164)) (lf 2023669) (lf 11274838056))) (node (node (node (lf 89070240841860) (lf 136351522422836) (lf 89070240841860) (lf 89070240841860)) (node (lf 1062946280693858444) (lf 1117018063457157220) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 139103053766869) (lf 8117504218126684389388) (lf 139103053766869) (lf 139103053766869)) (lf 139104127525053)) (node (node (lf 10182836931263069306884) (lf 8412471985918548705304) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1564839) (lf 9298240000213807661152) (lf 1564839) (lf 1564839)) (node (lf 7315693605) (lf 8117504231320823922724) (lf 7315693605) (lf 7315693605)) (lf 3293443)) (node (node (lf 6241624093) (lf 7084306414808068325404) (lf 6241624093) (lf 6241624093)) (node (lf 4228341807) (lf 1112492472791433248) (lf 4228341807) (lf 4228341807)) (lf 140203907735783) (lf 3162443)) (node (node (lf 125905424130211) (lf 9297969753449839362088) (lf 125905424130211) (lf 125905424130211)) (node (lf 1513271053890756686) (lf 8781343808202534502408) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389599349) (lf 85772107743256))) (node (node (node (lf 2617319431) (lf 16107765872) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688745) (lf 8855301945472603127860) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107619359) (lf 8117414153830718210074) (lf 6107619359) (lf 6107619359)) (lf 1148555360443678910)) (node (node (lf 2214797321) (lf 7084360455804573614104) (lf 2214797321) (lf 2214797321)) (node (lf 12953526425) (lf 806234502379896840) (lf 12953526425) (lf 12953526425)) (node (lf 8121098343) (lf 8781713125362212110384) (lf 8121098343) (lf 8121098343)) (lf 3195157)) (node (node (lf 990895282853224588) (lf 6862999529118679597084) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 70922862469153) (lf 1153019921904435236) (lf 70922862469153) (lf 70922862469153)) (lf 7584211025) (lf 3277149)) (node (node (lf 8412526040113556504708) (lf 9150548923247225389096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981902380739747986) (lf 8117360100739585015816) (lf 981902380739747986) (lf 981902380739747986)) (lf 2089207) (lf 139648178307096))) (node (node (node (lf 110511187370117) (lf 138553766936676) (lf 110511187370117) (lf 110511187370117)) (node (lf 864788446912544936) (lf 9298239982621621616704) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510223393) (lf 8117306070738196004896) (lf 6510223393) (lf 6510223393)) (lf 70926889525313)) (node (node (lf 10404369013426366930962) (lf 1008916277895102488) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 806229005090111500) (lf 35738222026805) (lf 35738222026805)) (node (lf 1126030764565946594) (lf 140753461313646) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3178789)) (node (node (lf 10625756967207516225560) (lf 9371954881531346681884) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197695649) (lf 16577691740) (lf 141300197695649) (lf 141300197695649)) (lf 132507192107217) (lf 3285391)) (node (node (lf 3825541129) (lf 9372062974519473537064) (lf 3825541129) (lf 3825541129)) (node (lf 8120885273) (lf 8781641045777941495816) (lf 8120885273) (lf 8120885273)) (lf 16980599003) (lf 95668786282536)))) (node (node (node (node (lf 286727) (lf 15033794656) (lf 286727) (lf 286727)) (node (lf 103915728511141) (lf 1008922876307046484) (lf 103915728511141) (lf 103915728511141)) (node (lf 68725987057749) (lf 90169349013516) (lf 68725987057749) (lf 68725987057749)) (lf 141304224768221)) (node (node (lf 1294470) (lf 9150287705672744402968) (lf 1294470) (lf 1294470)) (node (lf 1098979476296319140) (lf 8855446078252865290324) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140752589553824) (lf 9445795903220870905888) (lf 140752589553824) (lf 140752589553824)) (lf 141304224686273)) (node (node (lf 6241361947) (lf 8855464059666025971736) (lf 6241361947) (lf 6241361947)) (node (lf 139101174472861) (lf 806232304564568090) (lf 139101174472861) (lf 139101174472861)) (lf 1135039063399415980) (lf 3359031)) (node (node (lf 11208532131) (lf 1008900885806055464) (lf 11208532131) (lf 11208532131)) (node (lf 745551) (lf 6493884492663606050824) (lf 745551) (lf 745551)) (lf 2007219) (lf 15033172035))) (node (node (node (lf 2483101701) (lf 131953878499386) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 1144046258291196016) (lf 1433647) (lf 1433647)) (node (lf 123709890928797) (lf 8781641047976964751372) (lf 123709890928797) (lf 123709890928797)) (lf 9445872513899808129212)) (node (node (lf 10182981059645553131524) (lf 810742501127651352) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 2023591) (lf 9372081019704308629600) (lf 2023591) (lf 2023591)) (node (lf 16443613413) (lf 9445723847825856102436) (lf 16443613413) (lf 16443613413)) (lf 3211529)) (node (node (lf 121506840682651) (lf 9150341751067296202780) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575583) (lf 1112503467907874848) (lf 12953575583) (lf 12953575583)) (lf 140203773485231) (lf 3342667)) (node (node (lf 99517413531813) (lf 8855301938875533361192) (lf 99517413531813) (lf 99517413531813)) (node (lf 1513271053890756686) (lf 8117288043145546956808) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16712114405) (lf 95667712540696))) (node (node (node (lf 1237127) (lf 136353669906516) (lf 1237127) (lf 1237127)) (node (lf 1369155863667154990) (lf 9150666023434607001652) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8523472927) (lf 130852219371546) (lf 8523472927) (lf 8523472927)) (lf 70927023841377)) (node (node (lf 88520954929289) (lf 8486313005409049673752) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 9127223304) (lf 16711622809) (lf 16711622809)) (node (lf 7584129065) (lf 130854501072956) (lf 7584129065) (lf 7584129065)) (lf 3326229)) (node (node (lf 10805829787) (lf 9297996768450533867548) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421857) (lf 11812134960) (lf 106115691421857) (lf 106115691421857)) (lf 62129856716849) (lf 3211615)) (node (node (lf 11745419427) (lf 9298167911833444024360) (lf 11745419427) (lf 11745419427)) (node (lf 16443482325) (lf 8117414143935113560072) (lf 16443482325) (lf 16443482325)) (lf 1056889) (lf 105563585773596))) (node (node (node (lf 900812293645844612) (lf 138554572243056) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1080969475564880040) (lf 1008923977697722454) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6510321697) (lf 8707655924293503942688) (lf 6510321697) (lf 6510321697)) (lf 70926620958785)) (node (node (lf 120409073885339) (lf 7896161310237346398232) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723570860085) (lf 806234502648332300) (lf 68723570860085) (lf 68723570860085)) (node (lf 1639371844329750628) (lf 8781713142954398154832) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3309861)) (node (node (lf 123705863954589) (lf 9150666010240467468316) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933595545760) (lf 15973376110) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 132507191877809) (lf 3539315)) (node (node (lf 101716705222821) (lf 1008905284121002036) (lf 101716705222821) (lf 101716705222821)) (node (lf 8120967193) (lf 9445804897225986129928) (lf 8120967193) (lf 8120967193)) (lf 17114816699) (lf 13423149096)))) (node (node (node (node (lf 548899) (lf 16644407416) (lf 548899) (lf 548899)) (node (lf 130304812916909) (lf 1080981569856733270) (lf 130304812916909) (lf 130304812916909)) (node (lf 12839492374438441861204) (lf 8117360102938608271372) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224719085)) (node (node (lf 1204243) (lf 7895918115857467949080) (lf 1204243) (lf 1204243)) (node (lf 1515699) (lf 9150593984532266614870) (lf 1515699) (lf 1515699)) (node (lf 15369789603) (lf 8707655926492527198244) (lf 15369789603) (lf 15369789603)) (lf 141303419248833)) (node (node (lf 2214830093) (lf 9150666008041444212760) (lf 2214830093) (lf 2214830093)) (node (lf 7084401006900703232156) (lf 12013748250) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 69826572574823) (lf 3178813)) (node (node (lf 1351717) (lf 1135001675372658728) (lf 1351717) (lf 1351717)) (node (lf 876635) (lf 8781280757807751200776) (lf 876635) (lf 876635)) (lf 2023603) (lf 123158724870211))) (node (node (node (lf 9463472261) (lf 116561118134336) (lf 9463472261) (lf 9463472261)) (node (lf 11879702695) (lf 8265006131814288850990) (lf 11879702695) (lf 11879702695)) (node (lf 1008927827197329564) (lf 8707583863400931000346) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8658083951)) (node (node (lf 10268893319) (lf 1008900884732313624) (lf 10268893319) (lf 10268893319)) (node (lf 3825639465) (lf 9372026978707803340900) (lf 3825639465) (lf 3825639465)) (node (lf 1099008066820260004) (lf 120958090969136) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326217)) (node (node (lf 103914654638221) (lf 109962706780188) (lf 103914654638221) (lf 103914654638221)) (node (lf 17114325179) (lf 1071955128343183392) (lf 17114325179) (lf 17114325179)) (lf 1144046262788341934) (lf 3260753)) (node (node (lf 125905424130181) (lf 1080973873006903336) (lf 125905424130181) (lf 125905424130181)) (node (lf 16107839688) (lf 90169080578056) (lf 16107839688) (lf 16107839688)) (lf 16980549845) (lf 13423018008))) (node (node (node (lf 9740061028098481635332) (lf 136353804124246) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 132503030849709) (lf 9298023806540972556346) (lf 132503030849709) (lf 132503030849709)) (node (lf 794717) (lf 8781587012478017601562) (lf 794717) (lf 794717)) (lf 70927023808577)) (node (node (lf 101165808427158) (lf 7084387477402337886232) (lf 101165808427158) (lf 101165808427158)) (node (lf 94905178124558541550665754) (lf 936847137911209992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449976939) (lf 129756331606096) (lf 7449976939) (lf 7449976939)) (lf 3277083)) (node (node (lf 10671579287) (lf 9371810766343270563868) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171377) (lf 990890336124108848) (lf 106115557171377) (lf 106115557171377)) (lf 70926084186193) (lf 3195245)) (node (node (lf 8486285992611741450374) (lf 9150611973642008690728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 135254360342678) (lf 129751499767816) (lf 135254360342678) (lf 135254360342678)) (lf 1153058410315284664) (lf 131951865233436))) (node (node (node (lf 1155085) (lf 139654889193596) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 1117015866312949856) (lf 1482931) (lf 1482931)) (node (lf 8657838161) (lf 114359947362336) (lf 8657838161) (lf 8657838161)) (lf 116061638501487749844697152)) (node (node (lf 837756402579759250) (lf 9298113859841822457880) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11658900736126696767516) (lf 1112492471449255948) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 132507057873125) (lf 9445804952201567518828) (lf 132507057873125) (lf 132507057873125)) (lf 3244331)) (node (node (lf 106113677893785) (lf 9372062967922403770396) (lf 106113677893785) (lf 106113677893785)) (node (lf 680003) (lf 17181892736) (lf 680003) (lf 680003)) (lf 141303419117745) (lf 3219847)) (node (node (lf 6789194545579406164104) (lf 1008908582655885370) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 761947) (lf 84671790792716) (lf 761947) (lf 761947)) (lf 68727732019293) (lf 125355600674856)))) (node (node (node (node (lf 1335429) (lf 102266661453876) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 1117015864433901664) (lf 130303739076749) (lf 130303739076749)) (node (lf 12839492374438441811996) (lf 120955675049996) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224653501)) (node (node (lf 14161240211) (lf 6862945483724127797272) (lf 14161240211) (lf 14161240211)) (node (lf 2023609) (lf 9372026971011221946454) (lf 2023609) (lf 2023609)) (node (lf 1053968771944571042) (lf 120957285662756) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 9482770506746634698944)) (node (node (lf 51129505521677) (lf 9372062965723380514840) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298010295745849426076) (lf 806234503990509600) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 110620845065368920025317422) (lf 3350935)) (node (node (lf 10773348927598900822020) (lf 9150368779262130241576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 663631) (lf 84671522357256) (lf 663631) (lf 663631)) (lf 1859795) (lf 1144037459110920259))) (node (node (node (lf 1155205) (lf 136352327729216) (lf 1155205) (lf 1155205)) (node (lf 16040583343) (lf 9372026949020989390894) (lf 16040583343) (lf 16040583343)) (node (lf 6510272591) (lf 96767358402586) (lf 6510272591) (lf 6510272591)) (lf 1153061709118619886)) (node (node (lf 10671546503) (lf 1135001674298916888) (lf 10671546503) (lf 10671546503)) (node (lf 12416622761) (lf 9372081028500401651824) (lf 12416622761) (lf 12416622761)) (node (lf 135255904018598) (lf 8117504237917893689392) (lf 135255904018598) (lf 135255904018598)) (lf 3260685)) (node (node (lf 846764701413228684) (lf 1116987276057837596) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1581121) (lf 12013830180) (lf 1581121) (lf 1581121)) (lf 70926084202605) (lf 3277145)) (node (node (lf 6641602578041397330052) (lf 8855392010868080934952) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295916691) (lf 8781388844198808289288) (lf 14295916691) (lf 14295916691)) (lf 16443416757) (lf 126454038577176))) (node (node (node (lf 1188972293469052932) (lf 138553498501216) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 106114751766697) (lf 9150593972437638709312) (lf 106114751766697) (lf 106114751766697)) (node (lf 794705) (lf 9445795899922336022554) (lf 794705) (lf 794705)) (lf 70926889590897)) (node (node (lf 1269787) (lf 8855301930079440338968) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1071955126732570632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906726115) (lf 130856648556636) (lf 15906726115) (lf 15906726115)) (lf 3211553)) (node (node (lf 35736342749209) (lf 8855401011470265925660) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197728433) (lf 1112510066856788028) (lf 141300197728433) (lf 141300197728433)) (lf 8657969201) (lf 3342701)) (node (node (lf 3288670245) (lf 9371981909726180720680) (lf 3288670245) (lf 3288670245)) (node (lf 8120885333) (lf 8707800026287440527368) (lf 8120885333) (lf 8120885333)) (lf 8389615675) (lf 123155906297886))) (node (node (node (lf 147336437276676) (lf 6862891440528599253016) (lf 147336437276676) (lf 147336437276676)) (node (lf 1482805) (lf 1080990367828803686) (lf 1482805) (lf 1482805)) (node (lf 141302345474257) (lf 140748226822176) (lf 141302345474257) (lf 141302345474257)) (lf 141304358969585)) (node (node (lf 981886983952621714) (lf 9150548914451132366872) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916399665325) (lf 16577036300) (lf 103916399665325) (lf 103916399665325)) (lf 130307900350637) (lf 3440943)) (node (node (lf 864779649745649816) (lf 1144008873956327454) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15369576581) (lf 1112518864292118608) (lf 15369576581) (lf 15369576581)) (lf 1153054011731607728) (lf 3359103)) (node (node (lf 828759099802173576) (lf 1080969475228827712) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 745499) (lf 9445426597056309575692) (lf 745499) (lf 745499)) (lf 68727329366109) (lf 138549740404776))))) (node (node (node (node (node (lf 286725) (lf 12886310976) (lf 286725) (lf 286725)) (node (lf 163834346553390) (lf 117661167353942) (lf 163834346553390) (lf 163834346553390)) (node (lf 16846119067) (lf 8117288045344570212364) (lf 16846119067) (lf 16846119067)) (lf 114852675792889672121417788)) (node (node (lf 94568470126724) (lf 8412417942723020161048) (lf 94568470126724) (lf 94568470126724)) (node (lf 846777897163571364) (lf 8855401042256591503444) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123709823778976) (lf 8707854082677108604960) (lf 123709823778976) (lf 123709823778976)) (lf 141304224751841)) (node (node (lf 51129505521691) (lf 9298167903037351002136) (lf 51129505521691) (lf 51129505521691)) (node (lf 139101174472885) (lf 1112518859728715788) (lf 139101174472885) (lf 139101174472885)) (lf 139104127590573) (lf 3309873)) (node (node (lf 1008911880453062808) (lf 864785697729937448) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15302557828) (lf 1153051258992459884) (lf 15302557828) (lf 15302557828)) (lf 2056437) (lf 1409091))) (node (node (node (lf 1089541) (lf 138550545711156) (lf 1089541) (lf 1089541)) (node (lf 1062952877965025420) (lf 1144039661221429348) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 121510733455517) (lf 8707800028486463782924) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513900345131228)) (node (node (lf 10182981046451145162756) (lf 8486258962213521129496) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1564823) (lf 9372026976508780085344) (lf 1564823) (lf 1564823)) (node (lf 15906676963) (lf 8707800041680603316260) (lf 15906676963) (lf 15906676963)) (lf 3318163)) (node (node (lf 51131384569869) (lf 900812294920142876) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341871) (lf 12013797408) (lf 8523341871) (lf 8523341871)) (lf 132507192058031) (lf 3195211)) (node (node (lf 99517413499043) (lf 7084387486198430908456) (lf 99517413499043) (lf 99517413499043)) (node (lf 184724396580942) (lf 9445426594857286320136) (lf 184724396580942) (lf 184724396580942)) (lf 8121131061) (lf 86871619387416))) (node (node (node (lf 1122439) (lf 17047289982) (lf 1122439) (lf 1122439)) (node (lf 62126769446959) (lf 8855392017465150701620) (lf 62126769446959) (lf 62126769446959)) (node (lf 8523571231) (lf 114359544709146) (lf 8523571231) (lf 8523571231)) (lf 2105473)) (node (node (lf 270361) (lf 900818891721572376) (lf 270361) (lf 270361)) (node (lf 16711688377) (lf 806241099449761800) (lf 16711688377) (lf 16711688377)) (node (lf 7584145449) (lf 114361826410556) (lf 7584145449) (lf 7584145449)) (lf 3227925)) (node (node (lf 1302559) (lf 7084360458003596869660) (lf 1302559) (lf 1302559)) (node (lf 96718788228421268288241712) (lf 1153057305299779620) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7584210993) (lf 3293533)) (node (node (lf 8412526040113757855876) (lf 8486511172588747358248) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1744981) (lf 8707655911099364409352) (lf 1744981) (lf 1744981)) (lf 2023655) (lf 11544002588))) (node (node (node (lf 110512261243017) (lf 131956831289446) (lf 110512261243017) (lf 110512261243017)) (node (lf 8855301943827497320616) (lf 9372026958916594040896) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8657838113) (lf 96767761055776) (lf 8657838113) (lf 8657838113)) (lf 70926889394241)) (node (node (lf 87421711769747) (lf 1080973871933161496) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026781) (lf 1112473779751305228) (lf 35738222026781) (lf 35738222026781)) (node (lf 1941613) (lf 8707854109065387671632) (lf 1941613) (lf 1941613)) (lf 3195173)) (node (node (lf 10625756967207516209176) (lf 9298185919634883772444) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197630113) (lf 15839158380) (lf 141300197630113) (lf 141300197630113)) (lf 132507192107185) (lf 3309935)) (node (node (lf 97318121824421) (lf 9372080988917983051816) (lf 97318121824421) (lf 97318121824421)) (node (lf 8120967253) (lf 9445723832432693313544) (lf 8120967253) (lf 8120967253)) (lf 16980598971) (lf 98967321215016)))) (node (node (node (node (lf 548871) (lf 15302230116) (lf 548871) (lf 548871)) (node (lf 97318390243469) (lf 1080980470345105492) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332555767837) (lf 7674584201973245181964) (lf 53332555767837) (lf 53332555767837)) (lf 141304224768189)) (node (node (lf 1425542) (lf 9297861658262689251352) (lf 1425542) (lf 1425542)) (node (lf 1098981675319574692) (lf 9150593983432754987092) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1153045214430625952) (lf 96768029491236) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141303956250849)) (node (node (lf 33537051025421) (lf 9150611964845915668504) (lf 33537051025421) (lf 33537051025421)) (node (lf 103915996946589) (lf 806234503587856410) (lf 103915996946589) (lf 103915996946589)) (lf 1135037413930598572) (lf 3424567)) (node (node (lf 15235063971) (lf 1026915284315570216) (lf 15235063971) (lf 15235063971)) (node (lf 876623) (lf 6936606350433440595976) (lf 876623) (lf 876623)) (lf 2056439) (lf 16107044931))) (node (node (node (lf 106501) (lf 136351925076026) (lf 106501) (lf 106501)) (node (lf 4228259887) (lf 1135043457082949752) (lf 4228259887) (lf 4228259887)) (node (lf 139103322218653) (lf 9445723834631716569100) (lf 139103322218653) (lf 139103322218653)) (lf 9335178535360133824700)) (node (node (lf 10182981059645553180676) (lf 109962706747416) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 2023575) (lf 8855473108646722584676) (lf 2023575) (lf 2023575)) (node (lf 134706081079461) (lf 9445795905419894161444) (lf 134706081079461) (lf 134706081079461)) (lf 3227913)) (node (node (lf 103914386186381) (lf 810742501396086812) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114341567) (lf 990890335050367008) (lf 17114341567) (lf 17114341567)) (lf 1144046262788374758) (lf 3178833)) (node (node (lf 95119098552453) (lf 9298023796645367906344) (lf 95119098552453) (lf 95119098552453)) (node (lf 184725470445649) (lf 8707583853505326350344) (lf 184725470445649) (lf 184725470445649)) (lf 16712114389) (lf 98966247473176))) (node (node (node (lf 1368199) (lf 123159664394326) (lf 1368199) (lf 1368199)) (node (lf 1369155863667154984) (lf 9298239976024551850036) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 12913288357932333449246) (lf 140747824168986) (lf 12913288357932333449246) (lf 12913288357932333449246)) (lf 70927023841345)) (node (node (lf 101715631349897) (lf 8855247886883911794712) (lf 101715631349897) (lf 101715631349897)) (node (lf 9150449853405299277976) (lf 12013600776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8120999977) (lf 140750105870396) (lf 8120999977) (lf 8120999977)) (lf 3162395)) (node (node (lf 105014166282395) (lf 8265006121918684200988) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197744829) (lf 16577331248) (lf 141300197744829) (lf 141300197744829)) (lf 8657969261) (lf 3277151)) (node (node (lf 15503515811) (lf 9371954888128416448552) (lf 15503515811) (lf 15503515811)) (node (lf 134155184283858) (lf 8781496930589865377800) (lf 134155184283858) (lf 134155184283858)) (lf 141303956283577) (lf 116558702215196))) (node (node (node (lf 7379454317793297612932) (lf 139654083887216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1080969475564863656) (lf 1080981571735781462) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 70925010313297) (lf 8781442900588476366880) (lf 70925010313297) (lf 70925010313297)) (lf 70926084087873)) (node (node (lf 102815008776339) (lf 8265096191712208519192) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738221977629) (lf 806241099718197260) (lf 35738221977629) (lf 35738221977629)) (node (lf 1639378441600868458) (lf 9445795929609149972560) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3326245)) (node (node (lf 106113677910169) (lf 9298239962830412316700) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933595480224) (lf 15972884590) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 141303419347153) (lf 3252619)) (node (node (lf 97318121808009) (lf 1080962878159061044) (lf 97318121808009) (lf 97318121808009)) (node (lf 1549304248956272664) (lf 5903651734897633214476) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 16846250171) (lf 116559507521576)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912842876) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 130304007577741) (lf 1117010366875762774) (lf 130304007577741) (lf 130304007577741)) (node (lf 12839366271999406669852) (lf 103363488743436) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224719069)) (node (node (lf 221203) (lf 9150296712871999160344) (lf 221203) (lf 221203)) (node (lf 1564857) (lf 9371954913417183887446) (lf 1564857) (lf 1564857)) (node (lf 15772475619) (lf 8781442902787499622436) (lf 15772475619) (lf 15772475619)) (lf 9482770506747171700960)) (node (node (lf 4093911069) (lf 9298239960631389061144) (lf 4093911069) (lf 4093911069)) (node (lf 9298023808194401697964) (lf 16577151002) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 69826572574767) (lf 3195197)) (node (node (lf 55528894308389) (lf 1144008874627416104) (lf 55528894308389) (lf 55528894308389)) (node (lf 1486246157188972610) (lf 9445363544462503018504) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2056419) (lf 131954818023491))) (node (node (node (lf 11074084997) (lf 123158187999296) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 8855301942174068244526) (lf 12819243183) (lf 12819243183)) (node (lf 1135030266232520860) (lf 6493992588950267789338) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 115457138711704186634747966)) (node (node (lf 14429659287) (lf 1026915283241828376) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 9150666050922397696102) (lf 8120639541) (lf 8120639541)) (node (lf 135255904018658) (lf 129754184122416) (lf 135255904018658) (lf 135255904018658)) (lf 3178765)) (node (node (lf 121506840682637) (lf 954857689472204828) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819226783) (lf 1153019921635999776) (lf 12819226783) (lf 12819226783)) (lf 1144045712696983726) (lf 3293521)) (node (node (lf 99517413499013) (lf 1117002670025932840) (lf 99517413499013) (lf 99517413499013)) (node (lf 16107962577) (lf 7674584199774221926408) (lf 16107962577) (lf 16107962577)) (lf 16980549813) (lf 116558433779736))) (node (node (node (lf 1188963496369373188) (lf 139652339056726) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 106114751783081) (lf 9298167921729048674362) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510321745) (lf 8707854079378573721626) (lf 6510321745) (lf 6510321745)) (lf 70927023743073)) (node (node (lf 101165338640520) (lf 8264979098121896673304) (lf 101165338640520) (lf 101165338640520)) (node (lf 105016045559963) (lf 990890333439754248) (lf 105016045559963) (lf 105016045559963)) (node (lf 893035) (lf 130855843250256) (lf 893035) (lf 893035)) (lf 3293467)) (node (node (lf 12819095707) (lf 1035937875927810076) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171361) (lf 1062947930162167856) (lf 106115557171361) (lf 106115557171361)) (lf 70926084186161) (lf 3244397)) (node (node (lf 1384489) (lf 9371972902526925963304) (lf 1384489) (lf 1384489)) (node (lf 135254360342678) (lf 130851011411976) (lf 135254360342678) (lf 135254360342678)) (lf 136905708437688) (lf 136349911810076))) (node (node (node (lf 147336437276676) (lf 6198808653873847435288) (lf 147336437276676) (lf 147336437276676)) (node (lf 1532083) (lf 1035953272043389028) (lf 1532083) (lf 1532083)) (node (lf 6510223393) (lf 120957017227296) (lf 6510223393) (lf 6510223393)) (lf 141304359002361)) (node (node (lf 981871590655615122) (lf 9371900836136794882072) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11658900736126696718364) (lf 9395658764) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 139104396091627) (lf 3260715)) (node (node (lf 123705863938201) (lf 9372080982320913285148) (lf 123705863938201) (lf 123705863938201)) (node (lf 811075) (lf 990906279244038224) (lf 811075) (lf 811075)) (lf 1153054011731837136) (lf 3375485)) (node (node (lf 828759099802173604) (lf 1080966176693944378) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6241869907) (lf 7674539165976971395084) (lf 6241869907) (lf 6241869907)) (lf 70926889492573) (lf 126455112319016)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 1135030262943416416) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709890978005) (lf 129751768203276) (lf 123709890978005) (lf 123709890978005)) (lf 141304224522429)) (node (node (lf 945853788618670227) (lf 7822176175558769311768) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564851) (lf 8855464099248444571744) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 129753378816036) (lf 1876069) (lf 1876069)) (lf 9482761497348356702400)) (node (node (lf 51131384602653) (lf 9372080980121890029592) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298023808193998979228) (lf 806241101060374560) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 110621361578709332567638062) (lf 3375425)) (node (node (lf 10773348927599102173188) (lf 6862999535715749363752) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 7449747535) (lf 7674539163777948139528) (lf 7449747535) (lf 7449747535)) (lf 1859763) (lf 1144046255204073539))) (node (node (node (lf 1351813) (lf 138551351017536) (lf 1351813) (lf 1351813)) (node (lf 1071961176731410598) (lf 8264979113515059462196) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8523620439) (lf 7674638252865355120666) (lf 8523620439) (lf 8523620439)) (lf 9445881521099734106302)) (node (node (lf 14429708439) (lf 1144008873553674264) (lf 14429708439) (lf 14429708439)) (node (lf 12416622745) (lf 806221308240166920) (lf 12416622745) (lf 12416622745)) (node (lf 7584145509) (lf 8781587024572645507120) (lf 7584145509) (lf 7584145509)) (lf 3293453)) (node (node (lf 990879889489084556) (lf 1135001674567352348) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738221944865) (lf 16577232932) (lf 35738221944865) (lf 35738221944865)) (lf 62129856946257) (lf 3178845)) (node (node (lf 8412526040113757855906) (lf 9150539916047970631720) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14698602707) (lf 9445471630853560107016) (lf 14698602707) (lf 14698602707)) (lf 9298276040562678857908) (lf 131951596797976))) (node (node (node (lf 92919001325703) (lf 139653010145376) (lf 92919001325703) (lf 92919001325703)) (node (lf 132503030833321) (lf 9298167925027583557696) (lf 132503030833321) (lf 132503030833321)) (node (lf 1056865) (lf 6493992592248802672672) (lf 1056865) (lf 1056865)) (lf 70926889590881)) (node (node (lf 10404224882845128286226) (lf 9150449835259330035736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126003273486450842) (lf 1112519958971924488) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846266603) (lf 140752253354076) (lf 16846266603) (lf 16846266603)) (lf 3244321)) (node (node (lf 10625612834976808796184) (lf 8412724189696705167388) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197728417) (lf 13960110160) (lf 141300197728417) (lf 141300197728417)) (lf 7583965233) (lf 3162479)) (node (node (lf 31338833158153) (lf 9150666016837537234984) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839167513) (lf 8781587002582412951560) (lf 5839167513) (lf 5839167513)) (lf 8523833435) (lf 131951999451166))) (node (node (node (lf 94568470126724) (lf 7084252369413516525592) (lf 94568470126724) (lf 94568470126724)) (node (lf 4094074917) (lf 1117019164847833190) (lf 4094074917) (lf 4094074917)) (node (lf 123709890896033) (lf 8117504229121800667168) (lf 123709890896033) (lf 123709890896033)) (lf 141304358969569)) (node (node (lf 1286173) (lf 9298122867041077215256) (lf 1286173) (lf 1286173)) (node (lf 103916399599773) (lf 936847138179645452) (lf 103916399599773) (lf 103916399599773)) (lf 139104127639725) (lf 3178801)) (node (node (lf 1008894837821505688) (lf 8855247890182446678046) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15302557896) (lf 1071971072536854608) (lf 15302557896) (lf 15302557896)) (lf 1153054011597390000) (lf 3383707)) (node (node (lf 828759099802157192) (lf 1116998272247857216) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14832853203) (lf 6493974566855176880140) (lf 14832853203) (lf 14832853203)) (lf 68726792364093) (lf 139649252048936))))) (node (node (node (node (node (lf 548869) (lf 1638572) (lf 548869) (lf 548869)) (node (lf 163834346553378) (lf 131954818515056) (lf 163834346553378) (lf 163834346553378)) (node (lf 1126020867820241050) (lf 9445453618654073847820) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 114852675792886373586534460)) (node (node (lf 11745353863) (lf 8486204919017992585240) (lf 11745353863) (lf 11745353863)) (node (lf 9002857885867424759972) (lf 9150548947436481200212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140752589652128) (lf 9445723845626832846880) (lf 140752589652128) (lf 140752589652128)) (lf 141304224751809)) (node (node (lf 1946378253) (lf 9371954879332323426328) (lf 1946378253) (lf 1946378253)) (node (lf 106115557073053) (lf 1071955127001006092) (lf 106115557073053) (lf 106115557073053)) (lf 1135039063399416036) (lf 3375413)) (node (node (lf 1335331) (lf 109962706878504) (lf 1335331) (lf 1335331)) (node (lf 14027399305) (lf 5682227753418909384712) (lf 14027399305) (lf 14027399305)) (lf 2007267) (lf 12080144436))) (node (node (node (lf 872488965) (lf 105565599039546) (lf 872488965) (lf 872488965)) (node (lf 1062952877763625100) (lf 1117019162968784998) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 139103053766813) (lf 8781587004781436207116) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513900345131196)) (node (node (lf 10182981059645553180690) (lf 8855193843688383250456) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 2023615) (lf 9298276029010826690656) (lf 2023615) (lf 2023615)) (node (lf 130307497681061) (lf 8781587017975575740452) (lf 130307497681061) (lf 130307497681061)) (lf 3547567)) (node (node (lf 88521223397517) (lf 8486258964412544385052) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575611) (lf 16577200160) (lf 12953575611) (lf 12953575611)) (lf 140203907735727) (lf 3260747)) (node (node (lf 125905692565667) (lf 9297996775047603634216) (lf 125905692565667) (lf 125905692565667)) (node (lf 184725470322766) (lf 87970057289736) (lf 184725470322766) (lf 184725470322766)) (lf 8389566517) (lf 92369177608216))) (node (node (node (lf 10134560903) (lf 117661971955796) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446953) (lf 8855401024664405458996) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839118367) (lf 120956614574106) (lf 5839118367) (lf 5839118367)) (lf 70927023841401)) (node (node (lf 204809) (lf 8264952076524132401176) (lf 204809) (lf 204809)) (node (lf 12416524441) (lf 1112485874110955528) (lf 12416524441) (lf 12416524441)) (node (lf 8121016361) (lf 120958896275516) (lf 8121016361) (lf 8121016361)) (lf 3277077)) (node (node (lf 2214846491) (lf 9297969746852769595420) (lf 2214846491) (lf 2214846491)) (node (lf 96718788228421268288176160) (lf 846775148047990832) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 70926084202577) (lf 3342685)) (node (node (lf 11745435815) (lf 8855446054063609479208) (lf 11745435815) (lf 11745435815)) (node (lf 761941) (lf 8781442887394336833544) (lf 761941) (lf 761941)) (lf 2023639) (lf 98966515908636))) (node (node (node (lf 756688309476966532) (lf 136354877866086) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1080961229026328744) (lf 9298276011418640646208) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6510321745) (lf 7674638256163890004000) (lf 6510321745) (lf 6510321745)) (lf 70926621089889)) (node (node (lf 102815008792731) (lf 1117002668952191000) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311931) (lf 806232303625043980) (lf 68723839311931) (lf 68723839311931)) (node (lf 68727060930661) (lf 8781641085360360095824) (lf 68727060930661) (lf 68727060930661)) (lf 3227941)) (node (node (lf 88521357631641) (lf 8855473069064303984668) (lf 88521357631641) (lf 88521357631641)) (node (lf 7121298999747529801888) (lf 16577822828) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 141303419363537) (lf 3342703)) (node (node (lf 92919941079177) (lf 837768498280611892) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510256153) (lf 8781713103371979554824) (lf 6510256153) (lf 6510256153)) (lf 17114816747) (lf 102265856147496)))) (node (node (node (node (lf 286739) (lf 15436447846) (lf 286739) (lf 286739)) (node (lf 130304007577765) (lf 1117009267364134996) (lf 130304007577765) (lf 130304007577765)) (node (lf 68725987057693) (lf 96766418878476) (lf 68725987057693) (lf 68725987057693)) (lf 139105067180253)) (node (node (lf 1425566) (lf 9371648634557661675544) (lf 1425566) (lf 1425566)) (node (lf 516153) (lf 9298185950421209350228) (lf 516153) (lf 516153)) (node (lf 15504023779) (lf 7674638258362913259556) (lf 15504023779) (lf 15504023779)) (lf 141303956250817)) (node (node (lf 51129237069837) (lf 8855473066865280729112) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971885) (lf 806241100657721370) (lf 139100905971885) (lf 139100905971885)) (lf 1135039063399366828) (lf 3391803)) (node (node (lf 15235080355) (lf 1080958479844114472) (lf 15235080355) (lf 15235080355)) (node (lf 745539) (lf 76974940848136) (lf 745539) (lf 745539)) (lf 2023651) (lf 131952938975299))) (node (node (node (lf 2483134469) (lf 138550948364346) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 1144050656337707128) (lf 7449485359) (lf 7449485359)) (node (lf 139103053717661) (lf 87971265249306) (lf 139103053717661) (lf 139103053717661)) (lf 9445872510601273245884)) (node (node (lf 10268893331) (lf 954857689203769368) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361316282518) (lf 9150621013826612281444) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15906676901) (lf 103365904662576) (lf 15906676901) (lf 15906676901)) (lf 3260681)) (node (node (lf 121506572230797) (lf 837764099160358940) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 1112510064977739808) (lf 12819325103) (lf 12819325103)) (lf 1080995317913796782) (lf 3211601)) (node (node (lf 125905692598437) (lf 1026930677478359080) (lf 125905692598437) (lf 125905692598437)) (node (lf 132506252353737) (lf 9445453616455050592264) (lf 132506252353737) (lf 132506252353737)) (lf 16712114357) (lf 102264782405656))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (node (lf 97318524526761) (lf 9372026952319524274228) (lf 97318524526761) (lf 97318524526761)) (node (lf 12913288357932333383710) (lf 8117504225823265783834) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 70927023808625)) (node (node (lf 828750302635278472) (lf 9297969744653746339864) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 9127780360) (lf 1531963) (lf 1531963)) (node (lf 8121098281) (lf 8781641074365243818044) (lf 8121098281) (lf 8121098281)) (lf 3195163)) (node (node (lf 10805829783) (lf 8855301932278463594524) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744817) (lf 936847140595564592) (lf 141300197744817) (lf 141300197744817)) (lf 7584194641) (lf 3318163)) (node (node (lf 15503581351) (lf 8486529186987256873000) (lf 15503581351) (lf 15503581351)) (node (lf 1761367) (lf 114358336749576) (lf 1761367) (lf 1761367)) (lf 140754200477940) (lf 117658213859356))) (node (node (node (lf 900812294652502150) (lf 138555109113976) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 434227) (lf 1117010368754810966) (lf 434227) (lf 434227)) (node (lf 53332555735073) (lf 103364830920736) (lf 53332555735073) (lf 53332555735073)) (lf 116061638510497148659695712)) (node (node (lf 120407194820755) (lf 8486457120597125791768) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723839311925) (lf 1112485874379390988) (lf 68723839311925) (lf 68723839311925)) (node (lf 1639378441399517284) (lf 9445804936808404729936) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162411)) (node (node (lf 123705863954585) (lf 9372026939125384740892) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933327044768) (lf 16577839214) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 141303419347121) (lf 3449251)) (node (node (lf 101716168319113) (lf 1135006073687605300) (lf 101716168319113) (lf 101716168319113)) (node (lf 1549304248956256280) (lf 6493947545257412608012) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16846119099) (lf 117659019165736)))) (node (node (node (node (lf 1106053) (lf 17047060606) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 1144031964640034902) (lf 103915460010125) (lf 103915460010125)) (node (lf 12839492374438441861148) (lf 8117414146134136815628) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224719037)) (node (node (lf 10403111059) (lf 774711505085333528) (lf 10403111059) (lf 10403111059)) (node (lf 1515687) (lf 8855464093750886432854) (lf 1515687) (lf 1515687)) (node (lf 15504007331) (lf 103365099356196) (lf 15504007331) (lf 15504007331)) (lf 9482770506747171700928)) (node (node (lf 6241394717) (lf 9372026936926361485336) (lf 6241394717) (lf 6241394717)) (node (lf 9298023808194401697948) (lf 936847139119169562) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 69826438291503) (lf 3277117)) (node (node (lf 10773132748219717271556) (lf 8412499016312405999656) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1925339) (lf 5903651732698609958920) (lf 1925339) (lf 1925339)) (lf 2056403) (lf 138551887888451))) (node (node (node (lf 1122437) (lf 125357211287616) (lf 1122437) (lf 1122437)) (node (lf 16040468655) (lf 8486529190285791756334) (lf 16040468655) (lf 16040468655)) (node (lf 1135028616763703452) (lf 90170288537626) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304358985967)) (node (node (lf 10671546515) (lf 1080958478770372632) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 9298276037806919712880) (lf 4362543145) (lf 4362543145)) (node (lf 1108016365720846502) (lf 130853695766576) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3195149)) (node (node (lf 121508719763613) (lf 963864888726962204) (lf 121508719763613) (lf 121508719763613)) (node (lf 17114325167) (lf 806241101328810020) (lf 17114325167) (lf 17114325167)) (lf 1974385) (lf 3342673)) (node (node (lf 125906229502117) (lf 7896161319033439420456) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430150867) (lf 8117306057544056471560) (lf 14430150867) (lf 14430150867)) (lf 16443547861) (lf 117657945423896))) (node (node (node (lf 1188972292462395396) (lf 131956428636256) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 132503030849705) (lf 8855392024062220468288) (lf 132503030849705) (lf 132503030849705)) (node (lf 8657838173) (lf 9445723842328297963546) (lf 8657838173) (lf 8657838173)) (lf 70927023743041)) (node (node (lf 828750302635278472) (lf 8855274908481676066840) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855787295844221082) (lf 1062947927477813256) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 909419) (lf 140751448047696) (lf 909419) (lf 909419)) (lf 3326235)) (node (node (lf 855771900802187414) (lf 1117002669220626460) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 141300197728441) (lf 12617932860) (lf 141300197728441) (lf 141300197728441)) (lf 62129722499121) (lf 3260781)) (node (node (lf 2751782921) (lf 8855473075661373751336) (lf 2751782921) (lf 2751782921)) (node (lf 16510541974) (lf 140746616209416) (lf 16510541974) (lf 16510541974)) (lf 140754200477880) (lf 95668115193886))) (node (node (node (lf 17985282052) (lf 774704908015468568) (lf 17985282052) (lf 17985282052)) (node (lf 1466531) (lf 1080989268317175908) (lf 1466531) (lf 1466531)) (node (lf 8657838113) (lf 129753110380576) (lf 8657838113) (lf 8657838113)) (lf 141304359002353)) (node (node (lf 981886983952629915) (lf 8265105198911463276568) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115557187741) (lf 12013633548) (lf 106115557187741) (lf 106115557187741)) (lf 132507057873069) (lf 3309867)) (node (node (lf 123708011454621) (lf 963864888861179934) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369674953) (lf 1112510068198965328) (lf 15369674953) (lf 15369674953)) (lf 1153054011731837104) (lf 3416479)) (node (node (lf 792726454291169416) (lf 1135009372222488634) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8255152219) (lf 8117261023746805940236) (lf 8255152219) (lf 8255152219)) (lf 70926889492541) (lf 131952670539816)))) (node (node (node (node (lf 1335431) (lf 125356405981236) (lf 1335431) (lf 1335431)) (node (lf 846773498580074636) (lf 1144037462198173792) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 139103322218715) (lf 130851279847436) (lf 139103322218715) (lf 139103322218715)) (lf 139104664527069)) (node (node (lf 5704687641) (lf 7895963151853741735960) (lf 5704687641) (lf 5704687641)) (node (lf 1466535) (lf 9298185957018279116896) (lf 1466535) (lf 1466535)) (node (lf 7315693667) (lf 130852890460196) (lf 7315693667) (lf 7315693667)) (lf 3227907)) (node (node (lf 4093878285) (lf 774711505353768988) (lf 4093878285) (lf 4093878285)) (node (lf 4362592315) (lf 1112485875721568288) (lf 4362592315) (lf 4362592315)) (lf 140203907735787) (lf 3408193)) (node (node (lf 95119098552483) (lf 7084360464600666636328) (lf 95119098552483) (lf 95119098552483)) (node (lf 909391) (lf 8117261021547782684680) (lf 909391) (lf 909391)) (lf 1728691) (lf 1144050653250650179))) (node (node (node (lf 1105927) (lf 139650862661696) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 9297996781644673400884) (lf 1450033) (lf 1450033)) (node (lf 6510272543) (lf 8117360110635189665818) (lf 6510272543) (lf 6510272543)) (lf 1153061709118619838)) (node (node (lf 14429642887) (lf 6862972505321892069400) (lf 14429642887) (lf 14429642887)) (node (lf 16711622837) (lf 1112466082901360648) (lf 16711622837) (lf 16711622837)) (node (lf 8121016421) (lf 8707854091473201627184) (lf 8121016421) (lf 8121016421)) (lf 3326221)) (node (node (lf 990895282853224602) (lf 7084333436405832597532) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 70922862567473) (lf 936847139790258212) (lf 70922862567473) (lf 70922862567473)) (lf 62129856946225) (lf 3195229)) (node (node (lf 8412490009117514285188) (lf 8265105207707556298792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430134419) (lf 96766150443016) (lf 14430134419) (lf 14430134419)) (lf 1040503) (lf 136349643374616))) (node (node (node (lf 110512261111943) (lf 131956697071716) (lf 110512261111943) (lf 110512261111943)) (node (lf 132504104607917) (lf 9371954901322555981888) (lf 132504104607917) (lf 132504104607917)) (node (lf 794657) (lf 90170691190816) (lf 794657) (lf 794657)) (lf 70926889590849)) (node (node (lf 10404368998033204142098) (lf 9371810764144247308312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 1153019920025387016) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040943843) (lf 130857722298476) (lf 16040943843) (lf 16040943843)) (lf 3277089)) (node (node (lf 10625756950164884652056) (lf 8855446047466539712540) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115288670369) (lf 16577593424) (lf 106115288670369) (lf 106115288670369)) (lf 70926083956785) (lf 3211631)) (node (node (lf 2751766537) (lf 9372026945722454507560) (lf 2751766537) (lf 2751766537)) (node (lf 8120967255) (lf 9445669789237164769288) (lf 8120967255) (lf 8120967255)) (lf 17114833147) (lf 139648580960286))) (node (node (node (lf 10470137988) (lf 7822122132363240767512) (lf 10470137988) (lf 10470137988)) (node (lf 93091568025198314593337380) (lf 1117024662405972080) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 141302345474209) (lf 8707800039481580060704) (lf 141302345474209) (lf 141302345474209)) (lf 141304358904001)) (node (node (lf 2214830107) (lf 9371909843336049639448) (lf 2214830107) (lf 2214830107)) (node (lf 139100906021021) (lf 1112503466565697548) (lf 139100906021021) (lf 139100906021021)) (lf 139104396091621) (lf 3211569)) (node (node (lf 8265006124671624773784) (lf 9150666011339979096094) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14228717700) (lf 1112519963803762768) (lf 14228717700) (lf 14228717700)) (lf 1007733) (lf 3211649)) (node (node (lf 7181131823) (lf 1135012670757371968) (lf 7181131823) (lf 7181131823)) (node (lf 16846135515) (lf 6936696424625011425292) (lf 16846135515) (lf 16846135515)) (lf 114852675792889672658419804) (lf 11678351406))))))
set_option maxRecDepth 524288 in
private def p27572 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc12586ff0ee61d4c378873f09da37ac624812f19b2116420b4dbd871a37a46694db187361c6411f8c731bba1d443a98757073e1dc43b9876318f21b3437786ff0e8636c40a28dbd185e38641b68c7b067e1f2c41e812f0c5538661c58567076a114423d841718e936c61c5808b011e005c1158deb00fe092c617812f067e31d463d84170ace11441da4719871a1c646648c151bca37442768bc9000a1d440228771011a1bbc11582028e3338641cd838d1b620cf417a81450e2e1c64276839f183a337c03c86b70ee61b6c0b08db388a211946c88ce08e330cf43a987730db61bfc0ae824b0456383c3ac874f0d7a01e40618b8e8e2f0e346698db318310bd61c68ddb0ee61bfc125824d0456024400b801f008a1c640ea823f0eae1d643b1874f0e2e1af403c8b8f03b20bd4605471989da1c6270ecc730206311270dc00f1a2935fe1c58d7f0ea137a62768de90ea5386608f8115180136c66ee8db11801385e38d86be9b7b0e2c6de4e1581820152709c10d00f138461c58d7c9c1f011404646df8ec61b7a6dfcdbf09d9380e0b08e030db5383637f824a9c171bbc704c7710df9381e1c58dbf9b7e1d42702c7730e7d380e3b986cf1af938060ea80669bff12741c24dfd822e105a1eac5c707a937ee168882e9bf3078402b4df799c237946104df599be379460f4df39bbe005c0454df188ea0eb26f7c7571a46105a6f6c451075937ae1c6822b05a208126f4c7730dfe092c6f3c22b011d37960138dd08e33332411f8c1d1bb61dcc37f824b049a08ac0ea8091003a005c00f804517a6009c0ec8077193a1af43a7871905ea03f4092810d19b218bc62442f585ea09ec11281ba9bb7376c6f1c0450115378608c80789bbf04d403f4ddd871a13b463b4ddb8d6e1d4c1c684ed17a630746ecc02700ed375e1d68dd5849a374e6d287349ba30e346db4dcf853e167425b4dcd80ea1ad435b87710ee61b3435580df0012015a6e5c1370309372611b808c9b8f009c02b4dc588ea31d26c0c1011b02367a369c7630da5370e0868dc180f21ad46dfc7710d9a36f616880e09b77183430b85a09b73076c6974db79b5201da6dac20b04c536ce2768db199f601e26d7c4ed1b5b1aa43a2435186a20d8c1574dab84f209dc0114da999f613b2696c02703c234b26d3c69d0a4e1a626d2c74f0e09368e39b8747074a0e2c20a4da188b611742298ce8810b00640424d9f805a044c03a4d9d80d601a416380d29b37053c0a882ae9b3300dc1c04d9788de0eb26cac02d00f633ec27546a98e9e1d6231fc2c701ad147e28f839887a702e41e946358b860ccc35445bf8b8618fa28ac5d90b7e192428a86349b2709cc15e828885af09d416b4d918ace0ed267cc18919f11cae39583949b1f01dc6c6c3a51b171afc38d873685af0cc416b4d898d72015c6c3c76d0d591c362e0870c8baf17042eb4d858582019a3bec7730ea50b4e05880d284e309c4169477b8efa1dea6c1c17706d9360635a8d7f8ee21b346bec09501bd35ee06f8cfd0d6935e61db83d4972f043c5cb4d77839212e22e8c5c10ba135d62af85550a9233aa2e9c5c10ba535ce19b852e8e13048c5fb46a78d4e1c222efc5c30bbe18ea385c5c50e1535c6281862a9adf16c4314428d84e60a326b6c27305720a226b5c50103812fb60858bec9ad3057c6b3c6b71acb1dcc36d47218d4e1c826b1c5c10b5e0afc2e8470b891e12e2354c5eb0c7d0a46354870b052114960e78525097535862cc82ae836709d40d9428784e60a1a145c273051506ce2f581b29abf13542764d5d815e03526adc8b907ca22ba0e9c18b03a51b1e3b186c68c5f100407a428584e60a12315c62f0b0a18aa6acc2750bca0b726abc8db119a0bb44444d558b8216ac4784d538b6218b46a8c5950965353e13a82d69a8f17046a34d4d8b6618b247fc5c111fd352e2e281cd092e12da6a4c58506e3165c1e640d981b20a64068436d86e20a541b64d47859216b42ea4d4594be2a943348aa89a870a5415181f89a83298455b864d157134fe09a8d3d807601fa1b0c2c703f505b6161816d01ad0d3e1b0834f055d34ee10d8d398072020269bc2a306d11c3616285d68df700ec1c0423184620a4437d876f0e1934d62e089c29a6700ec04049c38592175a481c2c1058e060a47dc20d010107f60e484ba83ef07dc14b81fc91e30b242ea48ed91da23c447d83d9120526f616585d691ff0b2c2ea48f791ee270c4e483d9137923de47b89bf07b626e247bc3df07ca26da476c8eb11ee0f6c47648eb87be0f9447548f5923623fc1ed88f49a6316ac2e74d2f805e34b603b8d2b849234a635b87730dfd349e3b886ee86d70ae41b54d258d76348e3b187429a4316c42d04d1f8056077c02b46a58d4a1bda68ec4d90731346e2b883b48dd71d3c3754d198ac613642844d178ee61bc267cc02f19f201da68ac4d7045e080a2e9c5a90ba5344e16381f49a231b94687c7730d55343629f84ea9a171354275470785221c1c3be870a9a1307b40354d078186057a682c6ef0ee21ad2681c5630765340619c8cf78bbe33da67fc0cb055d33f63b886cc99f71d643a786bc99f3066435c86e78eda1b9a67bc5c30cf218fa0d9c33305bd068e0d181b300452ad6161817301a5276667b8ab50996276267bc4bd0982277267ac4bd14fd06b60cf81ad0045) (q (ReplayFast.packedGroup 6 0x3f4097839f1bd2256c2b38c7b0e022f5a4adc39f18f22f54380c33d028e3842223c33d018e078402dc02900b60934356876d0e0105860688161183a111c228847d18ee0cf408c80790d6e1dcc36d87051bb605146f18bd2888f05841cf8cdf183a2d945b380d105e617c41c58e2d08020ff4624810d12b631dc6fa83b5070e159c1e88bd319c2117401381e1109a111c6e6495b871634b221dc3cb079238220b0c0d105e617dc21d845108fa11ec63d8c21067a046403c86b70ee61b6c0b08ddb028a378c5eb443b85e617c406885f70876256c11f833d12be08941da856706da117c4fc495f8be217dc21d895b067a257c200839f0716307c6258d2d828e36024afc43501fa0e7c60f807908be031435d86df02c910ee2fb838b1bea0ed44af8401087614442b38de9184204341c38bd7004e38c4696443b87fa10046bf8de1073e2dbc1e887d108761f3a6f0c425073e0e3460f8d950946127464f8d85807a0e126bfc39f1afd257e2fb85f10862257c6c28b7116e638aa4afc3b51bea17dc2b383870be210d46f0812b01fa0ed41c5839f183e37a45ea895f1c6307841158dcd1c5f0514047495f983e34b45ea495b980231ec593839f18f2159c717840107fa30bc0868e31084a257c21d83d112b538c609d84389c5f2c9c5928e2d886238ae1e58e298792385270ec0c5014937860168029171d1b163b686c49ba302540714dbd838e08f23e9c0c70def00a402d42d984ea0b62068c2f3047e1bdc1cd8cd31bc217dc66b86f10be231cc19e80d11b7a04bc20087d3086905b6444816d129d1f4e6e887d30d261f2a6dec14518e60cf470e8c451b7a383c5e78e11818638440aec15d1c4f1b343b886d89b7b05146de40d198e6381c6f18bcf01a231cc19e8e1d188a051c0478dbd1889389663b85fd18e91bc609a86f11bbd0346097840101ea007404b809107320344290811501862222711c3ad02ca388639b86e18e361b8270ace09073135e62e38d789c13138426f85a09b7b08ac1258e091b791bde17986f707363782709c5f70bf233626f0ccd30bfa3342382c33d02c11bde1798de10736334c60c85f719ae11fc1c68e23080231140868e130d7a1ad435b874f0ee21dcc3ac87050dee1b3435584eb1c42127470a81451c21385623f8b5d16be378c0488bcf002e00fc026804b004e0e141a884251c2a05fa711c5f1071610d421880fd02560f146228079005a025435a86b90ee21db436686c501c60bac0554e21871a08ac12582e70409387e00b801f044a06fa70cc22b040937861cd8c1918e6378408c833d0d7a1adc3a787730e0a1b6c125822b011a01146ed8bce9c0f0e6c1cf8cd49c0708bc1254df7812a028a6fac47d076137ce02b8d0f0ea537ae29083988bcb179416c4ddd806601fa6edc45f019205926e8c11518e536fe093807e9b7b1b347084d85873e338a3a1c9a705c6268a38bc2c306cd1c5622b8416889736140c242f59a4e1d42179c23f05ea1c5422582f305ea33241c68717028a052c6208e110dae13b438d875a8e2f0e341c58df3198e13b4377c7570ec61d0c38b444b85ea08fc38a839b05ea0bcc1c6844b028a052c3778dbd09da0e7c6248cdf1c221b343b886fd1b7e33846e0c4811b2136f617982f50736112c0a2814b0dde1d4c3b986ff1b7a36fe322833f049608ac04680171bbe01fc3158169107936f63a887710d9a0e7c7088de9189a1c6624083b48ddf0e341c58cd31b7e3112225c39b05ea0bcc1c6838b1bc637cc045808f002e00fc115844b00fe049c37784ed189202546f586f705a21d3c36a80e28ddf0e2c3a987570ee61d8c37f874304960cfc37784510902105c66e46ef8ea61dcc37f824b0676060c060838b0ea61d5c3b987630d561d0c3778bd10e2f0f1c20c46ef80520152225cdf31bc60e341c58cd31b7a2f3c66884ed06761d443aa87570ee21db43b186cd0d8a1d0c20b84510302060c09380c1188a025401480e305c6028a17ac2f5199230540168dd085eb0bcc1cd82f508961c5c0a5839f1afe1bbc08f8bf28ddf0e34088810d183a306c276847d0ea21d4c1da87710ee6159c37786ff184237ac19f808d049a011438c4d7f983e0434625471785e60e6c17a844b01fa08fc6ed8d7f011e1dcc23e822b0dfe1c5c0c0444b9832112c0868de30296311238bc33b0495112e6698c191bca2f3a17ac2f3071a0e2c17a81450296112c2768c1d1b823122225c7591c0e1d3c5f986bd00f10bd6179839b0e2e08fc17a8de31afe0cfc23e839f076a112c2b38df717ad36c611288109aff378c1cf844b044a204440a85670c551c660f08b8e889737d45ea42f3873608fc1c6871905e633246378cc509da1d4c3ab87730ec61b6c3bf87430e2a0e7c6658d7f199a0d0c2328671089605826bfc38b0ace0ed4228847b082e331a179c719047e0bcc38ac0fd00fe1bc6041803904410bce1cd8719071a0e2c6d8833d0de205146ee8d7f1c061dcc3a987150e7e13b4179839f18920b3c66f8db3082e3364097840100fe006407c4e038db61bfc0b0824b08a208ac1da808d002e01fc1cf846508b237a40978cdd0ace336a6f4cc4b0ace31326bfc39b1b621bc40a28ddd067a0e341c58d7f09da0e7c66f8db31c05377619e838d19a613b43a987730db6117c0b046f19b620cf438c838d0716022c04780170456) (ReplayFast.packedGroup 6 0x1b1c35d4ee58d8a1b42771ce531b36378a770c4dd1dbf136c2d04e778b9639da76ec5b905193b6e01b84af041e07b41c281bd037e16ec00f8067019a0a2276cc40107313b5e72585a11dab13741cc4ed38e1614ba768c5410b9619ba767c021037d3b362578e3a9d970afc1444ec983b2371e6ec8e411b8d3b1e0f08ea51bb13b160f085451d8913e627c83989d8b031c37b86b11b4a08bc1244ec388061682760c32f0bc935f60838d7c9d7f390403a4ea389b2083c7514ebd9c82376274ec03d1d393aee15181f49d731dbc0334eb78c26168275ac6190a0d3ace017818900f6341468a4eb183b2031c02c4eaf8b760a22756c2151a6517ae01e84af07090cce19985eb0c853aae11582489d5307dc3f04ea78116012c1574ea58d72361c3e94ea38aca1422750c03301013a7e2dd8d929d3b12bc7364e9b87f2038a74cc3f3082933fe0668cfe9d130fcc7444e979c2e01d274ac4ab0a1a16cc1c24e938b6618a2748c3bb01393a3e04a810b01bd02ee05b80bb00453a3609a80829d1706241014e8988a61052743c37f1d0b16dc2594e83813a008a4adc33b12b53a0639e84149cc7398c033471f8c861a5a387c70f0e3d39fe1b2856904d539f62768dcf8726105a6bdc4a909621682390c7210b0135de09080789a6300d40f6806699eb009c03a48eb846e023a3c0c6b70eef00b403b47738bd60ccc16c4771844a1f123b7c1e903e20aba3b6c03d037d1dae0a2876987f61d8e0168d7a8ebb0fac4754727897e33d213fc26f04fd179613a85e48e371dbc39346f98e361be2376c71b0dd91b5e38d86d68d971c6c36547258ee61c92372c7730dc91c3e3bb870e8e9f1d3c3c0473b8ec61cea34fc76d0d3d1ce63b687388d431dc435047498ee21d72394c7710e9116063b585808e4f1da42c043958e4e0e52392c72507291c8e39483948d431c8c1ca40158d420052351c6a300291a7e34f80148d1f1a3c3864515864a14521e9c5c51aed0efe1df83d28a4b171429249bd8b8226f2478c5c11a611d862e088f083fb17140fe463b8b8618ea16fc27505bd0b7613a82dc8c87170c321463d8b8618f22eac5c10ba9173e2e085ce8c83170c320409d84f20272144c273051112e62e284b8896b171425a44b78b8a12da25dc5c50975064613b819087a3171c1e843d78b8e0f5a2c9c5931b9d1d3628e844f0ec21d8c3a64d7b820e02546bd807a9cf700f41e58e7989620e1273bc6331571392e1ff8e4a9ceb172c4344e738296378a738c23303a539be11982ae8ecb1d3c3b24e6d87120e02735c49d1b2b13546ca4e69829638e671c862e9ccf18cc28e4e65846e14ba731c04700920aba730c6b500f501c601480709cbf04d46ee46b38e361aca35fc6bf0e361cdc1d34e5d885e38b272dc72f0d6e01d2038c0c700a901be037801700e116c62d886269cb311ec1da4e578bfa105a0e2c0c908d605920dec1c5003606f272ac0d1073615446694e53809a08e40464e518b6218b2727c3b9080d39360a982ae9c970ff42d04e49801e038a723c2051acb1a9436a46cf8ee61b3a39fcd650e7d391636d81649c8708940e24e418d561ade3b986b69c7f06bc0fb4e3d805238c271dc03d070138e600e808a9a5317a42df49e58bfa13b24f0c02703c201dc694824c939727844e5865113c938de1e380a49c6b12740e04e338c7208ec29846738b9619ca16dc27506620b6a6fcc0271bf201da718c0c900a937be1c6838b0bfa37ba712c83f106a194441d4deb9bd6023a366c6cd014a1dc43604df98d6e1dcc3558df89c23047c0918c229beb04fc03f4def9bde13b23acc75901c537a61688b9c9b6708ac1678091003a03ea687c01f037d270e06487b08eb3003c1034753845638ba295c52b073105862fb84ed0eb21d3c35e816085e7127427540d185e603446648db30ea6270c66385f5199a12046f449c38ea636cc0688d0f08fa37d46668b59070e2f240f0845d0b961fc44e188589a1f11f46f447539b66034466482f318de384466385f5199a389460a8cc71a1e11441cf8ccb0ace0ecc663803b070e01fc5e480fd03c203243a94d0f822e0ec401d838717920784064846b0ea71bdc68787529c570f1c20a4e25871a31bc08d80790d7a1d3c3ac84eb0d7e1c6c3a3849d0716128c64b803d070a0f1423584149c2706b40334d9d81623672708c0d11b6631bc11f8e1108f633341b68343106320e41d788309c2303446378db3047e37a4666836d0686119441a4de9873e36446654de181921bda6e6c45f1a0d36ce068839b198935fe20a895f9c0a1cba3a9c38d07161d4c39f84eb082a12741e28384888f1d4c3b9872e82c3047c03c40d185e6058470980d112be35fc67084811c4a0e7c66f856707660e1c2238bd29aff0344179816112be384c2fe8cdd0902389419e839f19b6159c1d98387047e2f4406487bd10720b0c1b382a501a9257e17981611c2603441da895f19c2159c1cf8cde9a5b1aac361c7730d85257e70985fd19ba159c1cf8cda8d5b1db435686f692b703040c14701870e3662378c2a506cd05860b080d105e608fc378847d08f60db44ad870118ed256e23d847d0bee31ec380c0c5067a00ec03f842b06fe0ebc1c380d911b51bc60b080d105e608fc1da8701073e337c378856718ee0db419e8db310691c061d883b50bee00ec69f838700fe))) (q (q (ReplayFast.packedGroup 6 0x172c42c504d8b5a23fa071c3f905a2038c6b28f96a0970c1c1b64671867e17e43385049823601e2823c1392075411623383a8a087062468a46218c421682148c0410521410647f8184a07700e481d503f88de0ea281ec039042e02023a9c3f905a2038c0078752838b0cf408e81c4a077085c03e5039822e341a7cbc4d71f2d40de01f8f16a06b361c3988df0a0673d841d65031857a0a12817cd871bc1408e23a9022a05b03140af502b846e383a814c0451bba059c044502787f2038a812c95f082d408e77783aca043005c03e4d0f802e343a80fc63315511d9e37c8766a03b123c25a501b9eb60e9a80cc0170101372e02281f103d2366c0444d2b9a5601e21c8c3591b950e3e1c780110722038c16890178daa40563528206a02704cc108807c81c70b4408880e28293025c0a480f4a0230aec142500f826601f23a6c08b011a0514115874ca01b3e8c6bb43ab88aa0eaa1c1c0370705402e2fe84d31b51402615e80d4a00f0e7429e83a8a00b15741d65003873a0e9a1cac4d505a20e5439186d30d4a038c0078fa0a00308740414fff867a09326cec0451b3a378a72bc11d08b20fcc72b4ffd823201ea3a9ccfd1a4e03843a982009ff7155c26a8ff98752111c2754ff781b223927fac3431fb93fce25284ab1c9610c27f8c0bd07a93fbe20b8e970e8d3fb604d83c29fd716cc1e64fe98c36143a7f3c35303d609b27f2c231040d3f8e2ac83ac9fc300ec1c2429180860a427efca1b07d2282a7eec47702c90e9639983a49b1b363403a48798abe0eb23eac27d10f11f3e1d28f610ded1f363ea87cd07b61f3a7edc0171df13f661ce854b074d3f5e01081c09fab118c1d24fd39df2019a7e8c03707093f3e35686b89f9b10a42d986249f970ce43204a83827201f24f8c065071127a61ea875c85db35ec6c242e585da0b9449682e312610b9617682e505d227a24d8ca83136a130c4d849e78736116c1d248e3812a00b447180e285db24bc4f382ed13e127de09b831893df3f2c4ff89ef05c627da7e5cfcb13e20bac4f44fcb85ce0bbc4f34fc9816602bc0114f8f826e187421c4a738da61cca0cec1db04fa0672537c5611f1d02e605c802294d707042c3828891c71b4c35d807a901716ec1454809901620241ef881291c3238453588e307be239a535c3e307c229ca470ca6b11c20fac53745818d4e16027e3c2930ba922d622d83ab87360eaa273c8bb116e139c45a4fc5872e2a362b08506950f1a9c3bc4967898e259a541c4cf098a29f2476c5c50b8614b23aec8ed0eba2a0c1f083dd15192a0e54383e715251d761f4875d07c62a0a4d7c9af1f8a29dc2668a7e9f8b132c2678a78935f26cc4da84c9135d3f0e1e38fbc9f83134c1ce86a09f7f155c1d44fbd82423eee6bb8d2508291c961f9839b0e493ee619a823c9f6f119c1d24fb580d201ac0e38d129f6700cc79d4fb182723ebe10880829f5b0b1c0fc4da99b5201ea7d5c12b0c5d3a3e1fc8e8e9f530f1c7444fa78296022a7d2c089046633fa7d1cd8b07513e8626a82069f3f190431d82950b0a17422f1c0231b56072c15745e18bc2178c1cc4f9d802e007c0e14f9b84763e660a8808e9f2f08bc1024f959aaa351c1c14f5d805e128c7ae4f9388fa0ed27c8cf91136a26c425f89ae9f233e4426684c714e93e4653e84c114f13e3e26c850a8e2b0fcc38a4f8d805e01da7c5c5650a5d3e261ce8543074d3d9e08d8e5b1ecd3e1e19c86429f0b0e5c2844f83825610042194f8180960d3a777ceef0e5d3de623a8f791c613dfe70b8da29efb009c7bdc11b00e93de67b083a49eef100407c4f759b0e01c27b9c3951a46104a76fc50f0a12178476f45e5852a17927b8c4311edf137426d8f6d87963dae1e485a09ed3031c0524f6788de0e927b2c54f1ec7135425184eb1ebe1bb6376875a9ec31acc39b4ebf804e3afa77ec4af1df93d7e0c481989da713642b282371ca63b4c2844f5d89d633ec03b4f5b9b1601da7acc3f90e493d5e47582371b360d7c0f582629eab0e9c3c0c7810e5d3d4e26c85308e570e2437d432389aa1cac36b86f91ea508c619182309ea73d1c06f4f5189aa1a827a7c4d50e493d366f183351c1d3d2e26a82029de303e477880f49e9300cc79e4f47801e080a7a2c2a904793c4e789862e9e833d040524f43886a10cc2d985e10b413d0600480549e7f02547834f3d825e01fa79dc21501013ce624c81909e6f35242714f35880a100c799c4a509561682798c1f70f4d36766ce80689e5f0e241bf4f2d825e34f247dc03b11f53cae2d584b29e5302f41eb4d0d89a63432740c3f91e0e116467e8e809e4f0fec792c39f0d4139be0458e6f01193c8e1e185a09e431b2c3a34f1f847208ec1574f1d808a34c278dc3dd02bd39be19a8e6e9a1300d40228d089e3305140454e9988b23a6278bc22b01193c560a2845f02bd3c4e0aa8f11873203e42f682d89e1f077c37b8f0d8d561adc67a4f0b8a7213aa0d4c1a9004536060a383fb1b013c2614a81569e0f051c782c3fb01bd3afe0898ebf1c613c0e26b82029e03012c02682ae9dff00f420284031af60e12726c1551c993bf610781bc9df7389c0af4ef9803e070270ec3c71c393bde06c87a29deb02540524ef3812603ea778c3310bc93a8e2578ea29ddf1adc6cf4eed843600e403e4eeb842a020a774c0751dcf) (ReplayFast.packedGroup 6 0x81a86ac47321a911a623490d49a6307b468781bd1a6209ec8cb41e583d6079415751c787f21062028c1970012014405151c5859e430a8e1c5f90e292a5622e863315293fa61098fe8a3830e5c21b51bf8e5e3f525d5c6230a192e5e5cb8baaa37b0b2c06951bb86b609b28dcc2ad0536034a8dbc27304ee06ea8dac1df1ebd46ce1a7826aa363082c0988ecf0c5d46be3428d62a35b3bbc84051ab8c623894329865910b142468488f5ea273160c2c685c3227146a6094817aa34f138c1cc51a5880e0e628d1c5f1062946862fb913aa1a7082c869519f8e6a42026dac3591b69467623083a2a33704dc18b5135a26a1af28cccd230831165e2cb8624a32f0304056519589a614ec274519388fa10d28c8c11f1989463e2e18532a31b0fcc209518b875e15d28c4c27304ea0c4a8c3c3930825461629d84d3230717dc6db513b8a7644ea8c0cdab19fd45fe269853d09d945f6269853d09d5402e092900aa2f70b440868e491cc145e614b80d4a2ef10040988434a2eb14f483f5173820e3c9c7304fcf83b23f3c7c64f1b87b23c6a771c04521b63b8a8b8c12b080243da8b7c12122db17d46d4516b828a052c3b48c44a2d30d0c0b25167831a008a8b2c281055d458e0e784baa2c3100407d515f85020b3228dc39d0a35456e09b8438a01f00e48074dbfa2b636fa8aec0c7021602927cbc2d11f2d146e269851a89e336b4278515b802e3e9a8acc4470745403e10b900ea2af394c7cd827305723a9a8aac5fd09e104462fe8111082d3eae0a58faaa1b700d406690daa2a70ca411e4df78206030c13e8df6a2a3134c83350e3867e320a39fc5fd0e7d1c1608190e31c4e1c120aec14702ba368a701cda51c05453e19e910f818a443a381c6df0e0545361968640a29708ac7a5475382221d4a8a4c399228f17b416e51458206438e16890e2a28704246e8514184fa065a89fc18d093544f60ea81c0a277134c2764e7d8bfa047473e51398c5a1a5a89bc30d03812a5e4858ab107c62a5a7a2c2a51e8944d635484f09c8f391c06e513384e609dc0e0513183560aec1868284a25f04e4110512d874e44ae6e98248a177157c85d512985520a5c069512783de079c1575125893a342a076c0b701d91c160a38704a247135474551218e5e1df4685439587f204441ca511f865e08f2884c4d722111c160818704a23b0cdc1948698a2370efc011441587f2105288cc4d51ebe445e37684ee8e7f059439f841aa22b08bc28e4415820a105204bc0b1012e18ba889c12f080210da888c12d0441443e08a8164a21b0bd474546cd8186368c07f80950d9936be72b85fd1b5d442e3198a649e873d0c1cc5109845e146a076c33101da055a883c3430499441602280351b5530c611a808f065609a20dcc1070226048461841a9837206a2767c0191d9d440e13982770385440687080f901363b8287fc4c310c143f61ac831ca1f70e5c28550f9809a39ba87bc14b01ed31c6090811f18e143d611a8151011143ce1ce8bd4a1e3084c311850ea1df0e7463c50ed8426414a781c1891e053a6608d8e98a1d7141c1cb8430a1d30e742a183a2a1cf06f47ce825701193c961f984d71e49434e0f590d2a1cb0e7466d50e387f6051c07050e184f209d407c50df8116054c73750dd9dd202aa734c12b1cd1436e0f780669d87101476150d9872e143286bc72f075543562e583ee851316d414450d3850206f2868ceef1f113a9e6cd8ea6a19f171c05e82aea19b0c54073831c84cf099c13482c103f1399e1cf8e66a1970d4c136419d8062067231ac5df0c69238e08388e29d030414740438f80260e3a7fec0271ff943262b98e588b4b126485b42b5856a16927c7c5ad0ba935b623f8f8e86070c0c6b650c780760dfa405c2bd1015431605a8d78877f171c1df50c389ae081a439c871107e197c43950c186b209b285fc289037942f6200812b086942ee1a1824aa173188c85650b78bda138a6b9cd730a5942d62a783a6a167030c05150b18d7a1dda857c3ff1e6542b62008131086d42ae09482d5029a03ca854c21d0101429e1f98fbca14b1d1c70b8d769b3b0e1c01b8d9c9f73378c7dc8e0ea14740fc6c5cd8b2091428639789e6a13f11d47779004a13b11d4816509b88ea401284cd08b212f29cc6d15095827e34f2849c2211a65424637386f2a11f107c1cc508d87363eda845c39b1fa940be81786b89e7f3d140ab4f13825e100403f80191e25368e07f8f3e8d97086c28646b39b461acc3658f409deb03fc77a5079805641e2844c04f0711421e3dc83e3109942162d685cea1070f2420e8e14a1030e7429e83a6a0ff0e7480d507d802e023283dc6af00b114be2978533067213842df507983be3d921d2c4150736348c1d25077a00a41d67b087d2a0e700a40638f409eff119c6bb8121078e3dfa838c571076541be2528ed6a0db34440cb506b9a923a4a1dbc3b707a141a60228de3006e0e1c1d8816f00d1419e1f98f249e17134c78546358c8218d419683188b4b169413f46878d0e0b142e950658b52173a831c5db04e1418619b8640a0bf0cbc16f4e499a4e33f410282010726392282ec61d086906c615d85b903620a2a82dc30d044941662d782bf0ba90a1e15f85af050d415e2b58f929adb16ec6b650558ade186c2854d4f865e353a829c6230a1541462a583aca09f)) (q (ReplayFast.packedGroup 6 0x1cf420d4e19859e349c70c4e35869e09b26dac3891c7536ce0318e9c9b5f0ff48574d3180e23d84840474b828e368c1fd874a9a1317c48564b6f859207e2535c2cf028a3bca523c189224636cc7d049f7900240c43d449c585a2477a4bece970eb51c462fa919484c7084409680828467048c0f6c5fd0835037e24884e2812f16d41464063a056025c5b7809701be40ac03181ed11f631e43b78c1e8413153c81141ed92fa025e06f8d0903da025c10488fb0466098c57d8b670a8600b445a875f0e5e2d8c35b877d00f645f4083811f093a2c545ac814b2361098e06f81ed0412025c2c8858d0b060a9c2f5820f095e3b6c1e68ecf06b2188c7d582df13ed08ce1c38b5e8413025c14d82ad01be034c78e4097812e018e06f8f1d008a436c87a81ed006a342481580631ce208cc0c5901d096a36d45354097812e037c47d8c0101be23ec0228a470742025c0f680351e3a40ac1048c1d08ea17ac77e8e9f057a034c15291ea8413037c47d8097008a291c0f680351e3a40ac3888263045640ac06f8f1d012e291c02288fb05a61c4423a90e90e6a1d943978d170d9e1df429e84d303da00d46d18e6717e630844e2835b04120af486f4209837606f40c3849d041213a416791a2938b14f42698c151b5e38d460d8e7b1b251c4623a90e90e621ce4397877d018207b401a820b22fe45f460a85fd093a045460d8fd1078a3a7c1f781c1097e13346a589c50856249a138c71104e1291e04b80df101e23ec60c409781be07b478e902b148e0e8475c809718ee17ac77e90591d3e0af48ea80d318f6122c152846123d1025e06f8eb9148e150c78e802d116a1d7c3978c750d6e1df403d917d01fa473c08f849d012e34c46374e358efa345c8be8e351e952eae7708baa9d7343445234d31a1a6034a523c0df03da3c74815880f18e6291c66985eb041e12bc0de90591d3e0af48ea80d319ae122c152863308ca172c3208aa8948f037c407853918e63c7406084d7005a044c6ca8d9f1b52127435e86b91fa21a9436283c51a620294056820b001e331417590c284c7098c04440dfa056037c5b780df008a291c75c8b5f0a8622d43978d17167a00dc2c8858f05560ab40c880231e0608ac044814b01393ae68e88037008a037c2c8858f0b060aac1568fb3096606447f08023079a3d2404e4e5b805e3d6c6f84a4781be163c2c183870e0241c425940df81be01148158a4712fa327c60f8fb319be13542a784a309d61d446938f172245291e52380df2056327c6e5c02f1b3b3d6c4f34a4781be25f68158cd5101f41a46ce478b89aa128c2a78ff88edf367c35b872f21151d7e0908d7723521aea06fc04501be0b4e01b8daa83e304340cdc02f00f5037e022819b21ea037c01981f12052019a0f8c04521ea372c3b740df833641a406f41e99aca374206fc19b03d232642a18c0b1932011401b8e73186e22d404a810707f61cbc36780df028a022402290f5046633fc16941e9833607a42a1804521ea07c43af8089029e052c01b84d7116a116c5f98eb90e5a05bc3c58f268ebf011487a823319fe00dc169ceb905323a9a0f8c045011a00c4022819b21ea08cc67f80371d72019c0a7825502f6060c07e84511cb643a20f4c031008a306426b818903d201ec35e86a5040608ac8b5808883d3047c0838cc51f4a31120cdcd9d033647447d98c9d0a72134c0cd91d10066326462f839d08ea03141d1872f0e621df439c84eb093a0e141e283ef097e203a0cdcd9d23a23ecc8868d330422332413e803109ae334c63b84750a860e740198045101e1d7c044814505a6066c03383fb03e207a47268c488ebf135c6998211006608ac12782531e06019c68b82d3206202d43af897d148e112428e51e58922138c2c284b2901f34cc01980452056203c04491e505a6019c12e8864901f40ac11984bb101d47c604a91e085a734f401982d301620a5c14a81571e92039401181910b36161c24983cd070947466ce91d0a3df2aa44de8906a3db172c55051eba3aa019c610848b137a47a6320901f8b96407a8f3c3e30f7547468f38c0b23ce4744022808d0456300426b8e8b08ea1a9439a90e8a3cf47441ce85431ea9432e8658076a3a330648e88c98833706248f386e3032e13040cd51e79a4e1ca41018517089d47468e88e0ea3cb07f425d8067052e0b4a8e8cc7304564742407c86504a6203a8e4c4cb032d098e03391c904c54436022808d0456128c29c84d3221a13aa8f1c4a3131940a667f823320514786018811523c1425e84b88b4a3c309f405140b5816a0f5a7d2c359008a43d40a58fa52301477e0c490c2a3bb0fec08491db85a2405e0c484d7202e37428dfc27d0335432e35b91be9fab084c86546db8dca1b6a777ceef1fa9111e223917c9b9700cc15082ad1b96093c04051d99aca03728d4cd231f511d2e367874b089d288636386e8836306c418a498d944226342638a229887041c621519d8ab246728c0c14b2351018e03191809c6b061c71a51d5842647528ebc0fb01ea04a416c51d58ade46ea8e9c62322ed47466cf8d051e05188630e91768c23184431042f781f603d417b82fd04d9473e0898107185d35862c68d60a39b189c8e5c58709c5472605882c301a52e5e5cb811b02022e7a8cbcb1b02362d024d8c9b114fe29ec26389b281c30374070800f0726) (ReplayFast.packedGroup 6 0x260a371c03b09b2157401e8aeb03b2062401286e31a4e080c1c6912c8dc71bf437182491ebe14dc2af849d20522c2220bc0150fae105a402cd15045e200670582488faf144414e8293053e2bac7d38ae30e662bc410981f3047a2bb40ec822f0fc51cce13a82730e65105e57585990a220a74321827504e6105c400881715da09f43198af116120d6478747cb88aa429a367c0251b39146e35b90a082b7031c7e7401582b62d9400a87810d9e155c45a447984461f8220bc23f053e0a4c0c981d903e61f8200ac01515ed056e5998417100a146c23c87cb02b61adc3978df088f30a741508157011d113e321869480c3018402e802282b7113c402815b0d9d113e367855d0d9e0054227851b16120d0c23c8b2d018a388a227c4170fae206400a8805089e1f2c57187d7082e146c367822f160e136429886310736118c3a5444f8fae005420b851b0d9e2c042378819045e2c1c26c85310c620e6c1f983ab0e5a1ca4717844e8faf201400a851b0d9e1584583839d045e1f5c580903f0e5e345c7818ae68faf201400a86cf0ac22c1c11784170a361f2c571829d0542055c0a387d6965b005428d80fd165a1c9407f8ae2965b005428d81171601105e402851b002a1b3c1158b33165a17c4311841708f242ec37f8da51c0a1cd45c18b01207e0e2c6fe4b838d9e146c115841721761bfc35b8805165a188c0adc23f00f23e3407e91970432056a20bc805165a188c30d85f11666146c00a8b09170611bc08d90490d761adc691872f082e0e2c81f4b2d853e2014367823f053a08f41158015052609d41398b2d0ac20dbc18a82191b722d0c6988b089b731b3c599822b1b72146a596cdd316661b3c4028015165a08fc14f829303ea2bac0ed87f69ba7201428d827504e6374c03c8f8d01fa040418d8219232e1c945864dd396662014367822b04ea09cc35e8da50496092419d83150432076c59d4db988f242ec6e983ac9a6315746dc48058d9e146c5ab833d047e201414e829306ce26ac281883916671574367480596ae1b3c28d823f053a0a4c1b3833d10092b9e5968aea8a371b3c00a8ae70a362ccc2ae8d30a053186c2834d31802a2b9c59ac0770d6e1cbc45a4b2d807a2cb2599c025005e2c6c596c2191e0d261604f86f68f8f12bc10f451b96421b3c28d833f166a00545738b0b00f21adc3978fd91666158426c86bd0dd63dfc59686190a0e1274257819d1635146e00a8ae716422c2c367823f053a0a4c1b389ab100a1f1c28188390abe146c59a481d9a7642a459c4783806642a20adc29d052609d413983130636186c1b74015903a40f47e08045103a2cec00a815b0f062cb20adc6cf047e207459d801505260a7c0f9815b15aa1e0e09c8d3c82b71b3c1508293019e261200acb251a7a0a8414980cf0d9e0a7c11f81f3103a34cc7e0803f025a0c1c4c28ac1031200c40ed80950fd21e0c3d3815b002a1b4c747498583b220ce06487a6903b2d5c4c286cf164a08fc14e829306ce16642c582a104e60cf46988d3d103a26ac316842f1066033c04f87b0935709d41398827903a209c175883c93532b340ec8b3a930b1b3c592823f053a0a4c1b38b570d9e3f0419e8985008a1b3c19e8ff9047e0a7c14981f3158607843f449858d9e3fe411f829f052609cc0fa89850fd2065440e49858aba076c4d589850a0226a202bc0571a223d7a811c1fb03813fe601d821b1e0d3f0601d8daa9f4b009c2a7901a9f1709d413c91609ecf0f1424e8fe09eb7062401891be9e3b084409f4f0f8c360c52783c27704e612bc0e14efd8946153c27546cf8d9e2c92585c0fd0242041c596872516153bce0ef87a69cd7030c7874b1389660e123d2c3890f651dbe13a827315822b0c564873384fa0b4440d46cf8d9e0a74150873302ae1dbc0a38b128edf1dbc03182930542033c06187a48edf018c56647338d9e1ccc3b7908d0e5e381408b8fa89b1b08dc26c8f8a8e67018c13a827908021c9407d80fd025e0514231839b163a2af4061815f0dbe1ccc8454b1d805a36323b7c6cf00c62b5423183a105260a8406180cf090a1ee2367c6cf05a62b12367cb1d0d9e1dbc57646cf818600a413b82790076008c01f80550d56361c36787311b4642345878f3d16a52546097872485a70114169494992a20bac4a447cb82621c923e4c0c50f591f1e13a82730f921f1c17187ca9a6309dc13c803b008a008a03ec21d00f91c9620090e08a3718640a1451999fa409a222c1df0ded0ace0808cfd1e4e004478341ed823a07b2054c0631cd602a48d68b8e82c700f479740a99cd646b401480c315ea2be429e84d300c608fc2318df10e5e1cd439687310e6e1b0c36787651b0e1ce43708da317e6036469886f7001200347e087251836111408a8c150a32187485683c501520fbc15984c702c514662888c21091618cc8bb85df120d111629e8df10e5a34c40068fc101861cc46c386f70e6e1b8439c87350eca118c1ce84d31b9a1114221851b0a3139ae2698c190a723d7464c85390226018c7358db49db7121438ec45f0f7112de24a84b68a37131c1f643258c5e04c4662429188b233a20b1c463018614f41ce84d30a36146419284450c660a440af81630e3a04541a24e37801e38da75cc6a90e6a4112692cd2508353a5e01391749a9700bc7b341fd83fa40746a581be9ce3)))) (q (q (ReplayFast.packedGroup 6 0x256615590f892af136428649258216041c6164855824235dc77380ac881725944ac840b12b91f7e4ca84cd14491f6e49289568e4f12e47c84411880210c2207c72713b11036208840d081e2a3a208ca8908222a7a3ecc123198911063ed84410fbe10f43ec4441887e110442a49698656055a4b3c92b0cb6191c4b7484d831606fa384c709109a0484621484d8e122bc23edc85d109a11243ed45539992154c66249558b82170c34a492b92da25c43278974924f24ac4aa8927098624a24aac4cf12cd24ae495896b098a25a2492c925098e2552432c4c710c929e6262886694ef05e406b47278e4e29f42648a7a94eb050c8b0813a8e13047c0848708939b191c4e649d994f229d42618a7693a7262c2668a1a93a327444ec8ab113a62aba574cb5b15d22c0c08e8af296b746545ad8119165d465608d812516450c9e19382d8a2fb01340455179809a02228aec029078e45728bac03900fd45ce02280668db333f436c8e22a2d715042e58ab8a2d3149c11e514989c20e621c5c38b1f851c562fa87149a03136472982371b1a1c2c04785311a02141a2d4c5cf11e216a428351379a2e3d3c117912d80263d2a886c493004543d611f829905520d9c0f986f8a1d3179c31d503f873a150c81f50c3a186022a029c02b00a543860ed81df1785437e1689145031235947d04d518b0a354286dc4930321434e52482e314b930ce2cd8595080d19b6702877d0cd92ab601591b493af46643ab491999920b4461948fd8d22121a24cc1910b36165424c91a491e7246447983db11f9274e26289d293a3434c55689d1097e275a556c4cd098e2ab2869c4cf098613244e750c3817e0f5a85dc04f01ad42be36b875a8ddb1bb468550a789ea0e62850c5310a5a073c25c5081870e340a7ecc09507f200a47ec45198a321b027a0cf7d0d721b146c380c302260f1c7a0507f8772469a803c49d088f111c8035045822e1aca50bc09502120292303c23b012118166c386c51e8115fe11c8e4c869318142bf8606868f09cc15d82ae851f0d24147834692f7195c55549798d0219024bbc977142225e42248a1e92ef285c4bb843d12f5285e21f8441142d2ec60f081db17613bee0a38efa94c718c45314e2f8ca638ba20bc03d082d1b3601486cc9fcf082c7f346e382661b8a585c113161509e61ad82789fd315bc7f4503b802e3cf2594c01516512de60388b788e9b0e7c3a64f4180523d02818c5e7073140b67e59061011d1ab60f086ac9f7711ac7dd502b818a0fba7ecc3c71c563c848ae4e2b88ce38aa7e7ce531f363a9a77dcda308c603fc0618efa9f030ea41e28d7e9eeb152c83f4e138312076c40240b7806601146f18f4d1e9202040ab80b70162384a758c02b1d613c3e013901a9e0f031c3d44ef99b92394c7c046b38052119c06386b29dd7166c25948058a8a201274dc8691a6a1fda748c52d1ae634a273fc343199939f62ad91069a23016468891b49c93166c2c383cc965b05f4596818091cb0f8c4724e41824a066a6a0d137037d2aee3f1823c94cf21cc531ca671a822aec5314a678c9e195c3248a66957719a43298aba94c7193c3238a629577197c55d4e2f8c8e194452e4e2388be40b2705c355030937f629481cf096d374e0838b1c9ad335a46cf4dcf825e3baa6e3c5190e7936e611b8e7e9a631244259421d843a2a0a359c3c70d6534be7188e411ef92e0e269853f13c92d0601f8dc8966711bc2ab903f0e5e38143be8e7c94df087430d8a6e965b0b0c06a4b0d8ac60ed2584c39d1f6d2c1e10e8d3296030b742f7914894d304b481d4713808a0242178c2d11c921c4c1784497839a125c25c466d9b9e13ba059c0b30cda296c32b8aa88cdb19543368a68816719a4333864f14bd02c605880b301152bc660b810b17e12bae8d5885c95cf136c24d4ae3855245e256dc0b701ca3a422a9c55319991f8e0468335011501b601a8ef900d91db6257876c88e311c48b447598b5a174237cc7f70fd209143f146d78dae1be43ac438d8a9e00bc7ae838d20352af67ec854b0e5e406c68b8005800a34523ebc1df0fad26860999000930709f44d0481d84fa20823c2c1d91a5d1dbe0fa80668dc709d413982110dc51cce0938ddc882f0a7c1498f070ede083c0fd427984ea09cc1098f0e80e301c420b8b650e6609dc13c8023007e0b4c3c28dc715991e1616981d50ede1e123ebc1db15891e164d48b488edf09dc13984af03811cce13b8279004600fc16980150e662bdc69f8dbf1ff2207469e8b41161a2b0c07e82d1012a3a6c7ba86d08e670b4c57b8293053e064c0f9801504e636fc85487330ede07643f2827d16ad1cce5a38733161d1bf61e68fe080e3105c5b28ead15ee1bf401780770d72361c13b8279004600fc031807115991bf637e820f16751bf67838b3a8dc70d6418940518016014220bc037082e2b5c01b803d158600ec55e8015002e00943718ac51f1a1af43528293053e07cc13981891a2a2b6c37e821f159209f40ed89828dfb13641cc83f1007600dc55e803d1586005400b80250dc62b1437e8ac10ec60514048822b1a611bf613a8279029604a407946e39b922b6c7d384d715821dbc8b982130f091b3e30d821e882f2d9400b803b0d9e00f45758037053e0a4c20b8b071b9207cc57681d90dfa3c5c37146fd95d609cc10f8af104fa) (q (ReplayFast.packedGroup 6 0x172c2a08912819f145c0678af689ff0e1c14f8293007a0dec0fc84fe8b3f18cc3a540cf8b16167c01d80cf1d5a23ec03f863d0dc610ac1e646e384c20ed231ec59d0b162c4a067c03b0b32162c13a8273019e3ab43718d3f11f601fc5bc8cc516ea18b459f81270bfa09f458b82d1147d033e01d8b2900c634cc56988fb1e76084459f8b79198a062401580cf162e0b447d086f30d8a37da067ccc516f22b4c59485990b160a4c150827312a22dd431680cf0bfa030c13e88ce8a2f16742c5801500e2139457b8d3f11f61bf227fc2610b3a162c14f82930baa11e625c89d084ef17544d8426184c201c413b8b5d0ae22d92130c4e504c209dc23c859d0b32162c2cf88fb1a7a12cc2718fe1073210941e64261853a166423c82770fae15cc31e826104a609742c984ff09a6018c29b8af7159a2dc401385170416460c5ab451789ca16742c584b31676128c0ef8727139e145c4ea47d796ba139413b826100c613fc3ef87d715ed1f7e2ce858b041a00ec2598e6c84c309846998af704ee018c27f87d79d2e2b32130cb5d1a6613fc272827700c614dc2ce858b0fae1274259803d236e09845668af709a609d4139802709d61d6c70b807b01fa0b948c48b568faf0a4c2c582770ae6174423c859300c60a7c13990e703f21f7c3eb91e316851f7e51189910982289a3ebc27700c60a7c149827321ce07e414e859908f215cc31e87df04ee018c14f829304e6439c0fc858b0ae6174423c85930ca21f5c7c883af13a51f5e149858b0ba22632393c2930b1617444cb8a39098e28da27fc47916d509de14e8479053e207c14e8479053e208c14987d704ee15b42c585d108f2164c5a4829f03f61ffc4d4872709fe1fd2393cb490fae09dc149829f03f61ffc4d4856d0b1617443938501130d1c9e2ce829f0e4d192e11e808e89ff0a4c14f87d704ee07ec1d7858b0ada174414e859908f218f428084ff1316264c3258b708fff2034899427796ca11e45a48829053a0a7c11e8e0f011a005c29b8af7159a0a7c14e823d1bb21af43548da51a16127413b822f16d509de13b82730ffe092489e8222905311e42ce8599053e0a74150823d09c602340478399002e01fc07488291bbe055a414c29d08f20a7c11e808f011a005c03f80e90b32167c20347e18fc226b2411c23d1c1d207e00b823d0119203628091b68faf11e440687d703aa14dc14f829303f62d3c5be8045045e092437f86b70eee2bf40198daa901b11e440647d788f2203440f87d710460784569482388f21f5c40f8a9f0af1207e23c881e8faf11e43eb881f901a2d3a3ebc4790fae203603884e50af11f5e23c87d70af11f8613a8273133e0bac4d247d788f21f5c5be474384ea09cc3a1827504e60b9c177899c8faf11e42c9858b053e0a74149822f047a26044cc8501132e12fc2ea899a88f32b14169858b053e0a4c23c8b79151215ac2b381fb0ba22e145aa81e10b961fe223cc2d308f21f5c2b587e1002a2b4c47d8fc1007e2cfc02bc02b03be128c02b47e18526162c3eb85690ba20b4c23c859d0b320a7c37188fb0c4e07e4259880d09461f845a18b390bee1fea406c27504e6207c414880d10c6218412f82eb15e220da3f0c27504e61334251882d104621bc1758b388faf1f5c149829f05a607ec23c859d0b1626ac3f08ad3105e00544ec89a909661fca4ecc5990b1609dc13a8273007206ec10b8ddf159234f456a862d024e17f46fd8ac08fc314dc23c82d30fae26ac2be8293053e07ec13a827303c21f843f287e713b2289410b8cc505c60bac3f4868b0ff528962ce858b09662bb459f49d983c216742c5801502b2276425987f314fa08824ecc039144a36ac24e803f1a1600a46f949ab8b32162c13a8b4f002a34f469f8133024e2d4c3168b47161e17f46fd47d785a611e42b38293053e07ec2ce858b13b226ac81e84b3166e1f5c576c4a30fe526ae65c85990b160a74149827504e60da43138b470bee20944d549d98526162c2e8829f03f6166414e827315da40f41b4862713b207843fc87e50fd21fec1778af18cbe3332576c59d0b160a7c4d484b309721fd24eccadf13b22b2237ec4b30df92b0e35e86a91a1520be24e84a3151e2b0a23cc537053e0a4c13b827308f22bc41d0856b0ac62d5457684d51eba2cdc169882f03f6009c03b86bd007a1aa417981c095e30b4c578853715ee2b340138b3495e311e45788b790a6e20bc57e8b4f004e13542b480771eba36dc5c086bd167e17dc354803d198a13ac105849d22052bc6272856500e22d3a23cc479158b13942b18ab180e22d72557cf1704912a7e272807104ee09cc0ea81db167e00d46b581ba88f30b4c2ce858b08f212cc01e8dab007e2bdc6fc8acc88f30a4c14f823f03f611e4547c03d226511e6149829f047e07ec23c47f58ff21fd425f87f288f326a423c46fd8b16167c37e4a8980e22b4c2b18ad694fb128c58d8a7b826634f2512c039226520be569856b1589209641282e3105d276619f89aa932b216442d864710b925d6024806a90cb219443444f389e634c23fec6470ff925c68e0905292df19244b9496d865a16fa42ac1b910aa2fdc07f8c0492cb16441e641e7806a079a42ac11717d91a4e349857c8cbb00b442a440d86560ca4389440b881a102a325c65d0c9628ba4aec40107fa02720f3c1e71099) (ReplayFast.packedGroup 6 0x3941108399004606b46fe8521034e019c1c2904d13a140061e283a49ff334741fe83ff1e661caa75cceb910593f8e04a8e468edf3d247a680450066378c7298d3b02ae0a64058876e8deb378c68e80e91bb90b762f782dc8da734f407e803b1fc643bc7f2804518ca31e47fc8c751e7a04e46178c6f012a3e5c16886f50da63c6406e4ff98aae0fcc89b90d6872b0e3c1ca4fe59d962e9a7f1cc6518f231dc69d8e1318bd3f66352919e9f8339ec1c0837f095228b27d1d1171eb53e363a086c500053dd62e2918e950708445414f738712431a7aec3fd07923fb27a1c33f04993c76257850e9e2f062426a8fe522453c0637591409ddb3d848464dd58bfa13b46f7915886431574190833f1ba93b9e2a588009d97013c3d2c3a101b2031c3d24e8780c62e9a400c22f03b22002145c5bb051502b60e4870a814f3a1c6cc4003815a000c0534ebb844a22ca0e8c309044907360e681d100453a3669490310b7d217e42f84cd10d139b6016810700f539760ab8b549ca3076c5dd460185de18026c4c35d0d392a1e0138d8919e91bc614c86f08c03169c13f8a870c0138a61608b61035e3aea70ec29b0511380e1688c3c9ae30c446b84dfb85360a9c1b34df98b82170c34b434585320aa40fd42b7856e0c7c17383449bef0cdc8b44afd826e2bf26f9c21320a91b2e7fc86ca94ef018c5e442c3858629da6dbc10b1fb136be016918492f30cb44bc4a01870e2802028c6810fbd000600080508ea733f43a94d9d805a45ba6b5c1171c39356e01490b2815305640544d378b8244e2698c02b1bed057607f815c9a5f0e5c880477385fa1dca145c2bb05150c16182836a9a03380c39a4c71852e34da13fc2b104fd2dae1608b6a988716ec146494b801e065a0dac1d50182019a0d2c1a5036a008a4a4c94905c60bbc4a54c2d87760f3260bc4011a3930161fc810b1c552ffe2b6871897ef0e6c8ce4b818ab232e25b8cb81022a2dc20e7c1cf0e1614b25d5c5c50b8226c25c2cb851756287c3278a1a97db107c2168ef0975719543338a2e970b28a45158651143113c686386fb078a12742788418970331c45b8812318092dd66ad83e707d6283a5b8cb710226045c60b4b7198e22ffa195c32b0652023a5b5c32904aa0dba4cbc255132d0d16331824706892d962828e508e2f10bc6a64061858e3f2403080d482e705cc38b4b618582096c1b34b5b85720c041b34b578d7e01e25aacf0101211d6621a8d48858b0b143ac41cf8a5a073c2984b53895e1422350c4d50d7a1ad4352912d0d412d3e24b8022968f15641d44b43a122410a496c2eb1259280601b837e93fb27f45004b3b89b223b47258d1c967308642874b37875e0e020c3c18722792cd610c8baa96530ffc2f0843696372a84551865f14b12c5e2ae802d16692c3e34c8f8703012bf623f905c947316b482041079462041c51c8c4495e7216c42c865f10692bc62e5887310de193441d4aed9f463e3256ac55720352b4e478908507092b160ed8f5e9583116c6c74ab7893a33e2555c45d203d28e60838a39101e2e6a54fc4bb0a4a07440464a899c963d0a51fcdaf21b128e60838a31188a3b1c51c8113020e30bc08f80fd147d0fb62e5845d07d928fe51f8c3a94fb188c30e8576947f11f482b90c91882312c626839106b2172c22e8633137a060455481510c8128e60838121188d28de5548aab0cbe297a518c02d1b3928b67258e28944f00b47ba49ff862a27bc65749fd944e27fc32389fc944f194c3268a2c940328c4500865f145d25c63118970944b0ae416081c094470a8c14a81fa93b33eac0a5801d0111274e1f9839f1ee5273e16f8316935709dc36287411f5126966ef8f931d1a267e00b825301190e9622a83f3074926760f2826a8fff134c3ff499b88aa40324cccf6f1d69265e16081c703e525ce6a48fe092c7258c4b9865912c1258e329866b12c5264e2b38e58930f1f8c0ab49818aa244924a8c3c920dd238655b88cf8bc23f32431ca071c7e26ca427cd7f074520064009042906f119c6c7482d89aa2792414c35b0d2d208e21584251cb9207e6998f1d1a7920361e590828fff14e47ae44959b92023c0258157067214cc298849509711c1e2b88d011a350c862368fe2800b001403b41b9881206e2137c26f06421c1c13f45d1858a17423efc32d1a5109fe2d382ef04fd16be2d78eca8faf039c16b40bf8b5e0afc14540b9817e02e23a5d0e90bbe142a365ceed095e17ac7b7842f0d951c9e699912f1a791bf609c9000819f2d2403180ce8c7b0fe47e1458b829623aa28bc6c504ef02548ae40cf969209842ce8599053e0a74149851704ee08dc0678dc9002e12e429985bf1b820d946dc826903f206bc73640cf846e033c31e808c89ff0e2447042778a2e2d24067826104ee162c1d984ff1b5618f601f863c8dc7219c8f3884e8c7b2d845668b25004e34ba2c5c01516b909de13b84e500e22d7413083b509022dac5b885410b1509de13b826107120ed42408b6516d614e42c5c599053a16fc2c582930baa098473b8b7084ef09841d98277082e2de45ae82610c7909de2c982610b160a7c14981f904ed145e5a48acd0b3a0a7c25c82610b320a7437190c90a2e16fc5b582370a651b8e1308b5d071201c431ec54f1085145e2c582930baa09841508f932192035c5928b710192))) (q (q (ReplayFast.packedGroup 6 0x18c646400780c6001c11cc76f047112664c3808a800f352c0318499000e1434017839b2195143684c8bf28933394c03184d9073212642864d4ba392352c2ae8e5b1a96076c2ae8c1709ca01c426c8afb183600dc1cc91c307560e143978735078a38146d291151cfa17c47e28c209a97305c0318cb3181e0e6c6a551c99ce63b2a8aec1151c4543e614b8366970315745c04f53843e143a4a5c27d023e252a6bfc45507e635fc1d54b47812a2d1a314c21f0c513a5602287e3053202c40fa8e629c170fcc091884e8933394c7cd8e73008a378c1698037029e126409b895d0046064486d858f1fa23a9c67f880d1c15143626c83991ce601146f18037029e12644ae802321b63f442118e5f0a19366e8e4838498d3116c09183f3078e3ea442787450dd630160c4827d006231a25a3cdc71809288614685bb09563f420cec03104fa067451080aa88db17e4812846d168d143610f850c9297252c05546a380621a8a0aec34102b936362b282371ea6347426c8d8d1ed6141c746842306720e1400b80908deb0fec37a470588be1c123b7ce5f0edd112e68e8de3029e394c7cd8045006e0b4c4ae80230322436c2c78fd11b3633fc411880d0895397606287a69a5b02e41eb46f585a2238a11cc6f5047243e22dcc095018e457469686f6847300cc2dc82391a3936362b282371ea613644768d1d1b1a470c15180ad0e1634a415482971b723972314c4d91d2a142428685610c513eee08d8fba80930aa414b8049013a178a8d4d1a91d2617aa8e7c40323863f848e4cfeb0a0d3a3e23580c5022e172c2388e8f2055470e79a8398a37f077c6494f43818e1e9a772c55b1e853a3e39c86dc94f33b94747486590ca133c53c4bb1976232ba871ccc5212a438c63351bb8382125c4e851b78956141414691b08fe71fdc3f984c90ff146c68d887faa35b46b45e081db176918a62f08628a36b140439551b18fca0bac3f34239808a383c6f180331bba08e4074813f029e126624c8023078202728d6c1e103be323a6b9ce491fc10a8e151870b1ae546a626c821916a546962578b38a3471b148cfc27b000505fe09b834b02fd2aee55d808c93e3120c6d089f0a33b041c58e494d92c625328cbc3cd077234728cac11f16ad463e23a90529673188c59c518d807a3bc289fc6450915435e1c4884289d3369c04744a18bf612842744f6b8ac2435a5c5ce7b007a0e1489f8f6a95df2bbc7718b8aa22b11548c6411187f20442843c3c90bd53f5e00c8fd689b7136c89f41c383860d141a3504f89ae44521dec3bd07a140ae1e3902a93e327c469a908710b111ce239904ea3132b4c73a518780c62eea7b8c61908fe43ec4aa8f710a15461623f91d2a03700bc2ae901a947f28fc21b5183812a0424055516f8906215a8b4c063176d45862008afca2b309f44fb46098c121a5a8a0c5bb07992b560168ad4a27b198c0b251399dde3b2a7e0c12523853bc61c48fc0810b04bc20091d3086a13f40428ef09ca307847285015a02a40120e6c1cd0971445e2a79116a25f34fc765512d88ea06d27ffc1db1be21cd46d28fff1992449609c8ddca02b38848a74a7388c629cc6d14cbf847e4402648cc91197d29ce53990048d47025416881890d3e1a8c1c99014992334ec648512182461aca88bc4a32241440e2a785431985409e2378eca83ff07fc12445b9826601f21d3c5b91fc108060c48031012a0b44813827d0daa1bac352819704860802102c205074d440653d9092a1f300cc8548df48d3f042404a818905a21a7c3688dd0836b377407e81b493cb17f48c389e4a1df17f466641b58e6e1b8439a8da5036943a623a914ea1cf3d9c0f650d789b23ad281dd03b1b91111e23a8446a16b08fc39350b380c61c9a829c54b067a414c1d642f184fa0cf411782f0a13b118c38250959cfe32e41a08cae9e7f378c7078f4d1e7d424635586c30005420e2068b6090f321e4758506f80c637748888ea0836b00cc0228e0f1bc608ac0a28249036a057a82ec7370dc2427282ac0d9018a1ef2769c2151da5414e39b86e1221d40c613e83c7018a000a680c33d1a0139fe19e8e7e90f33d8443c4ecb9d962e9c0318006871715747aa400798ca40c463b838b18ea0e6c2ae8ecb174e414c06e8c01006e2c9c00a90b520361cbc0038f5a87170e2c818cc650aba0374600903118ea414c68e84010736473c5ab505381ba30048778abd18f140c606e8f7f18010e2e6328c7701ba3004233838b0aae03748068c00a03f20347e84fe586ee26627f1c20b23753e8e2f084069ecb0e64200810685eb135489182f51df93d6e3be8f4f1a16357c1f8849d0be20e144068e2c9d0f1cd46d28aae9bfb0ce47464c8788aa321a642c72f000b1adc68b800498d347247ad4c6389aa3e8a369ce4907090c8e1e3884e840b1cbc7028c0481bb3b2c74380150da634f407e8fe51bc6383c0a2822b18c63d243b78139185e1c9c06e84d5040a32bc1688fe2840b30bc115814501fa0e8472a8205064631bc009801105a247647d0420587f630ba06ece7b185e04e407e8b311232208c04a8fe101ba12a436a8e4b0d4a0e64268820498c73f946f181451a7a00ec6fe90a9207a04b46178c8518c631a2642ce8f19fa1cf46024c6398c6321401881db1ec937f63698fe5008a383c6f18d331a7a00ec84a86f501d2) (ReplayFast.packedGroup 6 0x15841d2824309b2184c30c85eb1d9a2d4c02f8c2d03590e962d780070eda15841d284e5156208e430d861908e617ac01a89d1237639241448297097116be1d284e5156208e43b6861b0ac2001c26c867508e600d429684970b5e0702239c76d0ac20e941c48472908304947f747df85360aac0fd476d89ca2ac411c80070bd61db42118d1c8edb001c3b68ecd0bd60edc4f8476d874a13945588239000e13643ef8503037a1db424b88410c1e188c70e8b8a9083001c2728ab104721f7c28185eb074a06f42da91968fbf13945588239000e17ac68e85e1084646a22ded1411fad14967658c728a3f3f5c2de84ada2ce3c8a11cc239074a21ca239c8410fd6132c42142398472001c121803509b221bc0228d1d07fe12b428385eb15a61074046852517162d7c2398b72833f011404587e3006a0a6415680b10176067c73144ad894e12b42808b3a8473001c69d800710de08641d2823909b217ac2839085090636843ef89950a3e2bca437c3a512ad193650f89f90c9a287241ec107102f306c0858bf28f9732c460787cb1965205640988150c8e205a41dc1e1181d1f7e66b8cdd184233345c087de84870e2412147df824a0e6c5ab451f8fbe147a334cfdf1165037606e84611281197e55089231545196e32f865b0cc619a4437465b9076196c41e42919ac634d40de40dd81ba0a4464148719c4a46ac575866b10e12506232845718f92496492894081eb052c07a4941820e2fea49fc45708c232ea49ec86910da191c4354667954a2a8c3268a588caf20d442b865710b91956333865510e124be22d8cc4925b0b946624929907220ac173886a923f247c49c82471261248e3238aa48dfb00d40f782bd00cd194e37e86530cd2195c43849219c223312329c8690ca621b232fc86b10d2197c41c46db8d0a1b6a439c4d9151921864f989eb05c627e2121cecd000d0906121894f125209044a0424390c20914121892290c32484123893e90bf2c6c42f8aa70cd2297242fc6630cc2196c52d483f8c92198452f47fd9292250c4a382e712891fee3fd87fd0ff1209e4e589cd1391206e286881a8c0f05543034825946e38bc553864d14b5206e66687f3a35621ca3f4c8b714520f8c50946098c123adc34b47038e06434c52a47038e060bbc1758a508e0728f41738a408dfb20e441d864f107d1b6e3f9885f099e132c430450d904e209417382ef10350e962578006864324f4496892e85bb02cc6a28aa10ca6296211ccea3000d03762318c86800f0374003823916be2d741d2423981ba334411c80dd0a1a29bc66b8c99000e2f3c0ef8ed3134232c46398117018639f438184708473037466880dd198a32640038bcf03be143468e8ed303ee0b7411c8c4485bb001c06e850d1da632c46628c9903122f3c0ef802b1b7e31cc08e833d08b20c8211cc2dd04710c8613e80c302ca1b6c0cb40dd8a1a037437e8320874b3fe42864321800e143406e8ed309ca01c419083a51a7e3fe4765909d16b10e9606e8c1709ca01c42868007162a3fe2190c50d01ba001c2728071169a3fe2181c3c71afd037618180dd1936001c2868bb3192e3b4c64681f703c2157419083a519411f9e2f782d88acb0cf42318dd6874b15843fb4303960e14320ffd099187503762868b070a1a3b4c68e800709b207fc5e88bbf15a22f2406e82dd17360b440fb81db0fcd037627280711b7e470c2b280dc83ff143400383a503fd08e616887e683ff34740ff82dd1da608e40ec82dd03ee34f469987e7236e2abc7f087e907720c0c20385e1236108e661d82d103ee077c3f341ff9a3a0b747698cc7188232bc0ec8455073607dc802855d04721cbc39a800d1eb236940ff87e6874b143476984d91b7e03744c281d9074a0cf4231855d1bad0e962868dbf01ba139403884d9198e2d648e18fe1078a045c1d2498589ca01c45a68cb3195e470c2b2c11d20023f82000c6eb0d8a0002286c50d193214340038bcf18321594658898519a234741fe83ff07e2305c62281df00562d7c5ae81891e663dac66b855b020e1d8c03d81470d7a1ad46398da50dd633f4772824d032e3744662833b04f60b3c311919a930b14340038565183232c468e8bcf005601dc35c86bb1a46361c35e86eb03be062467c8197093a261409083f109b23ef420c85f10a0e3f1429b8cd70cca27822b2c50d000e30642b28cd116ba36322b2c565179e077c26c8b3d198a084c55b8508967b06245e781df0056049403d8f010d792c5e3228482955f0b8c17387e5012e1fea43cc00b1d61143643c8c0b167a143427280711a3a305c1ff83fd1e660e6c7b58aaf194121e600388791b962e3a557c461233921e658b850d03be2bec27280711a3a0ffc1fe8d8d1e66303c7b5855d18422fdc230873510f2369401f8aae9683116c83b4b17873600ac560499b8736266a286c50d193614347bf8c0a930f1aec36f8d068c53172c2d48483154114366e5800718362e3c2868455000e2e3c60781d90aba08e4802803f1d0d143660d8b4104733bb468f400780c608e4003444b808a018c7298e950931001e0038c190a1a305c622844b1b0231ca286c0071832018c6588c99005e33442868c731ef61af43758da509b200dc0ed8e7d1ebe335c24e8561205218a2286ce731bc631141f981450ec5001e0318239000e143458b8c0a8a1b)) (q (ReplayFast.packedGroup 6 0x11a0d5c1e1071220fa05cca7904ed011e02380b9007a0e245e781e113660d147ca83d714da29fc4d98863081e07241b088e48173154402381f7235a1fda05ac27d1945011e2a881ab008e34f43998e5f026633140688cd1072a3112032c3b707ae3f840d380b880bb01b47f04047835601740328047016a029c7e881ad1426335c23f8a1907be0f84514904d116d06b60d58065014e335c5ae8b5f0cae089205ac0a706ee12c4254849d19ae2d7460c8b5f08fe392c7c184310be244d473640a7835a3062023c037076e0f5c0238385076e0f3c05a896680cb017405382d500ca096a192c47f0c3a3622032c065064a351c64c84a3152d0c961118a0d116e0f7450942d5806e0f441eb83bf0b120a641548047169e17540fa89d0814f0174053806504b5029e03683d1014e096e111898f03b63262053cd550fd101b62c48eea80bb0174192825b0706029c0369059135d096e02e832505aa12c447f803704b50c966cc81af140d029e82689ae80bb36640538587091e017416a88ff13610b5601b806880bb029c249859b006e06ac16a80cb00ba344c0308fb5013a052c8bc42d5806e3e54053859b07a21fa2053c037014d096e4a389b0829b053416a882083571544192825b081a2ea40f0843f09660f241e580d9018e229c0fb8a23068a1d8482383d51226331447c83df120222dc21581aa89672ea40f08d330966036406388a6887f2ea40f0848518fa114c4e383450c7e031c480440da0aa096e2a8825a82e710340b9425b864a00ec12d83b71a7a34cc4a78851085e10ac09c8f3d10ae331421f843d0fba21b40d983390cea2d6c494425b80763f8469e8d33129e04e4662825b10720cf4292425b84b61bc455a9172929f121442b845f08a631f2192c551064a435a259c1f71c7e3612192c94f096630641e2852508be1ddc0168113018a1ad435c86bb19fa1b1436f8da3014a388c8a78c450126051419240b5816a0f42259c959183102d62c4859b016a12ca4acc551006e0e1424e8958816b02d41eb8299017217540d38a2907d222da4b3ca0d150a069c88d4959805a255e5618076929f253c60c8cd1078a21ac292494f890a33442298551078e2a2a4a3c70b015a25d2496c313125925162158d3c927f03643dc441387e6114c2fe84128fab04543ea486b87e63eea421c53f09a61e348334069808a01a23f4c2230fd120fe43186fa835706ac5b08d56902f155c421476f81b2031c3de46878aae19ae242845b10ad199e06187bc815702ac32dcf210831196611188108caf187473d803d06ba2bf46b6847f07fe0ff4725869d1af60634316d0591a8e0702314c03d0bc2177e3168d4d1cf1149e75085e116ca35347f04461847e033c1078e7b0cb10b1632280070a4e195416284578c66196a162c4570a4e118422e8007197a191432a82c50c46331419f8a590d0e47b222bc0070c8a149c32a84610bbe18cc1cf866708ae191449f80070caa18a43a58a2a8c531914003866b043220fa2efc0070c8a149c32a84610ede177c003876f0c8a286427e86288bbf001c32286551291149e00386450a4e177c32b469f83be277a32bc45d0cad196625790871dbd195e40b86568a4f3ab400385270c66196432dc45d0ccd19662a085278a4e117442b4527800e11845bf823f019e191429385d1210a117442f914d128917467f990ea8a4f11840038c2719ce1dbc1f985270426083c6628ca7005e1962293c645000e1d2c2878527095617445c24559993e09f466544618cb619142ac8461128e2c5a32dc46110d5156600384610c8a1a7c32d893c858b191455186670ab2191c1628aa09293191455186670ab2191c3868aa088c3118432280070ca90b1616285d1095643aa2a3c4ab0a0d118623086330a8d1a7e322908511e23f441c4837c8ccf1914552914d0bbe25222a3c5470c8a001c33385df10d9199e00385470c8a199c436865ba29a196a333cf9f10d9000601580008ab3191433344618ab23ab41cd8461000e1a7c60f46678cce25267cf885e928f187c2e78e74928b2174324885a8a4f149c4bd8a5c9287041c615810b17f125061a18939845e00147064923825e020a437d1451aca2712435c46110ad210624591d29057043403d86bd0d4a3e5a070c10d05a245ec03d822b0d7a1ad438986a519fa0514070466b998a0cfc11f822f0cd64184415483f99461476117851c90572994638823f045e454c51d478187e60fec6274767a086302a36ac64522dd1a7e3c083a8800309f41fd869f05a204246e886d500021b42335ca3b229a28d228ec4d70a3a410a334c8f1149e277c0ca8ab28a3b1d9c28e46598bf2210232acb810ca919465ba866885d310a42f542dd927227b417489f4816702cc16e86510cd6196455c465185ba02cc532865114c1208609480f6902f1a1c2e4476f88ae339a3b6c43102ee10da33ac82b10d60bac4104663841e3c7232ac5410ab632f2327c7e70731184e84285ea8b93172432a88690ca221b22e4c85d10b2193c42b41cd806e07322d7c46b205515860318fb889b7136c859425b84b638a2148c8f10521149e331883e89b73ecc3b74243853e090a253d1051dc511ce25384da874b159c2938dfd011d0ac615290f484df0ac413742438552256211cc5c912cd06b63af8cd080bf048440b4007800e139455882390eda) (ReplayFast.packedGroup 6 0x52609b861d08fe42f40a4414d9ea239820a4c1ab04461a6405f831c81c34584094835d0c3617ac25782190926079c86c831d029a05248b240a7814e397c02f857b08fe0c0c2bc8619217a0cb46578c0f187600b4070432d865a029c02f857b08fe0c0c2bc8619217a381c72f8527182a31044978dd28a4f0cb4053805f0af611fc18185790c3242f47038e5f0a6e465460f8bf303d304240f4432d99623314053805f0af611fc18185790c3242f472f8c19020e311466a81e99f2e0fec0f4430380be029c2bd8e5f008a00dc130804f1ce602346f18521028a053c1cc83f112ba008c18184a7065a32bc5778dc316210cb60538e5f000e39cc6f1814500be0114046852107320fc4253832d0a6e39547aa843f894e10fc582432d95fe1d8c58c43039bc6053c7298f9b08fe064486d858f1fa233fc1a888230309029e02f85370a4e381c0538cb119660cb465740a780be149c2bc8e070a6e029c69e87331a763a8407e850106060fbc66d88179c26326a1f7c45507e60fba181ccc519a231140e48cd4814f017c2938e07014e0c0c60a8f7f198d0c0e29b91951836048c1814527800e017c2bd8527044a39cc38481410f89149e6f18045011a34f4293909302d205ac25387e98b82369a3e7c80b07fe273a3e5c27d023e028a3e3c0230b3606423c0c3510d3115f6354882c8a3b18cc28e457b8afa001c2bd45d183b63d8a02fc5d1006e017c3228ad3000e195473a46878e5e345c3b345d18d0e32d401b805f0c8a17442af91888ba3017c2ad803700be19143c085cb0ba221a23c0c687194a017c32281db0b963a6a343c03700be1914569854d1ce917464de8d631a6a23c47e9451b9baa37bc1c9902507450ea609085f51aee367435d839323310d2e1aa834b055d0c8e04a8dc708310806094818080bf08040ff805f1bba04cc07e8e5f1a761ccc00384e51c0e0c8c65783a91922330461f83fb23b507a616881e8875332bc6348c8c864707fc0038e070402017c6ee81331cbe34ec510832319b6152c663881d19350cb6233851a8647377407e83f308aa0c8a100c1ff00be377409980fd1cbe34ec3998007198a080465e8c8f187a380c3c09016840307fc003805f1bba04cc6628e5f1a761ccc51082011c263262100cce718a6329c100881c83930254071405f83fe0cb40e4800700be303c20484e500e2307c2a58c2115f6103c30c845b071717447f28a7080bf072460781c903fe001c196839b183e152c60d845b078e0fcc4278e7300bd0cb660c81c983fe1394196807107520e2c65c847f0c3207247b889550d0d0e2e0038e0707150ea619681ff000e0ea46598cb70da70fcc584895f0f950ea6003839b08b615741d4872f000a1d7c66d46958f7a21441f183dd10d2351c424432d83fe029c1968cb916922d44016847f0c3207242e890bd198a0f147b78c3d020e3ad404a84af191e09f486e432d83fe029c1698b5f19ae11fc30c81c90ba20cb466283c51ede041c6228eb5012a1274257819d19311a1e2e88f6f0f8e3ad225ad01d0da612d2227cc8520a10196032844e83ff07fc0238cb483ff011c34387e90d2a32c476581ff177e03241c4854f1fed07fe7a481fe8d2b1fa40238695090a1f3a3fbce2720711fa634380470fd234fc65947e9808e1a1c658845507363edc3978e0514f636fc657811118751f7622d878a8f9f32cc22a854f10ad1a1e0238c0f0d2a1a1c1cd91388f1b009c6c74687808e32e434381c90f191f2e0908e2a8f330e34646478d99660f1c3e54695808e32c2343c0471962153c6d8467588fe04ac0a58fab02fa06041b18d5c8a370f1c70544438a72402a196c12b0802052c87b87131d8242f20d9c0790d761b7c22f914e8357088c0d9831880cb1a741968694808f011c03281ab0886146c22d8659193a397c765855d1ffd196672f8ecb208e40546644657983a406c64e451b94623072191c55d0645110e221804700ca33641f9855d07561cbc7028d3d01fa38aa221c04700ca0e6c66c8c1d08aa157480641ab80ca011c1cd81ab08862f4c28d8c9d03b2116c69f8ecb01921f3a28dc44316ce00ec5bc90471992116c69f8ef11d96414c66f444388863382259c51b1bb1110e60e839b08b63bbc58e81071d96047c2008afd199106ae2218065008e15741cd81ab0712116c69e83f3218e03f47c041ab83562f82221c065008e336460e8bd30617009c1cd883685ab031c0628bac84b70c2c0794065808e0b5412d80651cbe3b2c2ab912d1be10196023868704b6011c88085570cd600ec69e8d3300ca110a249c58312c9110e2ab839b0f1a214422d8fbf10ae1cbc0b587dd08863d3a1f7cf811fc10f3e8aa8f6713c9096e02382d504b60f3c76585571be21cc439c87350eca1cbc231839b092612cc60f8ffb093a3f441e280c507de12fc88444b395f6005401b85571ff63d6c24e901f0f31124e76585571be21cbc231839b18360fcc7a784850f31096e023825b0aae1962207cc2108fe306a12dc04705aa096c207448f894e39cc572443f8aae22d4397839b087e44dc60f443f95f6129a207c5571842116c45a872d15f6129c42b8c1f08fe210c60d440d83c22d021e7c25b008d0b5616a804687073ca486142d58712205a12dc39b15a9072623f813706ba0c9451c8d6c808f011c66941ad83c23a9467a40478aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x3e92181c0e102220e840038303181d044607081110742303c65b8e971d3a32d2088c0e10222103c64a4111873a1c8c0888c08801b00340708cb285eb001c39341dd831241b43e9411188b6031c1c540e181c200345e881111a7e3b2c01d8a8311f63ab453b8f3d17662f4c86f8b9a822303840ee811083e312746da41dd8742001c5e98b8f0a9e00b41c68bb303ba36d2088c0e121e604447658eef171d04460708bd5001a03840f88bd1019e0e845688b8f17a63a745d9811117920d6409b82130c461c843278635210a27f45eb41f197aa2f4429e84d307422e3c0f88bb31b6a12746ca84eb020e1d448b88e1913b107c617a84a70456276408341118222047c5cd814b0a4d044608881f088c709f43e4438f919a236c17188d681c30034070838f0742001c01d846319b22a0c6648f2d1892372447588fb007e34f43eb8c9d0e2e1a8a231c46311f60e843958007019e34f47b988230b1e3a12231c8fb20f2326a1c7c0e1001a34cc01d88fb1d5a08441c78cc908c634fc79e8ecb193a337c2598c4888c73ab466c438f871e34fc3d243a7851a0f2c1d3438f9a7a03f447d87891d96336c64d853d1fb20e3c0a28463091e37c23c4c8fb193636fc699821119b6331c6238fd913891d9e10a88028e670bbc8bf44b39a621b2435289c481c312cc070472d804e01dc6f286b70be21cbc6f68e2c83bb12744ab40e181c2003460d83a1019e1cb47658afb231a302c01580c90742001c60e8af915ea14441cd908b1ef21cbc39880430082345c6c381dd0ded1cb66e480171ca60e841c4837f07020f2c1e4870b0e5a2bec704472d9f3608dc73285350ad23a3238bc2d10f11044668289c481c3003408880e0881f077c83a89e68223009c1d08e0715810386399840f02220e8474e8ecb1816038460f438b8a861c5a088c38b09ca04421c5c0cf07423a7460581df0a862bec1c480c708b60e2c61085cb0c661cb47cf88448e5b26d44738ae31f59103e1d0840f1d9611b660e80a9183d103e60f873308da307401e83a107120dfc1e2853d09a60e841c488b508b6031c39687310e724354610840f0cea1e4c7938bf288db11b460e4733a1ca306c66d87238a863c3a390c2130c4604dc51f438b8c3215bc23f838a888b150c81a84448e2f40cc22246d38a9e0eb20eec1dd1e2d18d619986350c360c62327c56f1ee10036006864f177d1a7619781488c9f0034327869d1b6e30ea34ecdbf03cd193e7bf8c0e80bb00ec03f8e53207a193c011809d15b601722bec7310e6e361c37086f702ca15f2327c19121b635ca2f6c0c918d515f60ef8c5c8ac3299c65c400d801a154c01d807f01fa34cc1088a771d5a2f4c26a8561204e153c6ea45619a66084453b8dbf168e2e6a2a9c75f171d149e0cd8d05071d146e2be874489e3128c63144a7805e25f477e40a7818a1e8a006c00d014d019e2f68066891f1cdc3708d06865b0c4c15e8184851f30cc1cc4205895608120a4c2d90bda193a070c0c901c10036147814900190a3e00686d3051e14f41ce832c851f0e8400680a91d960d64170853d09a61b4c1ce851115ea2be41c4846716121cbc3be83f309423d3c272837506e61e543c987910aea1a243228797051e17cc390443f8bea43ba0a4c03b00fe03f429e839d08aa401c1f7400d873a10fc699821102920034765443f8da6307458483a107121cb4233854308123c943ca87930ade120a0a4c8fb1d5a36fc64e8cc9029231221c7c4d71bce3a2a196ceb91829081677091c2814f029c0f3d0451d95029e0538f7f040a0e6c60f8a7b1b7e079c625430b871e0002102cf7f0223307c7568cde814f033c1858205014e23ec2a788eb029611541d5872f1c0a1df4196820b087e044460a443f905a2fc2196ce5315f63d5a053c3a1061608144758007081211b453d8d3d01fa05ac0b481ed087e0e8422a83f3065a17f4053446da0f2302a21fce530ad236e45b7869c865b33341c485530bea13c2102c3a1000e081447d8c1c840b0e840038c1d11d60e8400384091a6629ec69e8cc90fae07b4475816902d603f41d08007073611541f9846d0e0633848988db883db178438b8d531fc1079e1ca8cca835710547908ef482e7045c7c681ec82930fe426b89c50d4a0e3c39140e19f123d8422240a78a9e146a006d03f0e5a1cc46c38e3d001a3c92033c5ef0731017e022908302e6019a024c0a7006e017c2bd80e10c3a35b423f90bd0792052400380488293038402f857b014e29ec2bc8527029103860f380a714f6303c0538a7b03ce06ac19680070736017c2bd82610a6e307c60d908d040a1cbc5f98d1701c21d9a196c1e70356029c53d805f0a6e0cb4609839b040a39cc5f7432d814e29ec0f381ab00be15e419684a7091e10fc1fc8b02865b029c53d81e703563074605839b0fb9079e02f857b014e079c2bc8037065a35b48c283c90093011404687e30ac20aac024432d8356017c0f385790af6029c53d82610a6e381c19680e1107a2d5a196c45b201a2bb464d41e780be029c2bd81e7065a149e1ae861d08fe011425387e901190cb60f384a70ebe2d8a0f3c0a714f6017c2bd80070292079c0d583038f3232d20a4c35d0291079e003805f014e29ec01b8537008a39cc111808d1bc620f43e2822b02ce380469541ab8356029c53d8c18835739cc6f1876b1889) (q (ReplayFast.packedGroup 6 0x13541708af915ea365c39787311c0a1df436187391a16357c250849f0be6045c06283c71c5616bc00183f50b020ad2068c3a102b6001400380d10459079e1d0800d02b6012400a8c1b02e63b2c2ab91171b2d005600283a1001a056c0248ecb02e62bec2ab8475002a0eb439787370efa1b841cd8ffb1abe12742f88fd1101a079c8bb8a7317e505ce1d0800d02b60124765847502e637746f180fd028a4174369417382b6303a055c00f1ad501f61e3827d018a05ca002c3a1001a056c024800500fa3b2c84f8cb680fb02ac006800500fa449460f40ab801a0e840ad8049000a3b2c65b855d079e38846f840719dba0a341e58fd0800b00140ad854300fa01c40558d3b074200340248ecb073a11d41d6872f0e6e1adc37083751dde079e8a78c148157003403e815b01560e840248f491e7d01c62728071001a00dc10e82711cf612bc8438b3503ce2d32138c00d006e0874055c3a1001a0124765839d1dde302c7098c0e800b003403e83a102b601247658373015632d423a909b0cb21cbc0028c1c8157056c055849d04e102ae03e83730716411c00683a102b6012476585431fa20f14801872f0e6e1df436186e101560e8400680491d9632bc23a80c5022a443c39980028717056c1d0800d00923b2c2a190030e5e1adc0558375874200340248ecb1b3e303a1b9c15b00fa1c9c0ad839d06e6195c65a4373874200340248ecb21a209c42518c0a84e30e840068049088e3b2a0adc063001901f603e8cdb00fa056c006806319660dcc1388c1b1a76205a1b9c3a1001a018c0248dc484e30034031844f1965056e03e83a1001a018c0248ecb19663364055c47502b501f600680ab00fa018c65b855d04e20e6c1ba4271801a01f40318cb7074201247658c1f1b16426a055c07d074200340318049204e32dc66f855704e101f6055839d0742003403180491d96150c1b990a300f90dce006837300c6150c1ce83759a7a03f41d0800d009234cc335850107dd01f60068543074201248138ecb181e01f460a4373801a018c2a183a10092409c1d0800d00c609c62bc848e845b0e8400680491d96303c60a8b33183902ae00680ab00c6150c1ce83a10092409c80640ab801a00dc055822d21520034031854309ca0e741d08049204e3b2c6078c0b20a217ac39787350e6e0f1470286c30eca1b8474780c5022e413c0b28003109e106c2ee8600845b0e741d0800d00c60124813822d1a7a40f40968c8d193a30dc82883f908a908b61d0800d00c601248138c0f183a056e82887350eca152c1ce822f22123fec260838a8157003401b815b215200340c980630155056e2a1839d074200340318049204e0e8c3978d1720861e2c65a40ab874200340249027181e1a1c828407d9a024142009c27d07f200c404a83c7015500361cd800d00fa155c35f8777002504162bc81fe802710345c7845b081a004c5e88d3f174e041403e800d07363efc397877d15a22b342ab8ffb1abe12742f88fe11046203484b843508022e6a009c467081a2b3c565807d001a155c0ad82e114f62e9c1d5872f0efa01f400685571abe17ec009415b881a01f4006855709ca2f24068815a820b10341168bd1225e11d4082422d881a43cc03e8105204e29ec6df8bc9072a2e6a082c40d17aa43cc006807d1f7e1cd46d2876500fa00342ab822f1ff644242608248802717cc1f98d170efa0e6c03e800d0aae342c7a7849d00260dd41b983ef1e963e8438d8105045a09c2247c6d503fd1036206800c88c718cc3ce4455a26e1cba0ccc879033111166a4907f07990f3e8748cca83bb3abc7ed415b80fa00342ab8fbf0e5e38143be83ce80fb01f45e981dd1a76056a0eec07d1766003403e81db0742001c2228bd482b70e84003807d17aa43cc0068abd171d01f603e815b03ba11548238cc9001a2d9c03883a11a7e4634765918f19bd1156006807d02b642d40ee415b82b601f40068c1d03ba2d9c03883a1144e463466f415b80fa003460e815b1939077603e8cd908aa41146db81dc88ab01f460e8f7f19b107766248dbf1d9501f600683a1000e01f422a8463007634ec10e8c9f005215640ec81dc88c7115403e800d007634ec10e81e10a9634fc76588010aca325a22ac3a1000e003422a8c1f0aba3a7464f8785206e3b2222ac00d07423a7424741e7873a2af457d407d8742001c03e8cdb08aa0e8400381e714f64484665407d80fa34ec22a407d88aa00342a5807d1002326a03ec03b1dce1acc09180fd00fa325a22ac3a11d3a0e840038e0708c6336c60f84550f19118e006854b08c63b9c64d8c850755123e2a58a2708c72004605444583122012207d0590eb90e3611f822303c23aa21c5c54b2256414204fc7a70fda027c3f24303847e0e8429b855f008d0bd60e38b5482233d1424c40e1846a3e62006c00d01c22efa006c0e10742033c088803b060600345a68ef107420bd2181c11101c200341818d3b22060e842bc803b1bbe1dba181c03b1bbe0c0c0fb838b043a32bc1d380c701b20e34636846319290e366578543071a31743e48475022a3bec1d6857d186a4254177812f0c3222321c6c1df04fa22621c5c5ed1986324c2228c6a860700ec6ef83a109ca15e40ff864515a640b424585c8822303840068111060639ec1d08007019e303c5a68cb51b6a153c2548e4b0e5a) (ReplayFast.packedGroup 6 0x3774699857900be011c2428a58838b1a1c06283a3038a17221d1c33d023a11ac2388e44872b19643358805170506662b281990eae0f1c691841286e70f3c3af86870a4a11ac19e837307ea3a840198ddd1a76017c242881d148209f420643738a4a03640628e9d0e423cc20ccc65717061592092c3ef024a1d7c53d83f4830f08bc29f86a91b4a1a9468682491a2a12740c34125824a0fbc343875f0332157c33586d31b7e11d472a839483331d7c02483cf0d0e0dcc2fe8b830eae348c0cc86351b7e0f1c091878883331a1c5c187550d8a1d44693819886e719646df81c9091d049609283730745145e3618d171e8e02921d1cd3b043a012431a8ec50cd50dce69d80490ebe0e8c3918dd90d72361c36285eb078a41ca0ccc3c71a2a003c40141258d0e012409285430abe14f411981990cd636fc23a80950a3209da0ccc1d91c821af435c86eb0d8a0f1c3cb41258d0e04940cc83ef0d0e01241b98635073636fc0e4845a86e71a1c1fa8dbf08aa271428b86f283330ad4138838b1b7e0724237402b83b200ac6c386e703310496343812507de390435e86a520860f3a092c049056a0e2c1b98125004e01e435e86b90d4a1b1468a80c71c6d1f963f2845a87530eac1d483ee925b136447691c2925303ac2864921825a3772330c11309aa36542778661227904d609a9174922f2e942fb8b989203188c21185eb043d23e62b184d911cf073c1518e8c91cb09f452448dba10a23c47f047e58fca11ba32dc3f9078e196c13b48d78a6e15540ff47e588ce17f43f2454b8bee17f42a543eb8fe21fe41f283df07d61fb43f790c50f4d22de09083c71a4a35da2cbc5890b2d0ea61e383a890b7128c0ef8d10887710ec76c48598bea216c8328858916b031c5d743a98a9a0ea244cc56309b21f2c1888506912b15c487845478772151a356cfa30731151e7f585470799071635681c4912703143d8473f9c921112179c55105e51b7608e846b018a0f1c39f46ad8d5a1b7242bc5510ab62fa2336c3b110ae0eca238ce050bfa439c336441b83b610320afc3c7022e11ac0628fc30cba35dc0af83f70d76064c36f8d2308e20594300841a91232bdc57d8d7a8e7f0cf439f4879912a22441ed889290cf128c556407d88d601f420644159b5a1052431d1e51fc1215e2b3848690a3392479b415f8b5e044c01680c508d635dc7e186bd0d721aec1c983f10d4a1b1436f81891ad6057c5358206909f03148ac48498a8a206a421c0c5103520fe67d8f0a906f1b5403d482191e242141be481d9dba0a342dd8fe090371ef440bc7b3075e1ee228dc51b001904ce0998fae900b1d5c691800c88af144422b47e98c6611742e581728e730f1c3f440478a6e35d402344698e821ce4234480382461f723f4cb830bfa275a3f2c4a30056077c88c451fa266147a02fc30700bd0cb61aa832c8bbf00f42ef47dd80523da2023c23f008d1f661cb8e908fab42040034243852e090a3e9c4031fd91c1e38380068f97346400347c9961a001a3d2cd03000d158e2b18006895b36ac25647998d32206a3cbc02d12951e561e58a2c8b7b0eec2de419f8542067a3c9c5e10c491e4684288f11b0900467d4873d0e823c94362801101491e2e269878a8f1b424402c478b8bea274a3c4d1c708b51e162f8913a8edf00bc3e545b58d8a460a097c12f0d0e16d43ea4329865243e22dac28d0b6a16ec8894765818a1f5239bc0d91cb91cd62b68e588e6706d45ca40d79f92035a2d8c5b10e63299c4f78ccc8c4311ec310472fa05a245a396c945218d1cae5cd91dd17910016002892c816b001405a4723800a2482390c00523591c6e00290e28e2f00146f446e1800a1f6236ac00523211b4e0028cea8d7f001458c46b3800a2dea351c00516ed1a1e0028cc48cd700146134659800a309232bc0051901193e0028b7c8c6b00145c845fb800a300a2f9c00517e917b60028c288bbb001459545c9800a2f6a2d7c005194916060028cd28afb00146764565800a31fa2afc005197915760028cba8ab300145a84557800a308a2a7c00519c9152e0028ce88a8700145ee453d800a339a293c00519dd129e0028c6689430014641449f800a31f2247c00518a111d60028c5288df001461c4467800a313a22dc005173911560028c44889f001461e4447800a335221ac005179d10360028c9887eb001460c43ef800a33421e7c00519610eb60028b5e8757001466b43a3800a2f621d0c00517bd0e760028ba8873700145e0438b800a323a1bac00519510dce0028bb48607001463042b5800a328a138c005181908ce0028ca6845b001459f421d800a3042104c00515fd079e8268866836b150473b4173a05a2aa20adc5730e3100e672f8ddf00722ee2068c11d2061005623f8180801b0f1c119400587420014003800d03ce0054181899a802b056c00a83a1000a001c65a400d836a05cc23783a1000a001c006815b002a32d418180d11839017602e813e83cf056c0da8173000a00541d08007213e32d20dac1b502e600540ad83a1000a001c0068cb5183a336423a8658836b00541d08005000e003460e84db19b105ce1d0800d02b60124765401582b600541d0800d00920824765401582e600541d0800d02b60124765855708ea0034068c1b51be100561d0800d02b6012476581730aae005460d80d103ce))) (q (q (ReplayFast.packedGroup 6 0x3f846998de3207a069c01180e5027d01c601b8dff00ba17ac0028063009201c424f85570aba153c2a88d0b0eb6385c6cf407182be14dc02e85eb000a018c02480e700e221546ca85fb0be611ac68583c7082901c602e85eb015e057c29b810b00c615ec038800505a600dc02480450c0e3bfc893848507ae1f4c0e681a90cf6148c33b8637131a102c82d851e83533bfc3e981cd224e17ac0d48fd71d9e4164112830f06021a620e6c4b11c2906a63e991271dfe00dc0119167039a062c15781a90b9a38520d4d14922ce17ac6bd84ad131a0a0c1128dbb0a3d057e0d4805d0bd6018c0af40e780c601240738cb4835302bc02e85eb000a018c024848d03fe03742e88a9d096223c43c988e710be197c270896c82bf19140ff410b80c6012435985dd0412342c67d904881cf1594085815e815f00140084099808a018c19a8dbd00d5017600280111bc601c4022805d0c0e02ba02ec063000a01240388de30022001c02e8223006e0114729809901cd06460c888b1142a0fa45044191832222bc1f18a0e83230f741ed88b881cf167c09e8937126a0f741ed8877237a24ea02ec0451bba41bc02e40bb9422282c1ee83db116626f450d40af8022001c031804902ae41bc2c0840d00c602bc27683ce815f00bc1fa4099877e1f1c1ea407180e20aa414c806303ea00dc058917280e3001400885eb055a0aa414c800505a600dc0318049070a1c2c25884850baa01c41cb8eff077a026432281ff01761a2c33f8535017a02bc0d38fc90eb902be03180490de20a6401b83850962175400284851d4204f4022831b035202bc3ae40bd8bde417a05dc037070a0b4c2f584b1000a018c0248485053217540388397013202ec6d38e0e81770b4c1568eff072e00dc1c285eb054a01142f086290d5a0b7c1e080230352069c1898ea102790266031857b11cd01c615682a50532018c02480450732382404c83c3017a0244290852b03fe19141b780b2800b039c002829900c60124152836f006e2b4c2bd807100c615ec0248641091602cc1d540718532018c02482a506de001c0ff848b1d1a02ca002c0bb000e191407382ad006e3f44169806300920114002861d215a07fc22582ad05520a9414c8e7b0952392c1cc852109c238240488099219e12b2002c0e7054a02ec0a480070c8a018c70780050a4207fa002c06301ce0a6402482a506ce001c15682d307323b641ff83fd05da136c11480710276001205dc64501ce0aa401b8fd100c604142f584a5086e064405d8712886f018c7a244338c323fca073cf4d006e018c30080e70c8a15ec569863d00c60124322836d0e36298452b843307ca2962219c063009244fa073c6010d0e00dc7e882d300c601241d58de307ae055c20087d3086616842f58619094a12ac038843701ce182c02f850c8c1727bc6fd8ed68b4301142008f4900c61a1c7e881ff0d261a240a48225086e27bc07281a900e110ce02284011e9200dc7e8849d05a6018c20884330c16185430c80fd01ca07fc88685370b421acc6ca82088c8f08944bb460180c601246f186010c8e15ec32a90b903fd1956031804902ae378a323c61d215a055a300c0630c8a18f42e586008c7b195400385d08c0300dc3228ad300c619142bd88688ba3156c2a68cb48b3f167c08385fa8b3f03fc08385f28a7b14f4423885307d21eda29ec53d10960f8c3da453d87ba0f6c3df45198db2368a28bc03109db15442e841ab88d6031401883c70355129e17382eb118504967be86bb0dbe0492239c0a9088d11c60038010822f045c07f846688db24543238912882711745f241eb84863e9c7268153090e07ac71a43f797a214444078010810b021476c43a38c320db21cec263199107f60fe8472872b1524885432389a60c8a1c9c5e123990dce232859e864714ec73342499ede43b20e2c96312a506660248542832b1be41358cae808f128c41f807a80230fbc00880471d5a06546df852511f6098c343807d0b0106560088047032a00440238ead0a4a29ec34386e10b0217f422a83f9078e0c8a0cac159103d061e23685fa824b11ac68340478ebe0fd2008c3ef024a066400884a708d60f1c08b80c5008e02ac227812d1bba03642428882815702547404047894e08741e3886a802304940cc8011008e2484055875f0cd502ae092839300221494023810b006e0f1c08b80c5015606541388fa90e8a1d048d18186832b08bc29f84d30062410c28b86f31a4e1bfc36287510492000c0ca84ea8157149401687770d7a1ae435286c501563452023c19907260044292846b038a377469983110af2011c242894903fd0716292846b038a19ac31e8474838b0e4c008852502be00dc08b83c7018a0dcc2f981c50cba09ec1d1437388d60fe47e183f482bf11ac247863d0cb100461b980108217057c32c40118726066432b8565073a14fc1fb8011185e29a41ca40118cae0e7401480c7078e042c00843f78ebe17ea1d1c079030e1af21cac80106050e4e1e7819907260e543c183f48727149423584e502360e541e380c51f8635dc6b4865d07260fdc35e86bb116e3a3c0a286a50dbe1c4c0b2822b1d1618021cac52506e703640628eda838b3acc23741998d0e0dcc0cc855f094e32d4006c46b0bfa134c00687450d5214e4276419986e61d7c343819908d60cf41ca81c50066) (ReplayFast.packedGroup 6 0x337c67081070c66071202fc5f100bd02de09b847d23261f3c8ad4099844e333473d845d104a178431340938052216a03cc8711841017e6af875b1c2e39b2028c04f01b1000e02880070022017c0018f49236a248a001c051000e004469f8ead032a000c36586bf0ab21c142ee4003832a0b84028800700220e9c04c83c51a7e01e405b804f01b2000a03cc051000e004469f81950cae0c0c8ee8c2e80bf014400380111a7e065403c804f00be149203cc19505c2014400380110126081c10d83a701320f1469f80d90a4a000e03c8002840f01440038011012602641e583c91a7a10bc69f8ead032a0b84287850b094a12bc76e9147050e182a04cc05100760014797409380a2001c796801080a300ec756819505c234ec03f80991a6607dc0288fe1040e36fc789881d01260a8c1da8507090e136411984b5011e1f5c28688fd13a10ac6062827d071e232425e88ca85470b8427b856d07320db4494420780a23f84699803b00fe065417082a309ee0e6421283b91a92081c09f42a3807601fc69980511fc2024c69d819505c2207458083b508560b4a049c4fd0a0610bc049418f803e063c55d40519a6613ec1cc803b00fe14041da84210a0a3ab404c8d3b03ee065417082b111da073c15180511a521c6409f91c3019e26a43a187e0856334ec0ca82e1103a34cc27d83990a020ed401d807f084214141588b0105a704fc0bb850c856334cc27d8399007601fc28083b5084206541708dbf01d2121c119808e832b00ec8548194850f033c3278e130459065601d868700fe02640ca8ccd0ada1c6439a813f050e34743438099032a33342b683b51d5a1cd426c82b10cf23f1447687191a762ec40fb91c301b22b244198b20856342840e78d72850f1a1c04c8195199a15b41da87350e3234ec01d8ead176207dc699807f195e08cc04682b1011e1be402688fd12d212ec074839909f62742119c56d0e6a1c6401d807f1d5a08cc8be808b223e08f400e82a7053a04fc07d8397239d08ce7a2808709322aec07281cb0045026601d8de31c1e1f541c38098832b19143438d33007601fc69d8ead03ee2ec411981950ac613dc2818501205a0e647f086fb084a42141d78ccf08a6209a0cac6871a7600ec7568bb103ee191403f83b51b06065446d865305070cdc74642339d5a32bc2a485111a762ec40fb86451a6618cc81689df0a022a7c7f089d513b6421425f89e28123417c16f833101210446088808c8453425441c421d9f0e190c19b808e842b2aec02581570c95081e6df840683b30fdc5f141cd89721f620d4c1e11315067e131881e814b238455040938a8e0e62001c00f08de030c13e80031156085422740798d9a003e21a8005033e024c16981a9001e0eb421d400f822600141e2802d00f21af435c86bb0d4a1b1436f81cd018a02940078f15000e153c8a5808e839b044c03c86bb1a4600141e28e9883530564039859f000a0f1403c86b90d8a03140168ef508a9024e0cf81130352067c049843500f2031403186bb0dbe3fd408241a9875a10d40e68011000a07643928f6f1db1024e21a801103b20734031819f0abe0314089802d000a0f1403d86bd0d721a9436280a50126003c0d441cd886a018c0cf8073000a0f140ac859f039a10d40cf815900e6167c10341d9833e10d407e80b70d0e004409881d9040f03140168005078a01ec35e86b90d4a1b1477a80a51c3611d20ecc063000a0f140e6c44f036703140168ee91de9067e21a80b70d0e067c008912507e9067e21a80b70d0e05640cf81b304e2001c32c80630a2e08720d9c03705a600146ee84db025a124c225419f816e1a1c81e83f4825f16dc4a8411d8a1e0e8c4fd41038652454a05bc43500bf040c02f812f033e02dc08e83f4833f018c1e740b782b202da097c04500c60b841c5812f1e9211bc08a8ea105a202541108007046608bc26b8f191c8d04be031838b04e2047608c81b280bf040c09782e102b2017c08e814300c60b84238877080bf00d4882804500c6001417081591bba34ec09f8d3300be00446a48493090a383c3038d4d05b2067c78f86fd08be1c0a097c2b500c60e2c00880070dba16ba081c2e102b2064c0818435002200140318045000e35246218d4d04421f8c69982d9023a050c190410382b2040c0028063025e3d246ee8033085e020402f82e103260014621850d05ae353c389412f80c60b840c9821f05c2064c4274103820617240c484d5025e116c38b82070de61b1406291f0825f100408185c903260b840ac80c501b204bc08a827d006218d4113807b11561af4143828d18861a940c885891fe2291a081c1030802073476c80c51b9e18d426880f7831200c41708159106e1af435c86bb0d4a1b1436f820723c245741678093028a29d407b41cd8206064c1708159018a0364097827d043e27da081c0070a86116c08181cd05e20e6a0e6c45b05c21c5c58081cd0ece18d20e6c0070a86271435286bd0206066a08ec119023a155a0d4d1c51eed069e2b482371b92023c77c804b02aa2672001c27d022a00c40ec80c300a6000c0cb86c7001641ea029c0c30dd21bac36386b123c20024029415f88b2368c0a387f68217135441683f9215d039e31f87a2815f139446b40718d761b7c23b910e80bb0e7c2a4851c800b018c0248045006e001402e80711bba)) (q (ReplayFast.packedGroup 6 0x4e421a8e531a6600ec03f8039019e0ecc1da81c906ee04d447d821111d6372440e8e49092602ac3eb816b0096121c25c8ba701b20d3c1588bb2839304d409c84351ca600ec1c2870b076a34cc03f803909ca23ec108823711d620740f680ab0a6614bc3eb8f2902d61a0433e8ba701b2031447985fd094e45a413e88c0827300e4067803b1a7e2e9c00781352192090c09c856b046e23ac1da8f75035714bc406870b070904e669f8ba7001e04d447d803b00fe139409c83b5085610844318398827334fc5d3800f066e04d486488db007601fc09c88fb074e3cf458080390156036469983af04be0e0c3ae842f0a1904d601c8bbe82070e4c84740ab94ee32ba01cc003086a02ac0d581031b8204d45dc803917d236fc807917517c2114c5d08cc901fa0f1c3a985f91ce104d605581031b82072409a9175207a049c580862b06d22e7c5f2841317960b442fb833f14aa05dc5294369839202ac0818dc1207a45d407e83f3087e215c3778d5e839332fc0554103815608fc88080ab1b7e403c09a917503b203f40818bc907e61ce45ea410399922e840e48be68157040c5e88bd301562e9c2358bc90aa2146a055c103174e06ac81e8bb7078e34f409680ab1735040e5d3800f047e03640818993216a45d481e8d39209639fc4494103807634f479e813917362c045ea8ba701b208fc5e480c505a20cf411788d3020622fa0d5c23f0326000c39381aa866f34fc3968ba70762003a0d5c1ab047e43840c981f7066e1cdc5d341ab866e2e9c1b48d3d025a06ac5cd43698006064c11f9092866f000c0c98cbe866b077c0f08c5c865b077c0f08c8c865304dc19642f585ea0aba171c5fd134e268c17189ac864307848df424b85820d1c4f741c389aa45b202ac0271bb21af435c8da51b0e092c4ad8054837f070c0df4115822a047c603431b809e032445a419f9f62067a178c2431f3615ac11b84e109be16fc25c853285b70e5c7d3814b003a023c07d832f23ad01261d0800f0092128216bc2db177e0b5c00742ed90e61b3c3e542db81fa34f407fc10701fe2e1a16bc01b01b2073400d8ba708be031416b884917450b5e0a38518839b158c26c88ed1a3a07341ff83fd05523ad45668f328553347426c87070ac6000c47c87cb1202141a0e6c003171e073400d8b971a3a30cc1f8856309b20aa45d342d39a92393a154d0a10c620a1c5e8845920921ad435d87290dbe2e6c0a38f1b08990a1e4358bd0839b305c68e84d90e0e158c00d80030f921e942438e33039a022c077828710e61f2c67b861b0a5a087c01e8b4e850f158c496837b1b5507362b181cd159a24b20e6c0170ac6136460b8d1d0a8e0e1207ac02d1055006e00d8fa70296007404781cd01ea03ec094869c839b2ffc00d814b1cd23e9c00b81cd050e0aa4568808f05060e5c20185a904660e1410282d3019d0aa673481d90296023c7d3804d003a2ffc2b882a9179242ac11e4233872e39a42a341cd8ac6136468e88f90806366a00dc01b039a006c5ff8233050e07645e482a9076a11445eb85f91f821d143a78bd50c663b42154c5710a6e2f5c22985f91f821d143a782a9178e0cfc33942a98c6619c45df401b97fe08cc7c98563205a0aa400d8bc885532b8456e82a388ba0a8a00dcbff1f26158c1438a9f0ae2098423e83830466063c16b83ff07fa3ccc1c280170036022c57382a91c950b5e8538430855305142c2861f05b610e4218816902ce0fc4154840f0e050aa63b1845d1749063e1e583c9025e3b5c0c78ae6846708cc16b82a905da2f0c5e385631f250b5e119840905ae0bb45e381cd839a3472176c70717a90b5e11982a98a222ffc8168bd7177e0aa4319824304260d642b8826d03f20b242e58a2e85531e445eb8bbf0a82172c3198571157108ce1198bff050e40b40838bd51d662ecc3c882a905a72f542a28e7717ad0aa61198bff055211745eb42a997aa2f5c151c633040f14dc103428780062e3a119c5631a3a3e4c0e6cc330ac62ffc72981cc84370aa40258aba840f217442283af10d901260318048838b15ac135418183c232e2085c2d1021505ee01480c70f1902de1bb804b003e00f402780b72012035416381c0816f0ddc01e8dc11f36394c02780b7075e15ac0bd83b902fa06140c1842501d23524203417d803e28941b481fb1a1e0c047ed40b786ee007c6e08791007a3e6c7468e53009e0ed47c98e491a92124c25c90a10a66136411b8fcd016e299c5129157204502de6e080b7197105ee1bb83c5003e0e6401e83b504c215ac6f58145029605ec0be80fd030a289457d8fce82fb02543ee86c119fa3c120bdc4df15ca2fbc3ca80b7809600fc00f801d1b821e4401e838309be394c25c84e1072e3e6c0638029047e078402c86ab0d8602dc6c283c5092605ec1da82611bd60abc0a58a25030a03f43ee809517e505ee1e2801f003a37047cd8e8d09c213641cb8e53009e0ebc299808723ae3f340bd89d1144a07ea0bdc17b01fa1f74533809517f502de1bb83c3112101e609b847d0aee29f457e835d07fe0264587405f9cd2017c03c8cae816345f404791530301026609b868f030a26f48268d6c80f311f48348137181e30ec3b4814502fa02c4596405f88fa3e4c29b8e692192415c129825f205a0234047801702a22b4c03c8099026e082c1c880b700be) (ReplayFast.packedGroup 6 0x29c5d3838304023e6c74683091cd2041c7c9847d014a00940068bd708ba02ec1128099026e456c0e8894c814f07f41008309005a0564089807b01b21aec36f8d811736117c06280a702ca08a60988e7e840310d42b38309005a10d47c98ba7022601ec35a8cfd01b211ec012801b001a0b5c22f80c503b3188475d41b38296080209cc3fb173502960fe80a5003610d45e98bd50a7e04e45d380d908be210a09cc435027239a45cd83fb1f26006c5e980a517aa134c18481fd0a7e0f140128079005a041c73688e3179236a435c82eb0b6904e6184832f014b0f140128309014a2e9c0d98ac71692117c0ec8823101a0364089813883b307645d341b3845206cc05280d9174e0c2400d8ad715b20b54411880d08be0a1e089888283670294184802503660a4c14f81fb0aa22c2c4178d9483670c240528ba7078a0a1c0d942d79b462e6a143c22915a210ea0d9c10703662e6a114c0a5174e0c241e28286814b10d405281fd804a2efa052cdc10612029456f8ae11f9e0a640fe8e6908fa208c5d2876b165907f6184875f17c9029600d8857076e3e6c746908503fa0ed4228801b0b96029455c8a990be2298c224817112fd07f622e85cb061207f43af8bd083fb0edc7cd8e8d210a0c24734847d040e2a4c224876917350766012886b178507362aa910683930cc40788156835716148e54139818a220a09ac56b0239009600d8bd3004a03445e840bd890e0ed2012c00d171e06ac11b8139026a072426a825904a641841158537039a00945eb89fd0be2357c3a887490645009629b8d6320ca421456984390862104400b802501fa0fc405e808b1b520c540a28763122d07360d582370272006c09a857504b2094c8c5882108fa41841c180d903222f5c21489fc839306ac09a8253046e04e45f585cb102604d40d582370272006c830825304b22fac22e85cb0392462c41041c99436419432641ab826a06ac5d3800f0ad62f5409c8bd703562e9c3198139001e04d42b5902d011a005c2e58ad301b2031448d41ab811a005c21a81ab026a15ac09c902d08fa2b4c5558bd6835704d42b58bd48273432421a4135886a3e4c864801b001a047481681351a6a1c3483285d7210a1e44569826d0532005c24c90ad044d04d65eb81b517a904761da823f019e090c86482371b923dd404780170355046603382de81af08dc047856b1b8237f4178853080370e1c5d3800f003607340ec80d1801a154a00dc387174e003c06890c901a20e1c06b820f01b2006c1c38ba7001e07348c38bbd0c6615c406285410e5d035e1c38ba7001e03442b8801b01ae03441c38ba7001e15c400d81cd205a04648c386330a8228aa08cc387174e003c0688d1b0ae203fe174866281af2ef4570846081a32efc1c38ba7001e073406b81c9003600340688b89177a25045dd40d181ae0e1c5d3800f039a00342f586131cf612bc01e9087082e3b3408c83af01a23dbc59a8ed9212a03fc09d822903fa2a22068c0d7070e2e9c00781cd001a171c55f80d1101104661c38ba7001e12bc5df81cd039204d408e40d7870e2e9c007801b0ada11ec30c8955176617ac25784171331006e00d843501ae0734197402f8486186c1098df306b604e48ea401b886a006c2b68119032600345c681cd0c3600bc1098df306b647541218139986213740fc82c90e3d00be00681cd066e2e4a00dc00d171e035c00d8bd1005e2efc21a82d71d6500be21a80d71a360e1c243401b886a04e40ac843500362efc06b84871a35006e01780d7086a064c11f81cd03b22fac72882d700f61af46d2801b1cfa2e9a16bc11b05ae2e9a06bc43501ae07345ea40d781ae0cda068cba7177e13dc0688f65045104765d3850f0c46425408e40d7886a073408c8571219240b41c780d7199a18cc2a0916b1ac634d433440d7871e10d486481cd205a15c4006889511e21ccc01784350ae2090c0c9821304ce08ac44a90db219223c424e838f07660e1c78186f30dce3d7c0ea837706f63f5469680d703210e3e21a90c9039a0e1c5d38119179a2fac44a82130b9623c406280d911710e1e00d8434866f384c5df4119886a04642b881cd1a36006c5d38383066e40b42438387011a2f545eb838b8c6615041a08a6504a228aa1c3c017047e033c5d38ad117aa0da44378b9a86d33b647ae8f6f040a0e1219bc309039a0464864832f8ebe076208cc30900362e9c08c8bbf1d660c24017801b174e04645df807b0d7a1bac6d2833d032607347288c0504990c260068b8e85af073407e810702963e9c047917d003a447c07942b18c66117450f4229977e073409a84f705622e9c232839904520b5c2008486856307245f5800d12722e52114c83520961f420e4c55b0a8a2faa068c3431cfe03445f54135826a04e600d8ba6826b073409c8beb177e151409a80d1045104e60e68bbf00362e9c1a1845f0ab640b409c883114b104e6386836d061224f209acbbf02b20db4068c2191c262ef2055c5e11a4100e60a48155065e023a009c27d02b211ac06280d101b2231c36488c5075e1bac60288cc801b00340018bd2801b00e409c8d330392076409a88fb042202ac2fe8013174e00342788bba802704e40e481d9007234cc09a8211015617f447d803b00fe03f46df82b11776004c5d142b18e562eca0e4c435007207242b58bbe8393)))) (q (q (q (ReplayFast.packedGroup 6 0x1f6a012c159090e3374220811b004903ae01780ed1cd231ec7348063001a032422f80ea81db00bc031845d01d906ee06c88e881db003473480c701d7036440b40df8c66241c0648c768157012c0a9808a805f08fc067802f0116007400b83b50156037c317842b0709037e055802f011e022c1da801f002e007412184bb056619040108487070a421406a8397080a126c7e680df01e604a40bb8175088a124c2dd8ea7059a093c39840df805e022c1da80ab002e0acc12184bb090e0e14010801d011e03542028fcd210a012c03180eb0fce0d648c09009063a093c4e840d581f6019c8eb40ab804200bc045801d01be23c41da82b30c820ecc1cc8ed9080a0ddc2438dbf015603cc09481770c5602ec5b98eff1dba089c2d840ab805e022c1da8021003a037c76c84871b7e0e6447882b30fce0d6405585870f2603b2055c02f01160ed4010801d01be3b64243839905661f9c1ac91811b7e100c478804b00c6035414d80ab01db02ec610875f19b9037e1cb8491216e03ea017c0210566054c0a5802f01da06ec76c83b501be10b46c2806301b212444788243096e190400684e30b1a0794119825b863607660ec8913114e131c48741d983b2229426188a883b31314267891081bf3b640108b2901be36120ddc14b017903b6017814b02a6008403180d901da02f476c81d9037508ce43287fa83773b6401081bb0356173a0ecc01723ca0e120ddcf2d1db20084159808d0462093c1288227059a0c3c85640ed80c6052c0a9824304ce021c05e8243056619040108ed9076a12dc11881ab0b9e03b41a9865300c603640ec800c81db3b640d585cf23ca00e4081828d0e620b044e8402f82960ed4243842b005e00747bb803900c6090c0a58153076a121c215802f003a3ddc0338087007e3b641d9837900fe10a484282b30c82008400684e30b1e0abc1a98a6704d60c6c0ea8c21004e3af402c402f82960ed42438ed907660de4010802f01da1694011402f82a60acc010824302960ed42438ed90462023421583b306f20ddc21484bb210a1904017807f037602ec12888148377018c0068ccd022a0c6c0f1402fa10a0d4c7f3831705162742010c2b30ae2346c83881bb02a6052c010802f090e22541bb90b8840b101476a40218376052c68d85710042121c07f87070ae20acc0dd814b004240b41218205164e018c06c8153001a31ec6378c7918be08cc13e85410c660d1c527423398be031c77942059a3606ec0a2845100c608cc0898204846706ec7948d1b029600842438571047e033c3838f2d205a308457d8c15183e0da41c5907c840b003467a89870019026e25e84c91221008686481bb02960acc83885710e0e090c11f80cf097608141bb80210006050c78883970a8d008686481bb02a615c438382b30486008404d8ae709260f346a4834f055e173410e8608840b06ec7948707048612ec001823f019e43240a5857100c617ac3e982330032007407280ef070a02345b884f9040a37e42e08997124d08ce0dd82b31e521c1c12184bb000608fc06790c90296346c2b88233070a050c00b8f11011a0e5c7c28507049e1a144e842338fa6000c12e820483770acc68d8571047e022c00e80171e7606ec01c80f301f6033c1198bff14e908ce2028401072e16a4243817704660e1479a8d6f01762dca0ddc2130116012c1598d1b0ae2090c01781bb04f2096c7f38d6105ae121a13cc5711f16092485c425b856615c4045804b005e084c68d825b0a16137416d848684b70acc2b8808b009600bc68d806304260074121825b04da3eb416a41bb856615c4045804b005e084c00e87070486023c031829b04f22dcc0dd81f904da096e17c825a837717042c6902d003e005c16b865316d60c140dd42d785b62d4a13cc29b0ae2022c109801d0486018c87d82f70cc607e2017c70700c600bc13c91d50c360d6c6fc81e485ab460424342b3846a0554047425d95d2050c2e087cc84af0ed412b825d20320232041c07f133e020a0e2c23703890a86047824f05990a461ec889e848f34cc8638fe1075e38fc46d82290ac108c61218d6109c6163c2ce8e6e84531ef43d882470f4d080e08c83148403203c06c41fd83c22ff20f1c0631ded076618d87a883a3031c0064139804e3c3402c4125842237d2069c47d01b228048dc880d05420a4c06940f585663982021c4a30dda219a005c0271c62378400580430082078c7d082310405034648484c3121902ee7468a66816326f439740a5841e0a443a5916a804b0514092401b8fc6178c046400d861242c4184800d01a200b400d84d5004a2f0c05286a9017602c45db40bb804a13b45e140b185e6361200dc00d0612006c3af8be0814f42b409886111eba026c794862e801b029c21a8309004a006c00680bb03a22e9c7c981fd0162051409c8ba117ce01e407a8cc882730c24083802d00f61ad467e81391afa2e8c1cf822f0d4102c67c9847d011e45f405890c31bee04dc32341d1861236045cd40bb861200b421a8025003639a45d380d9022607445e2807b1ace02ea0e8c309086a39a45d3811301b2029c01680a5004a006c006807b0d7a1aa40e88bc708be03140ec8cb9234244ec6848cae83b311ec0ec41d1861200b421a8e69174e044c03d86bb0dbe036405dc45f018a1ee40b287a308f608a2053c4350036) (ReplayFast.packedGroup 6 0x122c22e845701aa195a053c0130126052c04380151081024e04381311c71021e009801080af15342a086d280a7005400983aa805f005400984a10a4e02a42be402588be114c24f4015847e004c0678053002215a411b8f75005e005424280631b9223ac72980571e520554049802480a7004c0438015047e033c03180d901b6029c2b780ff00a60eb4215824918861a1c3b2840c814f3cb400980db014e11cc2c04053802642e434380870ade03fc00180db00c600340628271005209f40c481df00a6065a062c0130d0e036c06280a70802103407b84d7088d036e00980150a49029e00a80130a4a10041cc84df00c6005400980d9047e033c2b482371eea10ec017903b000e021c228800d018a036c1eb918d014e3d7411386870daa38247fe86150d7622ec36f816506760bbc13290111155036e009903b07e90356031800d0192061c06c82868143032438e40938c7e0b2427f408780260054031800d0a4a032422f893e802b004c0a5836511d60044095801480af01348d9402f85320a940a98b54804b39345aa402180860c0a00ec08b011e005c12980808027018c0068021004a43242b983b5090200746e4803f046e08fc0678f75034e02ac121834f056607141a3802f00ae327466c875f00260e7460e405780c600340108025219215cc1da8481003a372401f8237047e033c7ba81a70156090c1a781c5005e03240ea802900b21aac3728e051d7e015c6058c9b04c6395c64b405780c6219c006402f98ee015c62f401d804a15cc1da84810042018c00680a1007e007407e8d3d010e00bc06a809318ee300462f802710b5024e01080252192028401f801d01fa34f4043802f01aa036c03180930236336c3ff8c9a81b7307408d8cd881ab02ac121823f019e0acc1578025219215cc1da848101fa34f47f38b70810f00948648573076a120400e80fd1a7a2c9c57d811b16c50076031800d018e090c05580250ae608fc06783b50976035406d80a10566037c1ad8269010e00742e082c905e90076050801d004a15cc06a80df06b609a404380e9076a120403180ab048612ec06d863f01ce0392074c21d066617a407d40e7804a028400e85730706432441482ff01f6100c7f5853c81cb00942b980d5076a120403180ab048612ec07380da81bf00942b983b50902018c0558243004208fc06784bb01aa34cc06d863f014200e406f808f04d20cec1a786910b1a163c271839901d205b444384c31115037e0128573076a120400e90c9010e050c07940db80c609b434882c303b10356050803f048600942b983b5090208fc06790c901560084159806301aa023c06d80df04d6075407282af03ca0b2407582631a7a07b407486970732179c10e40eb801a04e4049c00d183a024c60540e580c60a6c69b820b03f1037e25d835b0d222d840ec40db80c60b0c31f826a81ab090c25d80250ae60ed42408063049e03643d387bd098a1eea050c0250ae60ed424090c90042036c031808d014200e406a88fb0c52037c128824f01b207445b8814310f62224446887510fa0c7c15b82e70e1e418a06fc8fb011a022c12184bb004a15cc1da8481047e033c86480ab00420acc0f5829b0b8234dc574823104aa0e64074892681ab028412180250ae60ed424090c90042018c06f80d903a2035206fc08b1a7a00ec07480e500463ce41cc40d5844e2dc40a18876814302340458243097600942b983b509020e0c86480ab00420acc03180a101d203640e88399035608c44288fe723ca02f41278761032102f606f80d5114a132c48440a1804a090c25d8573076a120403180bd01421a1406c81d103b10286012835b011615cc1da8481047e033c05582b3048637e415780a1015610140e4821d062e0afc34b40a180c600840128573076a12040e880d9017a3f8c1ad826d048612ec864839923ca21441c2801901f20bec05088751112132c44240a180c6036400680c70142037e48788a70982242a050c0d51196028447740d5897a131445140bd804a0d6c046808b0ae60ed42408383219202ac01080630c7e093c05e831303920e64866860d0d0a185c271859b079a0642060c88110fe0f6c44540bd811602ac01082b30486018c15d823103f20e6401e81a101de008a030cb67055d00be03181d0804b009411b808f029615ac09a80bc804b03ac01782b30c82008401280d50b06163431280df0706018c00680610181037e0a5808f04b2170457840d58156090c017826105660abc1c1802501d619040108063001a117403080c102960d7c047825301be0ebc06a91810c562bc48428a03140a0f7445640d58566018c00680210c8200bc075802507060184060814b1f4e007422e835f01be035420283af011e094c00b82bd02ea03cc3f390fd1f9a0dfa06fc14b0366060c31589bd1049030622e848718f218cc06085cb23dd0306060845d0c662a5406f879b07ba1e2c63a406188ba018c00681590192121c2e591ef0c66336c42c8cde804b03ac017802100c60034012806102b2032422f84871842098c47d80d90c56333401c890511aa34cc40e825f094d01866108dbf18f500960758ce307060acc3208063001a0094031800d004e00bc12184bb01d6098429b80ab00420acc5b98cdd19c231ec157900b1f4e0d7c666801d002e007c0d981292302018409083af137a)) (q (ReplayFast.packedGroup 6 0x1b143ee80a3078a09ec0b1840d0ede1a1c1ac81371ada0c5c3c283aa80430074000876b11d5007600984550017007400580d7002601c4041801d0016035c0ad902d00ae00840238013000201cc492805f19b9011e11f80cf04860384753853b09a611440008073002618cc41e804707e61c543a687450e7a005c35490670e221e7424e8b36808f004c0008073107a018c0068027008e36bc4228c9b198e0ebc7f34083803a002c06b8021076a056c041902d05463372041c00100e6004c41e805f80c6003400989ab078e3ea406384691899008600e800b01ae0004039801300c600344a18c4b1356336a00ec01d001611f47c9815b01ae015c26a85370002004c67185cb08ba041c0b08ccb026e02644b0401d80ae134c0058f930a6e056c00e800100c600340138013004236a42fb86f51899008608f8000803b004c00580e1023211f406b815b205a08fc0678243000201cc02f82b116e633341948ea68017015c0108013001630bc00e800100c60034013808307f60e7c63a81b9088614e4023814d18de070c62f8c7b041615cc3c740838026432404185d715a60a6400b8498810740b404187e918f5020e63d85390b9618cc55c8077875e2a02017c7e3002e08d4031837f070a0ebc0178c31035e350a010c00b003a31e2005c01d0002015c031800d004e08fc0108b6d09aa2da403b86bd0d721a946c3800a8043018c00680c90486144425d800100ae009c009802100ee1ffc35e86b9186e1aa46c38f0b1bc2127426084cd1b0a079c3dd402180ae134c031800d0002009c010407d80c60034735800080af015c2c0801d81ae007202bccdf0b02015c0008063001a01f463b80e102b63a34670845d0c66081c7c98cd90103043c4d5407d80ae01866c0800080af004c624404387e60fec2334021820203d200ec56b010500060108001003a372400b80d7026a0202010c01d0e0e008460e401d804200040098043000601f402b80e10266056c08c8cc90c5601841af808701260af43fe817502ce00741da409380ae01841af80010086056c09988fb0126095c46d881d0599024e0308057008600041af815b026623ec69e8d3311b620740b582a0810f3324091810918a9018602b80e1047e033c02180030042090c03082ad1d4d015e03e8057008501f60008043000600840098063001a43247d889a51992031c03e8c5919120574679407d8042010c00089a511f6000c7d88cc900c6036400680c72192004c03e8c5b191612cc656407d96023324816845d0c66241c46c8103123224741a082eb11be2344195836a808700840218c1c809708e4495896f12d5010e0008d1b008611f42b88c1f2192018c0068c01019240b461086330a8202c48b54043983e00042b88063001a010c5ff902d184218cc052854122d6302c69a869e8087306c0098bf300c600340af8c0080430004010815b0096172c06b8043183e0004010815b0096153406b804301c2190403e847d08a2134c1cf86330126306c2fa866f0efe3d643d090650f3d01f622e885d0c66307a025c00100423084021c4e501c208fc067824311f62694099815b007634f469988db103a012c0218253049e09441da8175059a3a9c2c1858f09262c4a021c15b11f6038411f80cf0486018c006808f02d205ac0b383b504ae14dc1668ea700862d12025c15b0266269431580e1047e033c121807d011a023c025816902d6059c12b82cd1d4e164424989e880fb094c12880ba80e316342c78591080e469a017c01300f90086010802f010e024a017c01300422fcc000802f010601c40108063001a308486480b91835024e0098bf2810f051c60040838486004c11b849480e300840098c1f073e30041b98bf2805f00bc000856b0ae640b40108063183e00343198c0108ba172c06491ef075e06ea017c0010ae63084010c001005e23ec038801d010615ac2b984e5002634cc108825f192e2c0409f80870a1a008414240878bc2109c31381ab073101c647d8071033e325a038c4e51a7a0b841da8013010e04fa017c00109ca01c41da8057005e005c03f8087884210ac1cc88fb023a218a017c063001a0234115802f224502060098125010101f6046826b011e012c4b440718a6e018c021800c80af004c40f40158d7e1a8c08586b280030fd447d801507ea015c00980630076377c809868700e21f9400a83f500ae00ec6ef90130d0e01c4031800d1a7a03f440e800107e617f426a82d10dae1d6c3a384ef1ece1062000c2b5016a1e1c00040718026018c006848f0b5e0c2c2a7405791f616040098d3304221a1c292845521be1032029c01308a900be37986e710cd008614c8f08802b000c1fa4013802a39a40098015029623ac0084015802a004c017868700c60034292805307ea0d040388ffc802b004c0178687002a018c00680031b7e34cc1068f2d103a18ac24480dd00ae152c52480b500fa008202bc57d0b5e153c2fc88e4805f00bc02b8dc9025a0844810405780ae004c1fa402f802600bc7d8801080af015c2c58057010e024c0098007002a08fc0678063001a17742b2918d0041024e02b801300c60054003800d01860eac6cf86bd0d76160435486eb0dbe219c33081f10819021e02b8013000e00541d48580804312842a6802080af01cc017c0150026021c09880930296029c2ba802f00ae) (ReplayFast.packedGroup 6 0x7743f140738002086a02bc2af009a45f40e98adb0bc5007e00080591b0a00f400e8701001a0a6414b8d791576007c7ed862d057a015a02cc0011b0a1c041a28d471af200bc1b08701001a015e0638058807f0004017801d157500be02681c7011900760008701001a00bc02b801d07620ed4729826100fa07540fb87df06c207ec6c289030582052c0c280fd1046352472783990a42023401f807280fb0004017801d076a09843e4805700fa00f46c280831f9e021c7218e9f044a387c15c8ecf1f4e459c0c287950281020e000807d003a370401787910e0200340418b4c810f01f401e801d1b8200bc3c88d85076a09843e48f9b1f9e0a041aa81c11fb606cc8af818d0116023408c81670f2a148418b85970d59020e0f083ea80fb00740178dc100ae1c041c187c900fa00043e48f9b001a41644de870d20ca060c0a58119071a088c4ff407d80020182038c0011075018e6fe8283011d0076000802f07061f246c880570e02003406c80c700c61e442eb82951d1a088c00e40638e02003401780c701b20e0c02c40618446202202cc7bf0f720f7c3db4057805e00ec1da8fe11a7a098402b8059084a3cf44118deb055a0a9c0ab4059800234f40178d911a66015c8258fe1076a42141d28e530e0200346b887f30636000465c800d19ba114c0f083eb06c21ee202bc0011a7a03f47f083c5005e36441da9085074a000c380800d2202049c69f8a7b0c522c044b98e4f073237ac2908169011a1fcc01f8ccd030200a4063817b00b209ec35587030d86114c50b8c56805f0004380800d005e000c37d8fe11a7a394c1d7842b00ae44040938dc102ea1e4402a84b900c1015e380802f0df63f8469e8e5308560ebc00680d91c9212e402b81d500bd015e38080d91fc200347a18d470e02003437d83af01b20182017c001005e03f4380800d00c611f40bb8f9b1b8205ac746808b002e007c01f8381070a0ebc84280571a92392485088cf05b6299c0a08cb900e235040ea8073950e02da038c38d0019018e000802f0e02018c2158421085a36141be8d1d04460ebc0fb807280c7000424385670e020364006806303ee36146a38e4907a60182031c02f0286226424385670e02018c82c868500e20bf40de80738002036400681d109ce0c8444b40718002050c47e9059090e1a1438080d9001a0c54111803d1a82125c02f40638e02036401784870ace050c44c80631c92394c23c4063800236141c18223032100be0008701001a00bc240856708f6018c6c2838501b2005c0fb8e53011a022c038822300be1f142e28529097221545b883990b3a15fc1ab80f10db60c62031c02f09021c0406c806309be159c0068e53097201cc6a3806080e7120406c856700be0032031c399005e159c23d84810e02018a038c00105d9018e72983b9001a036472483cd097216b4030c0c700c2243c48984bf1215018604d80d0805f00bc1d7838106fa005c0468521073210746a484871f4e393a017c001005e36141c28383002e1f8c746806101a60aa411180630b0e173c0c84063a1424704832819080c300043f18e8d01160e0c2438fa702e205bc08c80552142136411187c50e12064405f831280ab137c14740538b2a1384850402f805e16342cc85950f2a3522017c0570e0201542438001210a014c406827304ea0a4c14e836f1d1a0a7c0fd8a8f005d014e00087df00a501560008057119e1c0423e83b31f36394c724849306f2421474690a105b6018402a80011f3604647298fcf0532018c112828106960c5a031c001053204640df801f011605c405d831919722494666824b123d018600082230f8a205449240579a3a136420e854680ab0a4c0fd913280a717144e8402f80023f3411183170e6100860008334803b22cc45e843d1161004e000822280171da40a28de30116023c006803f04560152000c00b0002429400583c70002004c0838e88801700840058d1b003a15c4031847d01fe0e0c121870709760364864902d000201cc009800d018e014c215842d027600bc10990f10232099c47888f511e6011c12d82550361014e031800d018e0084005801d1a3611f4121870709760364864902d0002004c083857100a6221c444888f0a2631e200ec00100e6004c00e813d18ea014e0008013020e018c00680c303c5007602b80950042002c68d801d06b2004c0708119042615c486080630486014c0fc82bb062605ac045803f02b634d416381d50e0e40b41c18001020e003401380c700b21aac35786c30e761f741e288f510f2018c00680c708920fb466e40578026311a00ec00b00421c1c0ad902d00260e0c12184bb00c60004083857100e600340a0801d00ae012c4de8d3511e2017e06380bc80af002c010805302b61c1c0098ccd1956315c8ee8cf0803b004c000807302820084005815b020e346c031800d0bc23a4c8328d6f070a005c045816f0039014e010800b02b608fc06785710bd6198c83580210016346c2b880ff095e17ac1078c3104863fa47f3848709263a9a023c64908d90086010840d00161c1c22380630712014c0008013020e002c383801123ba01f43438525026e084c49940219b66002a00ec0c70181002e010801d001601842924021803a002c04a802100c6003406380010026041c223801107f6015c0138e6d11c61af435c82cf0d52))) (q (q (ReplayFast.packedGroup 6 0x408240c18002066205fc001181d02f60008f52817700040ff40b9800218f205bc0010e4102d6000871a8163000484a40ab80021c9a054c0011bed029e0008dbc814b000468940a3800232ba04fc0011971026e0008f448133000471f40938002412a047c0011695021e000857a810700042bc4081800208f203fc00106cd01de000836c80e7000411240718002087a031c0010441017e00083ce80b300040fa402b800207ea010c00103e5007e00081f6803b0074407807f0002007c00e80211a7a03f469f8dbf14f6203c006802b195e32cc2fe865b000230ea015c80f03c2003200fc001002e00ac1bb8383101e00846998e3f0006003402c801f03c201f202cc001002e00ac1bb801d004234fc53d8d3d0006203c006848102ea05dc031862b018e091a015c001003a008469f8dbf1a7a000c1d883b3218e12040b582d31bd615da010c80f001a00ac038801d101e01fa00ec083101e0034015802100be007400b83770706020400f40218002007400b808306ee203c0068d331c7e0e0c00f81e100ed007604183af0042000400e880f001a020c00b84af070612c41bb808100b201cc6358545191101ce00080590aa214e46364059800201640f08c6480b326ec4e083dd07b6229c47f89dc8043203c006802b1802000400b801d1a6606dc4078e3f207a34f40418e530e160e0c1d784af09620ddc1bd80d90042014c29981cf0476008c72c842d15a6412c05d88b5048d008e24385df027e1f4c0118df90d2e3f1c7044023800237ec1b382931c11008672985c300c61a0433e89930c720b3409f80ab164a0aba00ec0010106005c1bb880f001a00840fb807300060e0c00f83af18ee00040fb800d00420364632801d0aa227041ee88a6803f23dc2d588ff003e008c02c89b88107203c006802b010600ec60040838002203c006802b002e020c0fb81af1a663002041c001002e0dfc2db83b10766203c0068087095e020c0398d330e5a40f40db808f054e2c7c5988b2f1bf62c8c0a481e105c5023e1d880730e5a023c1cc866d002e021c1d8837f0b6e12bc039872d09520dc4271408f8766005c04383b106fe16dc0398d3d207a1cb425482611d8604fa043c37f101e00340158c010762005c2db83b309e60e6420e83b90006354420380011a7a34cc001911081071a24214879280e7203c0068c01005701cc015804f03c201fe1c1801700fe0ddc04087ef0fda0f641ee83db0fe21e9c3fc848113790206000802f1c7e35541b0819080ff00043f58e3f100d00ae0398017093a01fc2578dd900561ae203fc07f18ed00ae0158c5e80ff01cc6ec86bd0d52260400b407380e601dc00080171b8223e465c807d004e12742a6895680fb000465a407780023192039c00118ca01cc000807717fe32d203bc079002e23c40008063197218cc22e85cb22d601dc0b94079800232da039c001196e00042728027002e127426980731f2601e47348537195e13ac3ad8e1700f6043461d40738002005c24e807309020ed429b8cb30002009c8058caf06ba06cc0408c3a80e700042728cb90aee018c03087110ea214ec231915080c30004659405f800207f202cc3dd137d0076063889c802f000400b805f1c760ebc00e8059007a3614030870113a200bc1b089d11b0a0edc3718695097a43fa030d0591a8e020a02fc001002e017c24080730e0207dc00e805900c2003202fc00100e61c040fb801d00b200344e889bd00bd01ce000870103ee007402c8017075e0df403990851f2101ce00083af03ee01643468f9080c3036402f4059a2c612ec026808c807f00040019100803700045a640178002005c5a680010e02005c3ef85c1003a0ed454f800d03c21fd200bc001003a0ed400d87010ada40b400b805900e6184c01e8a9f001a07843fa8a23005e00fc1a3817d1f3a140c10c81490f310166000856d153e00340fb81e10fea416484289bd013d005e000801d076a006c2b6902d1972005c000801b003a0ed454f82611b0a063c2b68613007a1c0402c80830b7a01840d28503009a1fcc195817c80c3000403e4059800200741da801b00e615b4309803d0e02288c017803f068e05f47ce85030fe5005e380801700af0004196800c802f0e0c000870103ee0ed400d856d003a2a7c00b90850fe9005e00081f7070a005c55d82970bae23da00fc01f1141008e1f383e1136d007e148889c803700041d88701003600741da8577003e005c01d83790fc6022c55d822315c6194434786830046416402c40238292015a00fc001003a01cc380801b076a15dc1c28d79003e08846998023052a052440480578002088400690590d1e1a0c1c689fe80473e3c404401f8002007403983851af2006c00f808b011a2aec0e5829700463e3c56d807f00c1007e000801d00360ed42bb8701001a013402b829506ae08f4047801f010e088c02c880b1e0d021e0008d3d220204b410a4059a19a080a02bc00100e60ed42bb82611f1e0abc00f832b0125007e0008a7d0b661cfa00dc001003a0ed42bb8261007a361402c801f00e6015c7c78083010e006c0268d0f055e0c041878093a23a1a6419c808e810f16f41dd86210139020e00081c11fb6062c55d405780020a5c1408fdb1575007e00080591b0a00f400e83b5153e098400f807300ae01fc112807d909a343c55d405780ae) (ReplayFast.packedGroup 6 0x1024000801f02b2002400780330c8a00ec06480510f821ef401f86910d021efc3e185a30bb217fc3ba877b099e14543d387ab058200aa01fc159001e0144050403b803e00240118687067a0242019c01f02b200240118687067a01dc048403180d2175a00fc009000600040198ecd017a12942558edd0d0e001c0188041003e00fc23f88f1136200ec2c9812e803f3b3400180010082007c02280371b560dfc7b780710a15010614d82ab00b22eaa019c00300820eb401940418062010c3438001095e0ddc25584a51dba14941d6803b800e008c23f803b00820cfc029827d148a290c5258a4d009a05e41f4804680a701041168e4b0b961db4530404d948625e4527403f807e008a021c0030d0e001c01185c120b200cc2578d5511e211fc01fc657060615140ed89828067000428380bd00863612018c3b5058a1a1c0018007000200c44aa803f0066141c05e804380ae3dba019c007007e0f1424e84af094a00cc1ff875901fa008c292840d217a067404a845480670f2c4aa80331ed900fe4aa843121d610cc1ff84ab00670a4c2ea80648003000430c803300060b14018c0310d0d00ce1da80018c32107c2168001199a00ec7c9839909f201dc27e8033235e174c2f282e48077000c018c03b0091000620f8d1d085a187c30c80311f260e6427c807709fa00cc2e085d3052e0a540a48d2f000100c63078619083e347431d842d0852187c00186870bd60a340388031064e010416e403180461a1c19f8031023e24c201dc5ed023e01d2019c61f0c321f2c816803b007e10b42178033008601a401581bd1b261942021c03b009a023201fc03b009a18643e5861f008600fc046806900a500fe816803f0065014e85f802b838e00aa026c04d008a3e7468782bb0055010e7c9868700a60b9414482bb00d2343c046403b8c321f2c81685090c3e00ec7c98687051a010c17280539ab23b044ec40439f261a1c011812b085a10bc8a3803310c2007c0f08098807718643e5902d0076010c0598033013e06a40f08053085e0262029c619199a014c04b82e480a71864666809f1ab23b0404281150481010e30c803f8012122a01dc01f008a01fa019c0b3076a0122018c68700460cfc1ca866a804b00cc6ef401586560d8c75340118012016c008803f060600c402184ed0045004601d805b0012008c00a80111a7e411c32b868703d23cf4617401580b6002400a8d3f0a490056004804300a6016c00a849f004a146c05640158086002453d86870c52019c322801504c202ea033c0531b42152c241808715450056004917501fa36fc021805314f61a1c00a8fcf053218a4729835100ce059c0ba82cb09d1019e7e78dbf14f61a1c01c8d33007601f403381af21120e02033c06708ce00a416880c71135019e02984530a35010e02d800900462de43598565007629ec6df8d3f007e010c343848f0a9e0b4404a914301c61b4436986c51f9e09dc047807c80b70024007815900a20024007806700b6007c014883280b7003c01480c3004602ac343801b00b502ae8238a690a9e16e424740678012019c007801f004607840ac80511065019e004800f015600a4029800f0046016c3438217208e29a408b86f70d561ac43be86c31b4a093419d8d0b1abe12742f88fe100ce0f148cf405b867a016a056d03d0d0d02ae064800e8123003c0ac8051138501f603e809280cf0c547ce80670121028e0d7801280ff00bc069407980fe0b644f74019808a022c0a591290bae01bc04983af003200d45f68071050a01e204cc99107ca2622040c00f0bf501a614b82950101013e022808c8057013c0154021809e008200fc04f003d0036034800c80ab01540064093a2e60032037c06f0019023e066800c80fb07bc006407b8196003201bc037001900ce019800c806b00d40064045808a0032013c04f004d01e618a8730808f17c40234005800a058a03ac1ad004500e601c8b0080d73b1401140638836008a030ce730ce9017e0a8817e80af441420b4055808a01aa029c0af0045010632280b88053078401140278052002403d86b91b0e181437b83c50bd602da011c00900bd007668e80d2803714dc06880ba802f08742f384050731002600b8009004e394c385880f1a66026469e8003003a056400680c9003602ac03180d9025a0c4402a80411e56076200dc01d002e00246998d3d0006006c0ac903d036e028c029862900820ed401184870d021dcc2864053803a203c00680c9004e002469e8d33003605644c980d911b6027c04980b10b962372011c01d02b200241da8017004e19b41bb903d000612a42588e530e160e0c69e90a100a614cc11d80228083002400e8159004e19b46998d3d00360ebc2b383a511b6027c04987f2804f0024001801b003a0564407800d019201f403c845f0a72080440d4009801202fc00dc01d101e056406c880f001a00740648017003635543d987bf015a0ddc3dd87b509860f9440d401b901e003400e80c903c21e9a004c80f001a00747a080570226035c0f080cf03ae005c25784a90962064c013849d00c201f4047801b1d7e392c03a800900820e6435e86b90d76134435486c50dbe356c6ed8dcd04de13ba02bc0d7101e015a06bc01d101e00348178d9f00390006000821481ab000408840af800202ba069c0011575034600085d0818b)) (q (ReplayFast.packedGroup 5 0x1e0400a90408017082400586be801b001c002838507960f240008009008a36ac05d864515a60034734808b011a0a0c0a7809d169e14b41d68e08801b191402280c1036a3f2c8308088800b003400380010012006c1bb80051aa201b41e8801701060314007864515a5005e000806d000e01147298e690116436c0a78e82801f1914060863b0c662ae454d83db1521003600380010012006c012837f0702015400683c9001e028c503400f800e01ec00480450002021c04180611ca602740d180a4800f002400740018012001c001801f0002031c2928113004d00060038003003e000400480870c3211fc85e80c7020e009a003c009008a001c00085630182021c03080230006007c00082610a6e0eb422a8107002e12bc8438e7b166a07a4343401780461034031819b0ed21af40a28da51d560222003c0450002158c003800f009e1f8c0698021014e474c1d7912900dd001e01580070e6a003e0078524800f00042b18077000e008c0078657016a0124245822f0c661174519906114bd001e03b8401008a000c0008563009e001c1028017073200743f1803900d213dc27a802f225200643f98093199a00d4142807880570114010c0010ac6035200fc00907e9001e018804e800300240008023000e007c010802b0092149c2a28032805700041708195000e007c010802d004600ac32b800f0686044c0618cf50d761b7c7ee402b804600040108549005600cc007402b804200ac8d280008067008c11780071002206440880690136086485d8667060500b601185ed0cd617ec0408549045e030c40c87bd00d2026c85d4021803e001c00082e1032a00848d2802c8043007c00380230042012476285268043001c00f8021229a000409b862306aa175c0258e69020d00b601185ed0cd6017413840218066000409b801f000e008c17081950c4600b48e089710a0e0864478849d14ce00840244033803e001c816402d8002007c0038623210a299c024806b0a4d00862f6852706ea07840168b42803f001c0008623003e00841928d6d15fa11fc82683ff0d36017c32140218076008400082e1032a17ec01691a500660c0a010c01f0002003c00380c900a2008410c87a88077007c0038001167200ec010c023001e0244064805104521ef412287ab00d2071c010403b80022ce4015c02b060500ce0038657004608bc26b8e8b0de61b9c24e8ac4803f00041ae801f00564694181402b800e195c7098022803f00041ae82e1032a003c1a68645000e188c2728409019201443e087bd06921dd43bd801f23a6167c3d183070f51007e34886810f7e1f0c26785150f4e029c3d5400189ca) (ReplayFast.packedGroup 3 0x90002000c1fa400180021d7c1f7400380060042000c009000e001402880c70f5200140058007018e00040288409001a003c0c9807305c20c4418382fd061a1f043d887af0f5a169c2ed827f0d4e1de430186450cca122c3dc400f8002004a006c00b0002004c00380050016031c028800d0f4e1e8c2cf87250002008c01e81af070a1bdc35586b10d6e369400781130cb208240e6843b0189003e0028dd90bf5003601480048017000400840079a7e008c00483f51d8e001601b80451b56001c01280010012008c00d8005070a0f2c0068087010611fc0308e5301160234054814f0a420e6421284230016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27572 : (runProg 6 (evenMask 217) (s27572,get4 s27572 0) p27572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h35 h36 h38 h44 h47 h52 h71 h72 h74 h85 h98 h99 h102 h103 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s27572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5463 u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z2311 101),(R (R Z6937 u35 35) u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3180⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4913,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1344,(R Z5787 u36 36),Z1344,Z1344⟩,⟨Z2481,Z7466,Z2481,Z2481⟩,Z3300⟩,⟨⟨Z673,Z5038,Z673,Z673⟩,⟨Z1537,Z6078,Z1537,Z1537⟩,Z2792,Z3547⟩,⟨⟨(R Z827 u72 72),(R Z5313 u22 22),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6626,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u57 Z2929 57),Z3891⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4834 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1143 u85 85),(R Z5494 u22 22),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2359,(R (R Z7008 u35 35) u99 99),Z2359,Z2359⟩,Z3203⟩,⟨⟨(R u10 Z478 10),Z4945,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1385 91),Z5847,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u52 Z2552 52),(R (R Z7538 u35 35) u99 99),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3323⟩,⟨⟨(R u10 Z689 10),Z5074,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1559 27),Z6306,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2836,Z3619⟩,⟨⟨Z911,Z5348,Z911,Z911⟩,⟨Z2011,Z6776,Z2011,Z2011⟩,(R u121 Z2945 121),Z4731⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1206,Z5601,Z1206,Z1206⟩,⟨(R u47 Z2392 47),(R (R Z7344 u35 35) u99 99),(R u47 Z2392 47),(R u47 Z2392 47)⟩,(R Z3262 u111 111)⟩,⟨⟨Z565,Z4979,Z565,Z565⟩,⟨(R u91 Z1425 91),Z5966,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u52 Z2651 52),Z7676,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3412⟩,⟨⟨(R Z722 u74 74),Z5111,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1622,Z6378,Z1622,Z1622⟩,(R u52 Z2864 52),Z3745⟩,⟨⟨Z933,Z5393,Z933,Z933⟩,⟨(R u121 Z2109 121),Z6821,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R (R Z4891 u8 8) u72 72),Z181,Z181⟩,⟨Z1245,Z5747,Z1245,Z1245⟩,⟨(R u47 Z2443 47),Z7403,(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3278⟩,⟨⟨(R Z642 u5 5),(R Z5013 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,Z6028,Z1500,Z1500⟩,⟨(R u101 Z2740 101),(R (R Z7795 u35 35) u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3475⟩,⟨⟨(R Z801 u8 8),Z5175,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1650,(R (R Z6578 u35 35) u99 99),Z1650,Z1650⟩,Z2887,Z3822⟩,⟨⟨(R u52 Z1008 52),Z5415,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u44 Z2230 44),Z6871,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z3136 121),(R (R (R Z4784 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5473 u22 22),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2329,Z6947,Z2329,Z2329⟩,Z3186⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z4917,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R Z1356 u74 74),Z5796,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2485 u111 111),Z7486,(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3304⟩,⟨⟨(R u10 Z677 10),Z5042,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1541,Z6098,Z1541,Z1541⟩,(R Z2802 u102 102),Z3570⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5318 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),Z6717,(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,(R u121 Z2933 121),(R (R Z4003 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4843 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1147,(R Z5503 u22 22),Z1147,Z1147⟩,⟨Z2367,Z7015,Z2367,Z2367⟩,Z3207⟩,⟨⟨(R u10 Z483 10),Z4949,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1390 91),Z5851,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u98 Z2577 98),Z7545,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3341⟩,⟨⟨Z700,Z5084,Z700,Z700⟩,⟨(R u91 Z1584 91),Z6318,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2845,Z3668⟩,⟨⟨Z918,Z5367,Z918,Z918⟩,⟨(R (R Z2035 u8 8) u38 38),Z6785,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2973 121),(R (R (R Z4736 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4872 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5636,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u47 Z2401 47),(R (R Z7367 u35 35) u99 99),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3266⟩,⟨⟨(R u44 Z583 44),Z4985,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1429 91),Z5986,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 Z2658 52),(R (R Z7702 u35 35) u99 99),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3418⟩,⟨⟨Z751,Z5127,Z751,Z751⟩,⟨Z1632,(R (R Z6458 u35 35) u99 99),Z1632,Z1632⟩,Z2868,Z3750⟩,⟨⟨(R u91 Z971 91),Z5400,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z2148 98),(R (R Z6830 u35 35) u99 99),(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3052,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4898 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1251 u72 72),Z5751,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2447 44),Z7428,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3282⟩,⟨⟨Z648,(R Z5020 u36 36),Z648,Z648⟩,⟨Z1506,Z6044,Z1506,Z1506⟩,⟨(R Z2774 u38 38),Z7807,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3493⟩,⟨⟨Z806,Z5184,Z806,Z806⟩,⟨Z1654,(R (R Z6593 u35 35) u99 99),Z1654,Z1654⟩,Z2894,Z3837⟩,⟨⟨Z1021,(R Z5432 u22 22),Z1021,Z1021⟩,⟨(R u44 Z2239 44),Z6882,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3143 121),(R (R Z4788 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4809 u8 8) u22 22) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1135,(R Z5481 u22 22),Z1135,Z1135⟩,⟨Z2348,Z6974,Z2348,Z2348⟩,Z3194⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4928,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u27 Z1377 27),Z5813,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2519 121),Z7506,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3309⟩,⟨⟨Z681,Z5048,Z681,Z681⟩,⟨Z1546,Z6248,Z1546,Z1546⟩,Z2806,Z3593⟩,⟨⟨(R Z878 u85 85),(R Z5324 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1883 37),Z6723,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2937 121),(R Z4515 u36 36)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1173 u7 7),(R Z5508 u22 22),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R Z2376 u102 102),Z7301,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3211⟩,⟨⟨(R u91 Z544 91),(R Z4958 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),Z5857,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u98 Z2587 98),(R (R Z7652 u35 35) u99 99),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3357⟩,⟨⟨Z707,(R Z5091 u22 22),Z707,Z707⟩,⟨(R u91 Z1591 91),Z6340,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2856 u103 103),Z3691⟩,⟨⟨Z924,(R Z5377 u36 36),Z924,Z924⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6795,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 Z2977 121),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨Z149,(R (R Z4879 u8 8) u72 72),Z149,Z149⟩,⟨Z1229,Z5656,Z1229,Z1229⟩,⟨Z2435,Z7374,Z2435,Z2435⟩,Z3270⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4990,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u21 Z1455 21),(R (R Z5996 u35 35) u99 99),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2700,(R (R Z7770 u35 35) u99 99),Z2700,Z2700⟩,Z3445⟩,⟨⟨(R u71 Z758 71),Z5146,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1642,Z6464,Z1642,Z1642⟩,(R u52 Z2872 52),Z3810⟩,⟨⟨(R u91 Z982 91),Z5404,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R Z6850 u35 35) u99 99),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,(R Z3100 u116 116),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4902 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5770 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2451,Z7438,Z2451,Z2451⟩,Z3288⟩,⟨⟨Z660,Z5026,Z660,Z660⟩,⟨(R Z1521 u22 22),Z6058,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7842,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3519⟩,⟨⟨Z813,Z5190,Z813,Z813⟩,⟨Z1658,(R (R Z6598 u35 35) u99 99),Z1658,Z1658⟩,Z2901,Z3866⟩,⟨⟨Z1032,(R Z5443 u22 22),Z1032,Z1032⟩,⟨Z2276,Z6921,Z2276,Z2276⟩,Z3158,(R (R Z4792 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4822 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1139,(R Z5490 u22 22),Z1139,Z1139⟩,⟨(R Z2354 u38 38),(R (R Z7001 u35 35) u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3198⟩,⟨⟨(R u65 Z447 65),Z4939,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1381 91),Z5832,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2532 121),(R (R Z7531 u35 35) u99 99),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3313⟩,⟨⟨Z685,Z5054,Z685,Z685⟩,⟨Z1550,Z6264,Z1550,Z1550⟩,Z2827,Z3603⟩,⟨⟨(R Z906 u22 22),Z5335,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6768,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,(R u121 Z2941 121),Z4659⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4855 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1193 71),Z5574,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2381 u102 102),Z7312,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3246⟩,⟨⟨(R u91 Z554 91),(R Z4963 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1421 91),Z5870,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z7659 u35 35) u99 99),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3375⟩,⟨⟨Z717,(R Z5098 u22 22),Z717,Z717⟩,⟨(R u91 Z1598 91),Z6358,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2860 52),Z3727⟩,⟨⟨Z929,Z5383,Z929,Z929⟩,⟨(R u121 Z2096 121),Z6803,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2981 121),(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4886 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1236,Z5734,Z1236,Z1236⟩,⟨(R u47 Z2439 47),Z7395,(R u47 Z2439 47),(R u47 Z2439 47)⟩,Z3274⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5001,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1495 u85 85),Z6020,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2729 101),(R (R Z7784 u35 35) u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3469⟩,⟨⟨Z777,Z5159,Z777,Z777⟩,⟨Z1646,(R (R Z6500 u35 35) u99 99),Z1646,Z1646⟩,(R u52 Z2876 52),Z3816⟩,⟨⟨Z1001,Z5409,Z1001,Z1001⟩,⟨(R u44 Z2224 44),Z6857,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z3106 57),(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4908,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5776 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2455,(R (R Z7459 u35 35) u99 99),Z2455,Z2455⟩,Z3293⟩,⟨⟨(R Z669 u69 69),Z5032,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1530,(R (R Z6067 u35 35) u99 99),Z1530,Z1530⟩,Z2784,Z3525⟩,⟨⟨Z822,(R Z5215 u22 22),Z822,Z822⟩,⟨(R u98 Z1753 98),Z6618,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R Z2908 u116 116),Z3879⟩,⟨⟨(R Z1039 u116 116),(R Z5457 u22 22),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z2285 37),Z6930,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3174,(R (R Z4796 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z5464 u22 22) u36 36),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z2320 101),Z6938,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3181⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4914,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1348,Z5789,Z1348,Z1348⟩,⟨(R (R Z2482 u108 108) u111 111),Z7467,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3301⟩,⟨⟨Z674,Z5039,Z674,Z674⟩,⟨Z1538,Z6080,Z1538,Z1538⟩,Z2794,Z3548⟩,⟨⟨(R Z828 u72 72),(R Z5314 u22 22),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6670,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u121 Z2930 121),(R (R Z3987 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4835 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z1144 u85 85),(R Z5496 u22 22),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2361,Z7010,Z2361,Z2361⟩,Z3204⟩,⟨⟨(R u10 Z480 10),Z4946,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1387 91),Z5848,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u52 Z2554 52),Z7540,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3325⟩,⟨⟨(R u10 Z690 10),Z5077,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1564 27),Z6308,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2837,Z3661⟩,⟨⟨Z913,Z5350,Z913,Z913⟩,⟨(R (R Z2032 u36 36) u38 38),Z6777,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u57 Z2947 57),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1208,Z5604,Z1208,Z1208⟩,⟨(R u47 Z2395 47),Z7347,(R u47 Z2395 47),(R u47 Z2395 47)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u10 Z576 10),Z4980,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1426 91),Z5974,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u52 Z2652 52),Z7685,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3413⟩,⟨⟨(R Z723 u74 74),Z5115,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1626,Z6398,Z1626,Z1626⟩,(R u52 Z2865 52),Z3746⟩,⟨⟨Z934,Z5394,Z934,Z934⟩,⟨(R Z2112 u97 97),Z6823,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R (R Z4892 u8 8) u72 72),Z182,Z182⟩,⟨(R Z1248 u72 72),Z5748,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u47 Z2444 47),Z7405,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3279⟩,⟨⟨(R Z643 u5 5),(R Z5014 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,Z6038,Z1501,Z1501⟩,⟨(R Z2748 u85 85),(R (R Z7796 u35 35) u99 99),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3488⟩,⟨⟨(R Z802 u8 8),Z5177,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1651,(R (R Z6580 u35 35) u99 99),Z1651,Z1651⟩,Z2888,Z3823⟩,⟨⟨(R u52 Z1009 52),Z5416,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u44 Z2233 44),Z6872,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3137 121),(R (R Z4785 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1132,(R Z5474 u22 22),Z1132,Z1132⟩,⟨Z2341,(R (R Z6950 u35 35) u99 99),Z2341,Z2341⟩,Z3187⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z4918,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1357 u74 74),Z5798,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R Z2486 u108 108) u111 111),Z7487,(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩,Z3305⟩,⟨⟨(R u10 Z678 10),Z5043,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1542,Z6234,Z1542,Z1542⟩,(R Z2803 u102 102),Z3572⟩,⟨⟨(R u65 Z859 65),(R Z5320 u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1879 37),Z6719,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2934 121),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4845 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,(R Z5505 u22 22),Z1148,Z1148⟩,⟨Z2368,Z7025,Z2368,Z2368⟩,Z3208⟩,⟨⟨(R u10 Z484 10),(R Z4953 u22 22),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1391 91),Z5852,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u98 Z2584 98),Z7556,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3352⟩,⟨⟨Z701,Z5085,Z701,Z701⟩,⟨(R u91 Z1585 91),Z6320,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2847,Z3670⟩,⟨⟨Z920,Z5369,Z920,Z920⟩,⟨(R (R Z2036 u8 8) u36 36),Z6787,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u121 Z2974 121),(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4873 u8 8) u72 72),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5647,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u47 Z2402 47),(R (R Z7368 u35 35) u99 99),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3267⟩,⟨⟨Z596,Z4986,Z596,Z596⟩,⟨(R u91 Z1430 91),(R (R Z5993 u35 35) u99 99),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u52 Z2660 52),(R (R Z7703 u35 35) u99 99),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3420⟩,⟨⟨(R u71 Z752 71),Z5136,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1635,(R (R Z6459 u35 35) u99 99),Z1635,Z1635⟩,Z2869,Z3752⟩,⟨⟨(R u91 Z973 91),Z5401,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z2160 98),Z6833,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u52 (R u44 Z3069 44) 52),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4899 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1252 u72 72),(R Z5761 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2448 44),Z7431,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3283⟩,⟨⟨Z654,Z5021,Z654,Z654⟩,⟨Z1507,Z6046,Z1507,Z1507⟩,⟨(R (R Z2776 u22 22) u38 38),Z7815,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3495⟩,⟨⟨Z807,Z5187,Z807,Z807⟩,⟨Z1655,(R (R Z6594 u35 35) u99 99),Z1655,Z1655⟩,Z2895,Z3841⟩,⟨⟨Z1026,(R Z5436 u22 22),Z1026,Z1026⟩,⟨(R u44 Z2242 44),Z6883,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3144 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1136,(R Z5484 u22 22),Z1136,Z1136⟩,⟨(R Z2350 u38 38),Z6976,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3195⟩,⟨⟨Z406,Z4929,Z406,Z406⟩,⟨(R u91 Z1378 91),Z5820,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2523 121),Z7509,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3310⟩,⟨⟨(R u10 Z682 10),Z5051,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1547,(R (R Z6258 u35 35) u99 99),Z1547,Z1547⟩,Z2811,Z3598⟩,⟨⟨Z883,(R Z5325 u22 22),Z883,Z883⟩,⟨(R u37 Z1885 37),Z6729,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2938 121),(R Z4563 u36 36)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4850 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1180 71),Z5535,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R Z2377 u102 102),Z7304,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u47 Z3219 47)⟩,⟨⟨(R u91 Z546 91),(R Z4959 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1396 27),Z5859,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2589 u116 116),(R (R Z7654 u35 35) u99 99),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3359⟩,⟨⟨Z711,(R (R Z5092 u22 22) u36 36),Z711,Z711⟩,⟨(R u91 Z1592 91),Z6342,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2857 u103 103),Z3692⟩,⟨⟨Z925,(R Z5378 u36 36),Z925,Z925⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R Z6797 u35 35) u99 99),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u121 Z2978 121),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4880 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1231,Z5661,Z1231,Z1231⟩,⟨(R u47 (R u44 Z2436 44) 47),Z7375,(R u47 (R u44 Z2436 44) 47),(R u47 (R u44 Z2436 44) 47)⟩,Z3271⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4991,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1470,Z5998,Z1470,Z1470⟩,⟨(R u37 Z2703 37),(R (R Z7773 u35 35) u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3446⟩,⟨⟨(R u71 Z761 71),Z5147,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1643,Z6470,Z1643,Z1643⟩,Z2873,Z3811⟩,⟨⟨Z985,Z5405,Z985,Z985⟩,⟨(R (R Z2219 u108 108) u111 111),(R (R Z6853 u35 35) u99 99),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,(R Z3101 u108 108),(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R (R Z4903 u8 8) u72 72),Z247,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5771 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2452 44),(R (R Z7453 u35 35) u99 99),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3290⟩,⟨⟨(R Z665 u69 69),Z5027,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1524 u22 22),Z6060,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2780,Z7852,Z2780,Z2780⟩,Z3521⟩,⟨⟨Z815,Z5191,Z815,Z815⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6600 u35 35) u99 99),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2905,Z3868⟩,⟨⟨Z1036,(R Z5447 u22 22),Z1036,Z1036⟩,⟨(R u47 (R u37 Z2278 37) 47),(R (R Z6923 u35 35) u99 99),(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,Z3166,(R (R Z4793 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4826 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,(R Z5491 u22 22),Z1140,Z1140⟩,⟨(R Z2355 u38 38),(R (R Z7003 u35 35) u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3199⟩,⟨⟨(R u65 Z450 65),Z4940,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1382 91),Z5834,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2537 u97 97),(R (R Z7533 u35 35) u99 99),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3314⟩,⟨⟨Z686,Z5055,Z686,Z686⟩,⟨Z1551,Z6294,Z1551,Z1551⟩,Z2829,Z3613⟩,⟨⟨(R Z908 u22 22),Z5337,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u47 (R u37 Z1960 37) 47),(R (R Z6770 u35 35) u99 99),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u121 Z2942 121),Z4671⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4856 u8 8) u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u71 Z1194 71),Z5583,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u47 Z2387 47),(R (R Z7334 u35 35) u99 99),(R u47 Z2387 47),(R u47 Z2387 47)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u91 Z555 91),(R Z4964 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1422 91),Z5871,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2645 u99 99) u116 116),Z7661,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3376⟩,⟨⟨(R Z718 u74 74),(R Z5099 u22 22),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1606,(R (R Z6366 u35 35) u99 99),Z1606,Z1606⟩,Z2861,Z3729⟩,⟨⟨Z930,Z5386,Z930,Z930⟩,⟨(R u121 Z2100 121),Z6804,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2982 121),(R (R Z4746 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4887 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1238,Z5735,Z1238,Z1238⟩,⟨(R u47 (R u44 Z2440 44) 47),Z7396,(R u47 (R u44 Z2440 44) 47),(R u47 (R u44 Z2440 44) 47)⟩,Z3275⟩,⟨⟨Z618,Z5008,Z618,Z618⟩,⟨Z1496,Z6022,Z1496,Z1496⟩,⟨(R u101 Z2732 101),(R (R Z7785 u35 35) u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3470⟩,⟨⟨Z783,Z5168,Z783,Z783⟩,⟨Z1647,Z6512,Z1647,Z1647⟩,(R u52 Z2877 52),Z3817⟩,⟨⟨(R u52 Z1002 52),Z5411,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u44 Z2226 44),Z6860,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z3112 57),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4909,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1307,(R Z5779 u36 36),Z1307,Z1307⟩,⟨Z2475,(R (R Z7460 u35 35) u99 99),Z2475,Z2475⟩,Z3295⟩,⟨⟨(R Z670 u69 69),Z5033,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1531,(R (R Z6068 u35 35) u99 99),Z1531,Z1531⟩,Z2786,Z3539⟩,⟨⟨(R Z824 u72 72),(R Z5221 u22 22),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u98 Z1754 98),Z6620,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R Z2910 u116 116),Z3880⟩,⟨⟨(R Z1040 u116 116),(R Z5460 u22 22),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6931,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3175,(R (R Z4797 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z5465 u22 22) u36 36),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z2322 101),Z6940,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3182⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4915,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1354 u74 74),Z5792,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2483 u108 108) u111 111),Z7476,(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,Z3302⟩,⟨⟨Z675,Z5040,Z675,Z675⟩,⟨Z1539,Z6092,Z1539,Z1539⟩,Z2797,Z3550⟩,⟨⟨(R Z829 u72 72),(R Z5316 u22 22),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6706,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u121 Z2931 121),(R (R (R Z3991 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨Z35,(R (R Z4836 u8 8) u72 72),Z35,Z35⟩,⟨(R Z1145 u85 85),(R Z5498 u22 22),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2362,Z7013,Z2362,Z2362⟩,Z3205⟩,⟨⟨(R u10 Z481 10),Z4947,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1388 91),Z5849,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u98 Z2573 98),Z7543,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3326⟩,⟨⟨Z691,(R Z5078 u36 36),Z691,Z691⟩,⟨(R u27 Z1571 27),(R (R Z6314 u35 35) u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2839,Z3663⟩,⟨⟨Z914,Z5352,Z914,Z914⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6778,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z2950 57),(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1210,Z5621,Z1210,Z1210⟩,⟨(R u47 Z2398 47),(R (R Z7362 u35 35) u99 99),(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3264⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4981 u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1427 91),Z5982,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u52 Z2654 52),(R (R Z7697 u35 35) u99 99),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3415⟩,⟨⟨Z724,Z5116,Z724,Z724⟩,⟨Z1628,Z6400,Z1628,Z1628⟩,(R u52 Z2866 52),Z3747⟩,⟨⟨Z935,Z5398,Z935,Z935⟩,⟨Z2117,Z6826,Z2117,Z2117⟩,(R u121 (R u91 Z3040 91) 121),(R (R (R Z4753 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R Z4894 u8 8) u72 72),Z187,Z187⟩,⟨Z1249,Z5749,Z1249,Z1249⟩,⟨(R u47 Z2445 47),(R (R Z7425 u35 35) u99 99),(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3280⟩,⟨⟨Z645,(R Z5017 u36 36),Z645,Z645⟩,⟨Z1503,Z6040,Z1503,Z1503⟩,⟨Z2753,Z7805,Z2753,Z2753⟩,Z3489⟩,⟨⟨(R Z803 u8 8),Z5181,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1652,(R (R Z6590 u35 35) u99 99),Z1652,Z1652⟩,Z2889,Z3824⟩,⟨⟨Z1016,Z5417,Z1016,Z1016⟩,⟨(R u44 Z2235 44),Z6873,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3138 121),(R (R Z4786 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1133,(R Z5477 u22 22),Z1133,Z1133⟩,⟨Z2342,Z6951,Z2342,Z2342⟩,Z3188⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z4919,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1358 u74 74),Z5799,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2487 u108 108),(R (R Z7503 u35 35) u99 99),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3307⟩,⟨⟨Z679,Z5044,Z679,Z679⟩,⟨Z1543,Z6238,Z1543,Z1543⟩,(R Z2804 u102 102),Z3575⟩,⟨⟨(R u65 Z866 65),(R Z5321 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1880 37),Z6720,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2935 121),(R (R Z4035 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4846 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u21 Z1150 21),(R Z5506 u22 22),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2371,Z7026,Z2371,Z2371⟩,Z3209⟩,⟨⟨(R u10 Z485 10),(R (R Z4956 u22 22) u36 36),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1392 91),Z5853,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2585,Z7565,Z2585,Z2585⟩,Z3353⟩,⟨⟨Z705,(R Z5089 u22 22),Z705,Z705⟩,⟨(R u91 Z1586 91),Z6326,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2853 u103 103),Z3689⟩,⟨⟨Z921,Z5371,Z921,Z921⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6790,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z2975 121),(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4876 u8 8) u72 72),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5648,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u47 Z2405 47),(R (R Z7369 u35 35) u99 99),(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3268⟩,⟨⟨Z608,Z4987,Z608,Z608⟩,⟨Z1446,(R (R Z5994 u35 35) u99 99),Z1446,Z1446⟩,⟨(R u52 Z2662 52),(R (R Z7704 u35 35) u99 99),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3441⟩,⟨⟨Z753,Z5141,Z753,Z753⟩,⟨Z1636,(R (R Z6460 u35 35) u99 99),Z1636,Z1636⟩,(R u52 Z2870 52),Z3754⟩,⟨⟨(R u91 Z977 91),Z5402,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6837,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3091,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R (R Z4900 u8 8) u72 72),Z191,Z191⟩,⟨(R Z1253 u72 72),(R Z5764 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2449,Z7432,Z2449,Z2449⟩,Z3284⟩,⟨⟨Z656,Z5022,Z656,Z656⟩,⟨Z1512,Z6054,Z1512,Z1512⟩,⟨(R (R Z2777 u22 22) u38 38),Z7816,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3496⟩,⟨⟨Z809,Z5188,Z809,Z809⟩,⟨Z1656,(R (R Z6595 u35 35) u99 99),Z1656,Z1656⟩,Z2899,Z3854⟩,⟨⟨Z1027,(R Z5439 u22 22),Z1027,Z1027⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6917,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z3149 121),(R (R Z4790 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z4811 u8 8) u22 22) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1137,(R Z5485 u22 22),Z1137,Z1137⟩,⟨(R Z2351 u38 38),(R (R Z6983 u35 35) u99 99),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3196⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4934,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1379 91),Z5822,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2525 121),Z7510,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3311⟩,⟨⟨(R u10 Z683 10),Z5052,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1548,(R (R Z6260 u35 35) u99 99),Z1548,Z1548⟩,Z2815,Z3599⟩,⟨⟨Z898,(R Z5326 u22 22),Z898,Z898⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6730,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2939 121),(R Z4575 u36 36)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4852 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1182 71),Z5538,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2379 u102 102),Z7308,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3233⟩,⟨⟨(R u91 Z548 91),(R Z4960 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),Z5863,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R Z7657 u35 35) u99 99),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3372⟩,⟨⟨Z712,(R Z5093 u22 22),Z712,Z712⟩,⟨(R u91 Z1596 91),Z6346,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2858 u103 103),Z3694⟩,⟨⟨Z926,(R Z5379 u36 36),Z926,Z926⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6798,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R u121 Z2979 121),(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4882 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1232,Z5691,Z1232,Z1232⟩,⟨(R u47 Z2437 47),Z7385,(R u47 Z2437 47),(R u47 Z2437 47)⟩,Z3272⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4995,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1476,Z6006,Z1476,Z1476⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7774 u35 35) u99 99),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3447⟩,⟨⟨(R u71 Z764 71),(R Z5152 u36 36),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1644,Z6482,Z1644,Z1644⟩,Z2874,Z3813⟩,⟨⟨Z989,Z5407,Z989,Z989⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R Z6854 u35 35) u99 99),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,(R (R Z3102 u108 108) u116 116),(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4905,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5774 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2453 44),(R (R Z7455 u35 35) u99 99),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3291⟩,⟨⟨(R Z666 u69 69),Z5028,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1526 u22 22),(R (R Z6065 u35 35) u99 99),(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2781,Z3522⟩,⟨⟨Z816,Z5192,Z816,Z816⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6606,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2906 u116 116),Z3873⟩,⟨⟨(R Z1037 u116 116),(R Z5450 u22 22),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z2281 37),Z6924,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3172,(R (R Z4794 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4827 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,(R Z5492 u22 22),Z1141,Z1141⟩,⟨Z2356,(R (R Z7006 u35 35) u99 99),Z2356,Z2356⟩,Z3200⟩,⟨⟨(R Z455 u74 74),Z4943,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1383 91),Z5839,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2541,(R (R Z7536 u35 35) u99 99),Z2541,Z2541⟩,Z3316⟩,⟨⟨Z687,Z5056,Z687,Z687⟩,⟨Z1552,Z6302,Z1552,Z1552⟩,Z2830,Z3614⟩,⟨⟨(R Z909 u22 22),Z5340,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 Z1961 37),Z6771,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2943 121),Z4719⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4857 u8 8) u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1196 u85 85),Z5591,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u47 Z2388 47),Z7335,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3259⟩,⟨⟨(R u91 Z557 91),(R Z4965 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1423 91),Z5954,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u52 Z2648 52),Z7665,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3378⟩,⟨⟨(R Z719 u74 74),(R Z5100 u22 22),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1620,(R (R Z6368 u35 35) u99 99),Z1620,Z1620⟩,Z2862,Z3742⟩,⟨⟨Z931,Z5387,Z931,Z931⟩,⟨(R u121 Z2102 121),Z6805,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2998,(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R Z4888 u8 8) u72 72),Z175,Z175⟩,⟨Z1240,Z5736,Z1240,Z1240⟩,⟨(R u47 (R u44 Z2441 44) 47),Z7399,(R u47 (R u44 Z2441 44) 47),(R u47 (R u44 Z2441 44) 47)⟩,Z3276⟩,⟨⟨(R Z639 u5 5),Z5009,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1498 u85 85),Z6024,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2734 101),(R (R Z7786 u35 35) u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3471⟩,⟨⟨(R Z798 u8 8),Z5172,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1648,(R (R Z6570 u35 35) u99 99),Z1648,Z1648⟩,(R u52 Z2878 52),Z3818⟩,⟨⟨Z1003,Z5412,Z1003,Z1003⟩,⟨(R u44 Z2227 44),Z6861,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z3117 57),(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4910,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u10 Z1324 10),(R Z5780 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2476,Z7462,Z2476,Z2476⟩,Z3296⟩,⟨⟨Z671,Z5034,Z671,Z671⟩,⟨Z1534,Z6070,Z1534,Z1534⟩,Z2788,Z3545⟩,⟨⟨(R Z825 u72 72),Z5243,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6622,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R Z2911 u116 116),Z3881⟩,⟨⟨(R Z1041 u116 116),(R Z5461 u22 22),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z2307 101),Z6934,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3178,(R (R Z4798 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z5469 u22 22) u36 36),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R Z2325 u111 111),Z6945,(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3184⟩,⟨⟨(R u71 Z343 71),Z4916,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1355,Z5793,Z1355,Z1355⟩,⟨(R (R Z2484 u108 108) u111 111),Z7478,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,Z3303⟩,⟨⟨(R u10 Z676 10),Z5041,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1540,Z6094,Z1540,Z1540⟩,(R Z2800 u102 102),Z3563⟩,⟨⟨Z830,(R (R Z5317 u22 22) u36 36),Z830,Z830⟩,⟨(R u98 Z1857 98),Z6715,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u121 Z2932 121),(R (R Z3999 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4838 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1146 u85 85),(R Z5500 u22 22),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2365,Z7014,Z2365,Z2365⟩,Z3206⟩,⟨⟨(R u10 Z482 10),Z4948,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1389 91),Z5850,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2574,Z7544,Z2574,Z2574⟩,Z3339⟩,⟨⟨Z699,Z5083,Z699,Z699⟩,⟨(R u91 Z1580 91),(R (R Z6316 u35 35) u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2841,Z3666⟩,⟨⟨Z916,Z5361,Z916,Z916⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z6784 u35 35) u99 99),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u57 Z2953 57),(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4868 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1219,Z5628,Z1219,Z1219⟩,⟨(R u47 Z2400 47),(R (R Z7364 u35 35) u99 99),(R u47 Z2400 47),(R u47 Z2400 47)⟩,Z3265⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4984,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1428 91),Z5984,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u52 Z2656 52),(R (R Z7699 u35 35) u99 99),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3417⟩,⟨⟨(R u47 Z728 47),Z5125,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1630,Z6450,Z1630,Z1630⟩,Z2867,Z3749⟩,⟨⟨(R u91 Z967 91),Z5399,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6827,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4895 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1250 u72 72),Z5750,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2446 44),Z7426,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3281⟩,⟨⟨Z647,(R Z5018 u36 36),Z647,Z647⟩,⟨Z1504,Z6042,Z1504,Z1504⟩,⟨Z2764,Z7806,Z2764,Z2764⟩,Z3491⟩,⟨⟨Z804,Z5183,Z804,Z804⟩,⟨Z1653,(R (R Z6592 u35 35) u99 99),Z1653,Z1653⟩,Z2893,Z3825⟩,⟨⟨Z1018,(R Z5431 u22 22),Z1018,Z1018⟩,⟨(R u44 Z2236 44),Z6881,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3142 121),(R (R Z4787 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4808 u8 8) u22 22) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1134,(R Z5478 u22 22),Z1134,Z1134⟩,⟨Z2345,(R (R Z6973 u35 35) u99 99),Z2345,Z2345⟩,Z3192⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z4920,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u27 Z1363 27),Z5805,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2516 121),Z7504,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3308⟩,⟨⟨Z680,Z5047,Z680,Z680⟩,⟨Z1544,Z6246,Z1544,Z1544⟩,(R Z2805 u102 102),Z3591⟩,⟨⟨(R u65 Z872 65),(R Z5323 u22 22),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1882 37),(R (R Z6722 u35 35) u99 99),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2936 121),(R Z4355 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4847 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1152 21),(R Z5507 u22 22),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2374,(R (R Z7298 u35 35) u99 99),Z2374,Z2374⟩,Z3210⟩,⟨⟨(R u91 Z541 91),(R Z4957 u22 22),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1393 91),Z5854,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u98 Z2586 98),(R (R Z7634 u35 35) u99 99),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3355⟩,⟨⟨Z706,(R Z5090 u22 22),Z706,Z706⟩,⟨(R u91 Z1590 91),Z6328,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2855 u103 103),Z3690⟩,⟨⟨Z922,(R Z5376 u36 36),Z922,Z922⟩,⟨Z2054,Z6792,Z2054,Z2054⟩,(R u121 Z2976 121),(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4878 u8 8) u72 72),Z141,Z141⟩,⟨Z1228,Z5649,Z1228,Z1228⟩,⟨(R u47 Z2406 47),Z7371,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3269⟩,⟨⟨(R Z612 u74 74),Z4989,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1447,(R (R Z5995 u35 35) u99 99),Z1447,Z1447⟩,⟨(R u52 Z2665 52),Z7721,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3443⟩,⟨⟨(R u71 Z755 71),Z5144,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1641,Z6462,Z1641,Z1641⟩,(R u52 Z2871 52),Z3756⟩,⟨⟨(R u91 Z980 91),Z5403,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2170,(R (R Z6848 u35 35) u99 99),Z2170,Z2170⟩,(R (R Z3099 u108 108) u116 116),(R (R Z4760 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4901 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5765 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2450,(R (R Z7435 u35 35) u99 99),Z2450,Z2450⟩,Z3285⟩,⟨⟨Z657,Z5024,Z657,Z657⟩,⟨Z1513,Z6056,Z1513,Z1513⟩,⟨(R (R Z2778 u22 22) u38 38),Z7817,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3517⟩,⟨⟨Z810,Z5189,Z810,Z810⟩,⟨Z1657,(R (R Z6596 u35 35) u99 99),Z1657,Z1657⟩,Z2900,Z3861⟩,⟨⟨Z1029,(R Z5441 u22 22),Z1029,Z1029⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6920,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z3150 121),(R (R Z4791 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1138,(R Z5487 u22 22),Z1138,Z1138⟩,⟨(R Z2353 u38 38),Z6986,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3197⟩,⟨⟨(R u65 Z443 65),(R Z4937 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1380 91),Z5824,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2529 121),(R (R Z7513 u35 35) u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3312⟩,⟨⟨(R u10 Z684 10),Z5053,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1549,Z6262,Z1549,Z1549⟩,Z2824,Z3602⟩,⟨⟨(R Z904 u22 22),Z5334,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1901 101),Z6764,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2940 121),(R Z4583 u36 36)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4853 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u71 Z1184 71),Z5572,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2380 u102 102),(R (R Z7311 u35 35) u99 99),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3239⟩,⟨⟨(R u91 Z550 91),(R Z4962 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),Z5869,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2642 u116 116),(R (R Z7658 u35 35) u99 99),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3373⟩,⟨⟨Z713,(R Z5094 u22 22),Z713,Z713⟩,⟨(R u91 Z1597 91),Z6354,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2859,Z3696⟩,⟨⟨Z927,Z5382,Z927,Z927⟩,⟨(R u121 Z2093 121),Z6800,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2980 121),(R (R Z4743 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4885 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1234,Z5721,Z1234,Z1234⟩,⟨(R u47 Z2438 47),Z7387,(R u47 Z2438 47),(R u47 Z2438 47)⟩,Z3273⟩,⟨⟨(R Z616 u108 108),Z4998,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1494 u85 85),Z6018,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7775 u35 35) u99 99),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3449⟩,⟨⟨(R Z773 u111 111),(R Z5154 u36 36),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1645,(R (R Z6498 u35 35) u99 99),Z1645,Z1645⟩,Z2875,Z3814⟩,⟨⟨(R u52 Z999 52),Z5408,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R Z6855 u35 35) u99 99),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,(R (R Z3103 u108 108) u116 116),(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4906 u22 22),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5775 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2454 44),(R (R Z7458 u35 35) u99 99),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3292⟩,⟨⟨(R Z668 u69 69),Z5029,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1529,(R (R Z6066 u35 35) u99 99),Z1529,Z1529⟩,Z2783,Z3524⟩,⟨⟨Z819,(R Z5214 u22 22),Z819,Z819⟩,⟨(R u98 Z1752 98),Z6608,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R Z2907 u116 116),Z3875⟩,⟨⟨(R Z1038 u116 116),(R Z5452 u22 22),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z2284 37),Z6926,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3173,(R (R Z4795 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4832 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1142 u85 85),(R Z5493 u22 22),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2358,(R (R Z7007 u35 35) u99 99),Z2358,Z2358⟩,Z3201⟩,⟨⟨(R u10 Z475 10),Z4944,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1384 91),Z5841,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u52 Z2542 52),(R (R Z7537 u35 35) u99 99),(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3321⟩,⟨⟨(R u10 Z688 10),(R Z5073 u22 22),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1554 27),Z6304,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2834,Z3615⟩,⟨⟨Z910,Z5341,Z910,Z910⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6773,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u121 Z2944 121),Z4727⟩⟩,⟨⟨⟨Z88,(R (R Z4858 u8 8) u72 72),Z88,Z88⟩,⟨Z1201,Z5596,Z1201,Z1201⟩,⟨(R u47 Z2389 47),Z7337,(R u47 Z2389 47),(R u47 Z2389 47)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u91 Z558 91),Z4967,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1424 91),Z5956,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u52 Z2649 52),Z7675,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3380⟩,⟨⟨(R Z720 u74 74),Z5104,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1621,Z6370,Z1621,Z1621⟩,Z2863,Z3743⟩,⟨⟨Z932,Z5390,Z932,Z932⟩,⟨(R u121 Z2106 121),(R (R Z6820 u35 35) u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,(R (R Z4890 u8 8) u72 72),Z177,Z177⟩,⟨Z1242,Z5737,Z1242,Z1242⟩,⟨(R u47 (R u44 Z2442 44) 47),(R (R Z7402 u35 35) u99 99),(R u47 (R u44 Z2442 44) 47),(R u47 (R u44 Z2442 44) 47)⟩,Z3277⟩,⟨⟨(R Z640 u5 5),Z5011,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1499 u85 85),Z6026,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2738 101),(R (R Z7794 u35 35) u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3472⟩,⟨⟨(R Z799 u8 8),Z5174,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1649,(R (R Z6572 u35 35) u99 99),Z1649,Z1649⟩,Z2879,Z3820⟩,⟨⟨(R u52 Z1005 52),Z5414,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u44 Z2229 44),Z6862,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z3132 121),(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4912,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1329,(R Z5783 u36 36),Z1329,Z1329⟩,⟨Z2477,Z7465,Z2477,Z2477⟩,Z3299⟩,⟨⟨(R u10 Z672 10),Z5035,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1536,Z6072,Z1536,Z1536⟩,Z2790,Z3546⟩,⟨⟨Z826,Z5307,Z826,Z826⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6624,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u57 Z2915 57),Z3888⟩,⟨⟨(R u21 Z1057 21),(R Z5462 u22 22),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z2310 101),Z6935,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3179,(R (R (R Z4799 u8 8) u22 22) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27572 ok27572)
