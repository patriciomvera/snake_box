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
private def s33565 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 97318121824421) (lf 9150368779262130241576) (lf 97318121824421) (lf 97318121824421)) (node (lf 134155184283858) (lf 1112519960582537248) (lf 134155184283858) (lf 134155184283858)) (lf 16980549845)) (node (node (lf 1294470) (lf 131953073193006) (lf 1294470) (lf 1294470)) (node (lf 132504104607913) (lf 131954818515056) (lf 132504104607913) (lf 132504104607913)) (node (lf 794705) (lf 6493947543058389352456) (lf 794705) (lf 794705)) (lf 9445872513900345000124)) (node (node (lf 981886983818403986) (lf 774711505085333528) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9224227824150620029082) (lf 131955758268528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120999977) (lf 9445471633052583362572) (lf 8120999977) (lf 8120999977)) (lf 3162371)) (node (node (lf 123705863954585) (lf 963862689703329820) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744829) (lf 1112503466297262088) (lf 141300197744829) (lf 141300197744829)) (node (lf 7584211053) (lf 8117360113933724549152) (lf 7584211053) (lf 7584211053)) (lf 3326269))) (node (node (node (lf 73733) (lf 13423018008) (lf 73733) (lf 73733)) (node (lf 163834346553378) (lf 9371810772940340330536) (lf 163834346553378) (lf 163834346553378)) (node (lf 745555) (lf 936845484885434416) (lf 745555) (lf 745555)) (lf 991289)) (node (node (lf 5704687641) (lf 131954281152576) (lf 5704687641) (lf 5704687641)) (node (lf 93091568025198314593337380) (lf 1035953270164340836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709890896033) (lf 6936714436824497684488) (lf 123709890896033) (lf 123709890896033)) (lf 1153061708850118846)) (node (node (lf 33537319477261) (lf 1116987275789402136) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187741) (lf 1117015867252473952) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040943843) (lf 8707854071681992327180) (lf 16040943843) (lf 16040943843)) (lf 3195149)) (node (node (lf 11208532131) (lf 963869286773194780) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545760) (lf 806241099718197260) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8657969201) (lf 8781713116566119088160) (lf 8657969201) (lf 8657969201)) (lf 3293515))) (node (node (node (lf 10134560903) (lf 131951865233436) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488437388) (lf 9150593959243499175976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12839492374438441861204) (lf 1112519962461585468) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114816731)) (node (node (lf 14429642887) (lf 16644751480) (lf 14429642887) (lf 14429642887)) (node (lf 1466535) (lf 7822284277342989189172) (lf 1466535) (lf 1466535)) (node (lf 1876069) (lf 9445579717244617195528) (lf 1876069) (lf 1876069)) (lf 70926889525345)) (node (node (lf 121508719730829) (lf 9150449835259330035736) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401697948) (lf 9298276029010826690656) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139104396091621) (lf 8117306067439661121562) (lf 139104396091621) (lf 139104396091621)) (lf 3326235)) (node (node (lf 125906229436579) (lf 1117010365802020892) (lf 125906229436579) (lf 125906229436579)) (node (lf 876635) (lf 1112519959240359948) (lf 876635) (lf 876635)) (node (lf 1085498367919390896) (lf 8781641061171104284708) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3195229))) (node (node (node (lf 900803497552822404) (lf 136350717116456) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62125695688745) (lf 837768498280611892) (lf 62125695688745) (lf 62125695688745)) (node (lf 1135030266232520916) (lf 1112519965682810988) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224768221)) (node (node (lf 1269787) (lf 139654620758136) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 1008923977160851520) (lf 16711622837) (lf 16711622837)) (node (lf 1892455) (lf 8707556834106585333772) (lf 1892455) (lf 1892455)) (lf 141304224751857)) (node (node (lf 10671579287) (lf 1135024764043100184) (lf 10671579287) (lf 10671579287)) (node (lf 17114325179) (lf 1112466082901360648) (lf 17114325179) (lf 17114325179)) (node (lf 13503521126143666995246) (lf 9445669799132769419290) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3309867)) (node (node (lf 11745435815) (lf 8855193846986918133790) (lf 11745435815) (lf 11745435815)) (node (lf 6107603027) (lf 1071955127940530202) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 8707800054874742849596) (lf 2056403) (lf 2056403)) (lf 3260781)))) (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 97318121808009) (lf 8855247895680004816936) (lf 97318121808009) (lf 97318121808009)) (node (lf 16510541974) (lf 846775147242684452) (lf 16510541974) (lf 16510541974)) (lf 16443416757)) (node (node (lf 1204243) (lf 131953475846196) (lf 1204243) (lf 1204243)) (node (lf 1080969475564880040) (lf 1080980470345105492) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6510223393) (lf 8707556831907562078216) (lf 6510223393) (lf 6510223393)) (lf 2089087)) (node (node (lf 18143888236557) (lf 963862689434894360) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026805) (lf 1080990367828803686) (lf 35738222026805) (lf 35738222026805)) (node (lf 1621361843396968488) (lf 8707655913298387664908) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3293443)) (node (node (lf 123708011454621) (lf 9150341751067296202780) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171377) (lf 1071931485487259656) (lf 106115557171377) (lf 106115557171377)) (node (lf 8657969263) (lf 7674692299359418548256) (lf 8657969263) (lf 8657969263)) (lf 3522881))) (node (node (node (lf 303109) (lf 126454038577176) (lf 303109) (lf 303109)) (node (lf 103915728511117) (lf 1080973873006903336) (lf 103915728511117) (lf 103915728511117)) (node (lf 8255135771) (lf 990890336124108848) (lf 8255135771) (lf 8255135771)) (lf 1153058410315284664)) (node (node (lf 10182981059645553180690) (lf 1753288) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 846777897163571364) (lf 1144040760733057126) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123709823778976) (lf 8781388844198808289288) (lf 123709823778976) (lf 123709823778976)) (lf 70927023841393)) (node (node (lf 6241361933) (lf 963869286504759320) (lf 6241361933) (lf 6241361933)) (node (lf 139100906021037) (lf 1135033564296872038) (lf 139100906021037) (lf 139100906021037)) (node (lf 68727060930661) (lf 9445795892225754628108) (lf 68727060930661) (lf 68727060930661)) (lf 3326221)) (node (node (lf 1351717) (lf 9297969746852769595420) (lf 1351717) (lf 1351717)) (node (lf 15369674953) (lf 936825693676134412) (lf 15369674953) (lf 15369674953)) (node (lf 141303419363565) (lf 8117360116132747804708) (lf 141303419363565) (lf 141303419363565)) (lf 3244369))) (node (node (node (lf 1122313) (lf 11544100904) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 8855464068462118993960) (lf 7449485359) (lf 7449485359)) (node (lf 12839492372788973043740) (lf 1112518864292118608) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2072701)) (node (node (lf 2214797321) (lf 136354475212896) (lf 2214797321) (lf 2214797321)) (node (lf 2023615) (lf 1080981570393604148) (lf 2023615) (lf 2023615)) (node (lf 7852630117) (lf 9445669789237164769288) (lf 7852630117) (lf 7852630117)) (lf 70926621089857)) (node (node (lf 8117414157133615939724) (lf 1026930676404617240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362592315) (lf 9150621013826612281444) (lf 4362592315) (lf 4362592315)) (node (lf 1135039063399416036) (lf 7674638252865355120666) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277089)) (node (node (lf 125906229469349) (lf 9371954881531346681884) (lf 125906229469349) (lf 125906229469349)) (node (lf 1712209) (lf 1112477079225761818) (lf 1712209) (lf 1712209)) (node (lf 1007733) (lf 8117414165925346115632) (lf 1007733) (lf 1007733)) (lf 3342685))) (node (node (node (lf 1155085) (lf 12081004596) (lf 1155085) (lf 1155085)) (node (lf 1369155862660497448) (lf 1135006073687605300) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1135030266232471708) (lf 5682227753418909384712) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224719085)) (node (node (lf 10404369013426501156891) (lf 774704908015468568) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416524441) (lf 8855446067257749012544) (lf 12416524441) (lf 12416524441)) (node (lf 135255904018658) (lf 6493974566855176880140) (lf 135255904018658) (lf 135255904018658)) (lf 141304224686273)) (node (node (lf 35736342749209) (lf 8855464059666025971736) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 1112473779482869768) (lf 1581121) (lf 1581121)) (node (lf 132507192090799) (lf 8781713113267584204826) (lf 132507192090799) (lf 132507192090799)) (lf 3211569)) (node (node (lf 15503581351) (lf 109962706878504) (lf 15503581351) (lf 15503581351)) (node (lf 14295916691) (lf 1112485875721568288) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 8781641074365243818044) (lf 1728691) (lf 1728691)) (lf 3211631)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 828759099802173604) (lf 8855274917277769089064) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8120967193) (lf 1112503468176310308) (lf 8120967193) (lf 8120967193)) (lf 974951)) (node (node (lf 10403111059) (lf 123157785346106) (lf 10403111059) (lf 10403111059)) (node (lf 1482931) (lf 131955758039152) (lf 1482931) (lf 1482931)) (node (lf 6510321697) (lf 6493974564656153624584) (lf 6510321697) (lf 6510321697)) (lf 8523833455)) (node (node (lf 4093878299) (lf 9150341748868272947224) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860085) (lf 1008923978503028820) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315742819) (lf 8117414146134136815628) (lf 7315742819) (lf 7315742819)) (lf 3383707)) (node (node (lf 8265006124671624773784) (lf 117659288174620) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197728433) (lf 1153019920025387016) (lf 141300197728433) (lf 141300197728433)) (node (lf 62129856716849) (lf 9445579730438756728864) (lf 62129856716849) (lf 62129856716849)) (lf 3227975))) (node (node (node (lf 11074117765) (lf 139648178307096) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 8486457129393218813992) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698569883) (lf 1071955129416925232) (lf 14698569883) (lf 14698569883)) (lf 8389615707)) (node (node (lf 10268893331) (lf 16913072252) (lf 10268893331) (lf 10268893331)) (node (lf 1098981675319574692) (lf 1144050656337707128) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1153045214430625952) (lf 8117360100739585015816) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70927023808609)) (node (node (lf 103914654638235) (lf 9297969744653746339864) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557073053) (lf 1144046261109768304) (lf 106115557073053) (lf 106115557073053)) (node (lf 1639378441399517284) (lf 6936696432321592819738) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3277077)) (node (node (lf 10773348921001831055364) (lf 7822284264148849655836) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14228717700) (lf 990868890009886732) (lf 14228717700) (lf 14228717700)) (node (lf 141303419363505) (lf 7674692301558441803812) (lf 141303419363505) (lf 141303419363505)) (lf 3195219))) (node (node (node (lf 9740061028098481635332) (lf 105564391079976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12819243183) (lf 9150620980841263448104) (lf 12819243183) (lf 12819243183)) (node (lf 123709890977949) (lf 1153057308252569680) (lf 123709890977949) (lf 123709890977949)) (lf 70926889361469)) (node (node (lf 88520954929289) (lf 136354743648356) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361316282518) (lf 9298239976024551850036) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15906676963) (lf 8781713103371979554824) (lf 15906676963) (lf 15906676963)) (lf 116061638510497148122693696)) (node (node (lf 18144022454295) (lf 963886878691065880) (lf 18144022454295) (lf 18144022454295)) (node (lf 8523341871) (lf 9372026979807314968678) (lf 8523341871) (lf 8523341871)) (node (lf 1135039063399366828) (lf 9445525683944693301274) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3227941)) (node (node (lf 125906229436549) (lf 8855473069064303984668) (lf 125906229436549) (lf 125906229436549)) (node (lf 184725470445649) (lf 846775146571595802) (lf 184725470445649) (lf 184725470445649)) (node (lf 2007267) (lf 8781587024572645507120) (lf 2007267) (lf 2007267)) (lf 3277151))) (node (node (node (lf 147336437276676) (lf 1753260) (lf 147336437276676) (lf 147336437276676)) (node (lf 106114751783085) (lf 1135009372222488634) (lf 106114751783085) (lf 106114751783085)) (node (lf 192420978049054) (lf 6936606350433440595976) (lf 192420978049054) (lf 192420978049054)) (lf 141304224653501)) (node (node (lf 120407194837147) (lf 963856092365029400) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 9150620994035402981440) (lf 1531963) (lf 1531963)) (node (lf 7584145509) (lf 8707583855704349605900) (lf 7584145509) (lf 7584145509)) (lf 141303956119745)) (node (node (lf 87046201075363972919820312) (lf 9150666008041444212760) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 70922862567457) (lf 1112479277041090568) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407411994799) (lf 6936714450018637217824) (lf 131407411994799) (lf 131407411994799)) (lf 3359031)) (node (node (lf 22542605918217) (lf 1026915284315570216) (lf 22542605918217) (lf 22542605918217)) (node (lf 981902380739747986) (lf 936847139521822752) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8389566549) (lf 9445723872015111913552) (lf 8389566549) (lf 8389566549)) (lf 3309935)))) (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (node (lf 828759099802157192) (lf 8412580081105698816040) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1794139) (lf 1112519960850972708) (lf 1794139) (lf 1794139)) (lf 2023639)) (node (node (lf 3557007379) (lf 13423345728) (lf 3557007379) (lf 3557007379)) (node (lf 1482805) (lf 1080987067414872160) (lf 1482805) (lf 1482805)) (node (lf 6510223393) (lf 8707583853505326350344) (lf 6510223393) (lf 6510223393)) (lf 141304358887615)) (node (node (lf 51131384569883) (lf 117659288141848) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810909) (lf 8412724220483030745172) (lf 68723570810909) (lf 68723570810909)) (node (lf 1007723) (lf 8117504218126684389388) (lf 1007723) (lf 1007723)) (lf 3260681)) (node (node (lf 1335331) (lf 7084333436405832597532) (lf 1335331) (lf 1335331)) (node (lf 141300197695649) (lf 806232303625043980) (lf 141300197695649) (lf 141300197695649)) (node (lf 70926084186193) (lf 9445669802431304302624) (lf 70926084186193) (lf 70926084186193)) (lf 3162443))) (node (node (node (lf 73735) (lf 102265050841116) (lf 73735) (lf 73735)) (node (lf 1062952877965025444) (lf 1035945573314510888) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 68725987057749) (lf 990895284127760444) (lf 68725987057749) (lf 68725987057749)) (lf 16980599019)) (node (node (lf 10671546515) (lf 131955623329876) (lf 10671546515) (lf 10671546515)) (node (lf 1515687) (lf 9372026949020989390894) (lf 1515687) (lf 1515687)) (node (lf 15772475619) (lf 7674692286165279014920) (lf 15772475619) (lf 15772475619)) (lf 70927023611969)) (node (node (lf 121508719730843) (lf 9371783742546483036184) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971885) (lf 9150621011627589025888) (lf 139100905971885) (lf 139100905971885)) (node (lf 132507057873069) (lf 8781370839695903424538) (lf 132507057873069) (lf 132507057873069)) (lf 3195163)) (node (node (lf 99517145063587) (lf 9298023790048298139676) (lf 99517145063587) (lf 99517145063587)) (node (lf 2670598) (lf 1062947927746248716) (lf 2670598) (lf 2670598)) (node (lf 132507057660081) (lf 8707800041680603316260) (lf 132507057660081) (lf 132507057660081)) (lf 3227993))) (node (node (node (lf 92919001325701) (lf 123156577386536) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040583343) (lf 9372026945722454507560) (lf 16040583343) (lf 16040583343)) (node (lf 139103322218709) (lf 1112519964609069148) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792889672658288700)) (node (node (lf 101165808427158) (lf 136355548954736) (lf 101165808427158) (lf 101165808427158)) (node (lf 8120639513) (lf 9150449853951027707962) (lf 8120639513) (lf 8120639513)) (node (lf 134706081079461) (lf 6493947545257412608012) (lf 134706081079461) (lf 134706081079461)) (lf 141304358969585)) (node (node (lf 10805829787) (lf 1008923974476496920) (lf 10805829787) (lf 10805829787)) (node (lf 12953575583) (lf 9372063014101892137072) (lf 12953575583) (lf 12953575583)) (node (lf 62129856897071) (lf 9445579727140221845530) (lf 62129856897071) (lf 62129856897071)) (lf 3162411)) (node (node (lf 8412526037914533249156) (lf 9372026939125384740892) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 131956429430984) (lf 1112503467505221658) (lf 131956429430984) (lf 131956429430984)) (node (lf 2023651) (lf 9445723854422925869104) (lf 2023651) (lf 2023651)) (lf 3309929))) (node (node (node (lf 11544002701) (lf 16644407416) (lf 11544002701) (lf 11544002701)) (node (lf 132504104607919) (lf 1135012670757371968) (lf 132504104607919) (lf 132504104607919)) (node (lf 794717) (lf 8781280757807751200776) (lf 794717) (lf 794717)) (lf 139104664395965)) (node (node (lf 120409073901723) (lf 8855139800492854706200) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559963) (lf 9298276011418640646208) (lf 105016045559963) (lf 105016045559963)) (node (lf 7584145449) (lf 7674584201973245181964) (lf 7584145449) (lf 7584145449)) (lf 9482770506747171569856)) (node (node (lf 88521357631641) (lf 774711505353768988) (lf 88521357631641) (lf 88521357631641)) (node (lf 96718788228421268288241696) (lf 846775145363636232) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1144046262788374702) (lf 8781388857392947822624) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3391803)) (node (node (lf 3825541157) (lf 1135001675372658728) (lf 3825541157) (lf 3825541157)) (node (lf 7852499029) (lf 1112510064977739808) (lf 7852499029) (lf 7852499029)) (node (lf 16712114405) (lf 9445795936206219739228) (lf 16712114405) (lf 16712114405)) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 92919941079177) (lf 6862999535715749363752) (lf 92919941079177) (lf 92919941079177)) (node (lf 16510542034) (lf 1153019921635999776) (lf 16510542034) (lf 16510542034)) (lf 16980549813)) (node (node (lf 1425542) (lf 102266661453876) (lf 1425542) (lf 1425542)) (node (lf 864788446912544936) (lf 136352865026168) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1056865) (lf 6936669400828223897608) (lf 1056865) (lf 1056865)) (lf 9445872513899808129212)) (node (node (lf 981886983952621714) (lf 6862945483724127797272) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1126003273486450842) (lf 136353804779640) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8121098281) (lf 6936768482219049484300) (lf 8121098281) (lf 8121098281)) (lf 3195139)) (node (node (lf 123708011454623) (lf 8412471988117571960860) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 990890333439754248) (lf 106115691323553) (lf 106115691323553)) (node (lf 70926084202605) (lf 8707655924293503942688) (lf 70926084202605) (lf 70926084202605)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 116558433779736) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511141) (lf 117661167321128) (lf 103915728511141) (lf 103915728511141)) (node (lf 1007707) (lf 936847140595564592) (lf 1007707) (lf 1007707)) (lf 141303956283577)) (node (node (lf 5704687645) (lf 136352327729216) (lf 5704687645) (lf 5704687645)) (node (lf 103916265447589) (lf 1117018063457157220) (lf 103916265447589) (lf 103916265447589)) (node (lf 141302345474209) (lf 7674584199774221926408) (lf 141302345474209) (lf 141302345474209)) (lf 1148555360443678910)) (node (node (lf 51129505521677) (lf 1135001674298916888) (lf 51129505521677) (lf 51129505521677)) (node (lf 139101174472891) (lf 1144037465016746080) (lf 139101174472891) (lf 139101174472891)) (node (lf 16846282987) (lf 8781641047976964751372) (lf 16846282987) (lf 16846282987)) (lf 3244301)) (node (node (lf 15235063971) (lf 8412526031313100505116) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595480224) (lf 1112485874379390988) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7583965233) (lf 9445795903220870905888) (lf 7583965233) (lf 7583965233)) (lf 3342667))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 9298167911833444024360) (lf 1433647) (lf 1433647)) (node (lf 12839366271999406669852) (lf 990906279244038224) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114816699)) (node (node (lf 7895918115861830975622) (lf 125359358771296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466519) (lf 8265006135112823734324) (lf 1466519) (lf 1466519)) (node (lf 7315693667) (lf 8117504215927661133832) (lf 7315693667) (lf 7315693667)) (lf 70926889525313)) (node (node (lf 846764701413228684) (lf 9371810764144247308312) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9298023808194401632412) (lf 9372063005305799114848) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 132507057823917) (lf 8707601877799440515098) (lf 132507057823917) (lf 132507057823917)) (lf 3178785)) (node (node (lf 99517413531813) (lf 1135024764311535644) (lf 99517413531813) (lf 99517413531813)) (node (lf 22146793562) (lf 1153019920293822476) (lf 22146793562) (lf 22146793562)) (node (lf 9445818464107209818288) (lf 8781713118765142343716) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3244381))) (node (node (node (lf 900812293645844612) (lf 138549740404776) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62126769446959) (lf 864790096044884020) (lf 62126769446959) (lf 62126769446959)) (node (lf 1008927827197329564) (lf 1153051258992459884) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304224768189)) (node (node (lf 32437673631771) (lf 139654889193596) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526441) (lf 1035945574925123648) (lf 12953526441) (lf 12953526441)) (node (lf 843875) (lf 8781343810401557757964) (lf 843875) (lf 843875)) (lf 141304224751841)) (node (node (lf 12819095707) (lf 9298167903037351002136) (lf 12819095707) (lf 12819095707)) (node (lf 12819226783) (lf 693629112828510216) (lf 12819226783) (lf 12819226783)) (node (lf 13503584177088541573166) (lf 8707854079378573721626) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3326251)) (node (node (lf 15503532199) (lf 783720904437121064) (lf 15503532199) (lf 15503532199)) (node (lf 1522266157712302098) (lf 1153019921233346586) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 2056371) (lf 8781587031169715273788) (lf 2056371) (lf 2056371)) (lf 3309933)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 101716168319113) (lf 9297969753449839362088) (lf 101716168319113) (lf 101716168319113)) (node (lf 8120967253) (lf 936838887815667748) (lf 8120967253) (lf 8120967253)) (lf 9298276040562678857908)) (node (node (lf 188435) (lf 136351522422836) (lf 188435) (lf 188435)) (node (lf 1080969475564863656) (lf 1117009267364134996) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8657838113) (lf 8781343808202534502408) (lf 8657838113) (lf 8657838113)) (lf 8658083963)) (node (node (lf 33537319477275) (lf 8412471985918548705304) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026781) (lf 1117019164847833190) (lf 35738222026781) (lf 35738222026781)) (node (lf 1621361844068057128) (lf 8781442889593360089100) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3318163)) (node (node (lf 123708011454617) (lf 810742501396086812) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557171361) (lf 1071955126732570632) (lf 106115557171361) (lf 106115557171361)) (node (lf 7584211025) (lf 8117414157129253093408) (lf 7584211025) (lf 7584211025)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 131951596797976) (lf 9463472261) (lf 9463472261)) (node (lf 130304812916909) (lf 1117002670025932840) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832853203) (lf 1062946276330856496) (lf 14832853203) (lf 14832853203)) (lf 136905708437688)) (node (node (lf 10182981059645553131524) (lf 15034024032) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 9002857885867424759972) (lf 1117024660526923888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140752589652128) (lf 9445471630853560107016) (lf 140752589652128) (lf 140752589652128)) (lf 70927023841377)) (node (node (lf 6241624093) (lf 8412526029114077249560) (lf 6241624093) (lf 6241624093)) (node (lf 139100906021021) (lf 1144040763551629414) (lf 139100906021021) (lf 139100906021021)) (node (lf 13429788193594314408036) (lf 9445804899425009385484) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178773)) (node (node (lf 55528894308389) (lf 7084387479601361141788) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295834757) (lf 936847138179645452) (lf 14295834757) (lf 14295834757)) (node (lf 132507192107217) (lf 8707655926492527198244) (lf 132507192107217) (lf 132507192107217)) (lf 3260753))) (node (node (node (lf 9740061028098481635332) (lf 95668786282536) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449600047) (lf 9150611973642008690728) (lf 7449600047) (lf 7449600047)) (node (lf 12839492374438441811996) (lf 1071971072536854608) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926889607261)) (node (node (lf 270361) (lf 138553498501216) (lf 270361) (lf 270361)) (node (lf 1368215) (lf 9298167918430513791028) (lf 1368215) (lf 1368215)) (node (lf 7315693605) (lf 8707854069482969071624) (lf 7315693605) (lf 7315693605)) (lf 70926620958785)) (node (node (lf 990895282651873420) (lf 1035937875659374616) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 9150666049822886068324) (lf 4362592303) (lf 4362592303)) (node (lf 1080994218402152620) (lf 8117360110635189665818) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3326241)) (node (node (lf 125905424130181) (lf 8855464061865049227292) (lf 125905424130181) (lf 125905424130181)) (node (lf 184725470445649) (lf 806234503587856410) (lf 184725470445649) (lf 184725470445649)) (node (lf 111830139851395718072385586) (lf 8707709976285125509168) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3162463))) (node (node (node (lf 147336437276676) (lf 12483657786) (lf 147336437276676) (lf 147336437276676)) (node (lf 1369155863667154990) (lf 864793394579767354) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8523620443) (lf 5903588682303826657288) (lf 8523620443) (lf 8523620443)) (lf 141304224719069)) (node (node (lf 10404369013426366930962) (lf 6641530511643681980440) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711622825) (lf 9150593972437638709312) (lf 16711622825) (lf 16711622825)) (node (lf 1108016365720846502) (lf 6936696424625011425292) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 141304224555201)) (node (node (lf 53330676293661) (lf 9150611964845915668504) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222010401) (lf 806232303356608520) (lf 35738222010401) (lf 35738222010401)) (node (lf 140203907735783) (lf 9445795899922336022554) (lf 140203907735783) (lf 140203907735783)) (lf 3244337)) (node (node (lf 15503515783) (lf 954857690277511208) (lf 15503515783) (lf 15503515783)) (node (lf 14698602707) (lf 846775146974248992) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 9445723861019995635772) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3244399)))) (node (node (node (node (lf 1335429) (lf 3309953) (lf 1335429) (lf 1335429)) (node (lf 792726454291169416) (lf 9297996775047603634216) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 189124053827668) (lf 990890335318802468) (lf 189124053827668) (lf 189124053827668)) (lf 2040055)) (node (node (lf 14161207443) (lf 125356808634426) (lf 14161207443) (lf 14161207443)) (node (lf 1532083) (lf 136353804550264) (lf 1532083) (lf 1532083)) (node (lf 53332555735073) (lf 6936696422425988169736) (lf 53332555735073) (lf 53332555735073)) (lf 115457138711704186634747966)) (node (node (lf 6241361947) (lf 810742501127651352) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860061) (lf 1035945576267300948) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255283307) (lf 8707709956493916209164) (lf 8255283307) (lf 8255283307)) (lf 3178761)) (node (node (lf 1008911880453079196) (lf 1008900885000749084) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197728417) (lf 1153057303420731400) (lf 141300197728417) (lf 141300197728417)) (node (lf 8657969261) (lf 8117504229121800667168) (lf 8657969261) (lf 8657969261)) (lf 3260743))) (node (node (node (lf 1155205) (lf 92369446043676) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 9150539916047970631720) (lf 130303739076749) (lf 130303739076749)) (node (lf 16846119067) (lf 1112519961656279088) (lf 16846119067) (lf 16846119067)) (lf 8389615675)) (node (node (lf 10671562903) (lf 17047289982) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123072213014) (lf 1144052855360962684) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15504023779) (lf 8707655911099364409352) (lf 15504023779) (lf 15504023779)) (lf 70927023808577)) (node (node (lf 121506840682651) (lf 9371756720948718764056) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472877) (lf 1144050659156279416) (lf 139101174472877) (lf 139101174472877)) (node (lf 1639378441600868452) (lf 7674566195271317061658) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3293461)) (node (node (lf 10773348927598900822020) (lf 8265006121918684200988) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15302459524) (lf 990890333708189708) (lf 15302459524) (lf 15302459524)) (node (lf 132507191877809) (lf 8117414159328276348964) (lf 132507191877809) (lf 132507191877809)) (lf 3277139))) (node (node (node (lf 1188972293469052932) (lf 13423149096) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 131404458762415) (lf 9298194933431208296488) (lf 131404458762415) (lf 131404458762415)) (node (lf 139103053766869) (lf 1062970470351863900) (lf 139103053766869) (lf 139103053766869)) (lf 68726792364093)) (node (node (lf 101715631349897) (lf 138553766936676) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515577) (lf 9372026952319524274228) (lf 1515577) (lf 1515577)) (node (lf 130307497681061) (lf 9445795890026731372552) (lf 130307497681061) (lf 130307497681061)) (lf 116061638501487749844697152)) (node (node (lf 34636831121435) (lf 8486457120597125791768) (lf 34636831121435) (lf 34636831121435)) (node (lf 8523341855) (lf 9298276032309361573990) (lf 8523341855) (lf 8523341855)) (node (lf 1957999) (lf 7674692296060883664922) (lf 1957999) (lf 1957999)) (lf 3260709)) (node (node (lf 6641602578041397330052) (lf 9150620974244193681436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 184725470445649) (lf 936833390257528858) (lf 184725470445649) (lf 184725470445649)) (node (lf 2007251) (lf 9445669811227397324848) (lf 2007251) (lf 2007251)) (lf 3318163))) (node (node (node (lf 94568470126724) (lf 15302230116) (lf 94568470126724) (lf 94568470126724)) (node (lf 132503030849709) (lf 1008911881190768704) (lf 132503030849709) (lf 132503030849709)) (node (lf 1576329145255411742) (lf 7674476113383164837896) (lf 1576329145255411742) (lf 1576329145255411742)) (lf 141304224522429)) (node (node (lf 120409073885339) (lf 8264843990133075312664) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124059) (lf 9150666030031676768320) (lf 4094124059) (lf 4094124059)) (node (lf 8121016421) (lf 8781370831999322030092) (lf 8121016421) (lf 8121016421)) (lf 141303419248833)) (node (node (lf 10625756967207516225564) (lf 9298239960631389061144) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35737953509409) (lf 806241099449761800) (lf 35737953509409) (lf 35737953509409)) (node (lf 140203773485231) (lf 7674584212968361459744) (lf 140203773485231) (lf 140203773485231)) (lf 3408183)) (node (node (lf 26940786647049) (lf 1035922483570327592) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 936836691409895456) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 8781713142954398154832) (lf 8389566517) (lf 8389566517)) (lf 3342703)))) (node (node (node (node (lf 89070240841860) (lf 11543969816) (lf 89070240841860) (lf 89070240841860)) (node (lf 163831125229602) (lf 8855301938875533361192) (lf 163831125229602) (lf 163831125229602)) (node (lf 761947) (lf 1153019921904435236) (lf 761947) (lf 761947)) (lf 2039929)) (node (node (lf 5704687635) (lf 116561118134336) (lf 5704687635) (lf 5704687635)) (node (lf 4094107701) (lf 1117015864433901664) (lf 4094107701) (lf 4094107701)) (node (lf 8657838113) (lf 8781370829800298774536) (lf 8657838113) (lf 8657838113)) (lf 1153061709118619886)) (node (node (lf 2214830093) (lf 1008900884732313624) (lf 2214830093) (lf 2214830093)) (node (lf 11658630518499585720348) (lf 9298185950421209350228) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16040960235) (lf 8707800028486463782924) (lf 16040960235) (lf 16040960235)) (lf 3293449)) (node (node (lf 303139) (lf 8855220867485170778140) (lf 303139) (lf 303139)) (node (lf 141300197630113) (lf 1112477078286237708) (lf 141300197630113) (lf 141300197630113)) (node (lf 70926084186161) (lf 8707854082677108604960) (lf 70926084186161) (lf 70926084186161)) (lf 3195211))) (node (node (node (lf 188423) (lf 105563585773596) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 1080981569588297768) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332555767837) (lf 1112510066856788028) (lf 53332555767837) (lf 53332555767837)) (lf 16980599003)) (node (node (lf 14429642899) (lf 15034138720) (lf 14429642899) (lf 14429642899)) (node (lf 1515671) (lf 8264979113515059462196) (lf 1515671) (lf 1515671)) (node (lf 15504007331) (lf 8117414143935113560072) (lf 15504007331) (lf 15504007331)) (lf 70926889590897)) (node (node (lf 103914654638221) (lf 7822284261949826400280) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905906333) (lf 9150666047623862812768) (lf 139100905906333) (lf 139100905906333)) (node (lf 139104127639781) (lf 9445453626350655242266) (lf 139104127639781) (lf 139104127639781)) (lf 3244315)) (node (node (lf 125905424130211) (lf 8412670146501176623132) (lf 125905424130211) (lf 125905424130211)) (node (lf 21878325254) (lf 1112518859728715788) (lf 21878325254) (lf 21878325254)) (node (lf 141303419117745) (lf 8781587017975575740452) (lf 141303419117745) (lf 141303419117745)) (lf 3277145))) (node (node (node (lf 110511187370117) (lf 125355600674856) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176731410598) (lf 9298275998224501112872) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 123709890928797) (lf 1153042462899437660) (lf 123709890928797) (lf 123709890928797)) (lf 114852675792889672121417788)) (node (node (lf 101165338640520) (lf 138554572243056) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526453) (lf 9298023806540972556346) (lf 12953526453) (lf 12953526453)) (node (lf 15906676901) (lf 6936669403027247153164) (lf 15906676901) (lf 15906676901)) (lf 141304358969569)) (node (node (lf 105014166282395) (lf 1035945572240769048) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114341567) (lf 9372081028500401651824) (lf 17114341567) (lf 17114341567)) (node (lf 69826572574767) (lf 8117504225823265783834) (lf 69826572574767) (lf 69826572574767)) (lf 3195179)) (node (node (lf 8412526040113556504708) (lf 9298275991627431346204) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15034097864) (lf 990890334647713818) (lf 15034097864) (lf 15034097864)) (node (lf 2023635) (lf 8781713125362212110384) (lf 2023635) (lf 2023635)) (lf 3178861))) (node (node (node (lf 94568470126724) (lf 16912842876) (lf 94568470126724) (lf 94568470126724)) (node (lf 106114751766697) (lf 1144019870012129344) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510321745) (lf 9445363544462503018504) (lf 6510321745) (lf 6510321745)) (lf 139104127525053)) (node (node (lf 837756402579759250) (lf 9150287705672744402968) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 138001394393243) (lf 9372062987713613070400) (lf 138001394393243) (lf 138001394393243)) (node (lf 8121016361) (lf 8117306059743079727116) (lf 8121016361) (lf 8121016361)) (lf 9482770506746634698944)) (node (node (lf 106113677910173) (lf 6420223628153316507676) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268019740704) (lf 846751504722788360) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1144046262788341934) (lf 9445471644047699640352) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3178813)) (node (node (lf 2751766537) (lf 1144008874627416104) (lf 2751766537) (lf 2751766537)) (node (lf 761941) (lf 1062947929088426016) (lf 761941) (lf 761941)) (node (lf 16712114389) (lf 9445804943405474496604) (lf 16712114389) (lf 16712114389)) (lf 3424627))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (node (lf 97318121824393) (lf 7084360464600666636328) (lf 97318121824393) (lf 97318121824393)) (node (lf 135254360342678) (lf 1153057305031344160) (lf 135254360342678) (lf 135254360342678)) (lf 16443547861)) (node (node (lf 1425566) (lf 105565196386356) (lf 1425566) (lf 1425566)) (node (lf 1080961229026328744) (lf 117661972660308) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 794657) (lf 7674539163777948139528) (lf 794657) (lf 794657)) (lf 9335178535360133824700)) (node (node (lf 1286173) (lf 900812294651707416) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 1035953272043389028) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1621361844068073572) (lf 7674638245168773726220) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3227907)) (node (node (lf 106113677893785) (lf 8486258964412544385052) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744817) (lf 1062947927477813256) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129856946257) (lf 8781442900588476366880) (lf 62129856946257) (lf 62129856946257)) (lf 3375425))) (node (node (node (lf 106501) (lf 14362542104) (lf 106501) (lf 106501)) (node (lf 97318390243469) (lf 1026930677478359080) (lf 97318390243469) (lf 97318390243469)) (node (lf 745499) (lf 936845487502917680) (lf 745499) (lf 745499)) (lf 140754200477940)) (node (node (lf 10182836931263069306884) (lf 138551351017536) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 134702591025317) (lf 1144039661221429348) (lf 134702591025317) (lf 134702591025317)) (node (lf 141302345375905) (lf 8117306057544056471560) (lf 141302345375905) (lf 141302345375905)) (lf 2105473)) (node (node (lf 51131384602653) (lf 6862999526919656341528) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399665325) (lf 1080990368768327782) (lf 103916399665325) (lf 103916399665325)) (node (lf 1126030764565946594) (lf 9445723834631716569100) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3260685)) (node (node (lf 15235080355) (lf 8855247889082935050268) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933327044768) (lf 846775145632071692) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70926083956785) (lf 9445804910420125663264) (lf 70926083956785) (lf 70926083956785)) (lf 3178833))) (node (node (node (lf 1237127) (lf 139648446742556) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 9371954888128416448552) (lf 3288719399) (lf 3288719399)) (node (lf 105181121531399715726983196) (lf 1112510068198965328) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 16846250171)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (node (lf 1564839) (lf 8855301945472603127860) (lf 1564839) (lf 1564839)) (node (lf 6778806309) (lf 8707800026287440527368) (lf 6778806309) (lf 6778806309)) (lf 70926889394241)) (node (node (lf 990879889489084556) (lf 117661167190040) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9298010295745849426076) (lf 9372081019704308629600) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 139104396091565) (lf 8781388854094412939290) (lf 139104396091565) (lf 139104396091565)) (lf 3211553)) (node (node (lf 95119098552453) (lf 8412724189696705167388) (lf 95119098552453) (lf 95119098552453)) (node (lf 1925339) (lf 1153057303689166860) (lf 1925339) (lf 1925339)) (node (lf 1153054011731607728) (lf 9445795905419894161444) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3277149))) (node (node (node (lf 900812294652502150) (lf 139649252048936) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62126769446953) (lf 1008905284121002036) (lf 62126769446953) (lf 62126769446953)) (node (lf 1135030266232520860) (lf 1153052358504087662) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139105067180253)) (node (node (lf 10404224882845128286226) (lf 5829873772398985314328) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953526425) (lf 1080981571198910528) (lf 12953526425) (lf 12953526425)) (node (lf 909415) (lf 9445426597056309575692) (lf 909415) (lf 909415)) (lf 141304224751809)) (node (node (lf 855771900802187414) (lf 9371954879332323426328) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 17114325167) (lf 806229004821676040) (lf 17114325167) (lf 17114325167)) (node (lf 13503584176538450182190) (lf 8781641055673546145818) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3440943)) (node (node (lf 11745419427) (lf 810742502201393192) (lf 11745419427) (lf 11745419427)) (node (lf 14430150867) (lf 806234503990509600) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 9445669817824467091516) (lf 1859795) (lf 1859795)) (lf 3342701)))) (node (node (node (node (lf 1161947396767268868) (lf 3359103) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 101716705222793) (lf 7084387486198430908456) (lf 101716705222793) (lf 101716705222793)) (node (lf 6510256153) (lf 936847139790258212) (lf 6510256153) (lf 6510256153)) (lf 991351)) (node (node (lf 221203) (lf 138550545711156) (lf 221203) (lf 221203)) (node (lf 434227) (lf 123159665016928) (lf 434227) (lf 434227)) (node (lf 6510321745) (lf 9445426594857286320136) (lf 6510321745) (lf 6510321745)) (lf 8658083951)) (node (node (lf 51129505521691) (lf 8486258962213521129496) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311931) (lf 1117024662405972080) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925227) (lf 9445525676248111906828) (lf 1925227) (lf 1925227)) (lf 3326211)) (node (node (lf 864779649745649816) (lf 837764099160358940) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197728441) (lf 1071931486091722760) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584210993) (lf 8707709967489032486944) (lf 7584210993) (lf 7584210993)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 136349643374616) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 1135017068535447592) (lf 130304007577741) (lf 130304007577741)) (node (lf 16846135515) (lf 1062947930162167856) (lf 16846135515) (lf 16846135515)) (lf 140754200477880)) (node (node (lf 10182981059645553180676) (lf 16107765872) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1098981675520925874) (lf 1144046258291196016) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1153045214430625952) (lf 6936768480020026228744) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70927023841345)) (node (node (lf 51131384569869) (lf 8486313005409049673752) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557138605) (lf 1117024663345496176) (lf 106115557138605) (lf 106115557138605)) (node (lf 1639371844329750628) (lf 6051252716781923729434) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3195157)) (node (node (lf 10773132748219717271556) (lf 8412553052910864777244) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15369576581) (lf 936825696293617676) (lf 15369576581) (lf 15369576581)) (node (lf 132507192107185) (lf 8781442902787499622436) (lf 132507192107185) (lf 132507192107185)) (lf 3293521))) (node (node (node (lf 1188963496369373188) (lf 98967321215016) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11142328850567662002214) (lf 9371972902526925963304) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 123709890978005) (lf 1112519963803762768) (lf 123709890978005) (lf 123709890978005)) (lf 70926889492573)) (node (node (lf 204809) (lf 139653010145376) (lf 204809) (lf 204809)) (node (lf 2023591) (lf 8855473082258443518004) (lf 2023591) (lf 2023591)) (node (lf 7852564517) (lf 8781641045777941495816) (lf 7852564517) (lf 7852564517)) (lf 70926084087873)) (node (node (lf 990895282853224588) (lf 1080973871933161496) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523358271) (lf 9372026978707803340900) (lf 8523358271) (lf 8523358271)) (node (lf 1135039063399415980) (lf 8707655920994969059354) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3178789)) (node (node (lf 99517413499013) (lf 9150611967044938924060) (lf 99517413499013) (lf 99517413499013)) (node (lf 22549364817) (lf 806241100657721370) (lf 22549364817) (lf 22549364817)) (node (lf 2023669) (lf 8117504237917893689392) (lf 2023669) (lf 2023669)) (lf 3211615))) (node (node (node (lf 17985282052) (lf 12886310976) (lf 17985282052) (lf 17985282052)) (node (lf 1369155863667154984) (lf 1008908582655885370) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8523620383) (lf 6051162634893771505672) (lf 8523620383) (lf 8523620383)) (lf 141304224719037)) (node (node (lf 87421711769747) (lf 6862891440528599253016) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622809) (lf 9298167925027583557696) (lf 16711622809) (lf 16711622809)) (node (lf 135255434215590) (lf 7674566187574735667212) (lf 135255434215590) (lf 135255434215590)) (lf 141303956250849)) (node (node (lf 10625612834976808796184) (lf 8855473066865280729112) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221944865) (lf 1112477078017802248) (lf 35738221944865) (lf 35738221944865)) (node (lf 132507192058031) (lf 9445804907121590779930) (lf 132507192058031) (lf 132507192058031)) (lf 3309873)) (node (node (lf 8486285992611741450374) (lf 117659288272936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430134419) (lf 1112492472791433248) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 8707854109065387671632) (lf 8389599349) (lf 8389599349)) (lf 3260783)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 7822284270745919422504) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 189122443116568) (lf 1062947929356861476) (lf 189122443116568) (lf 189122443116568)) (lf 2089207)) (node (node (lf 14161240211) (lf 136351925076026) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 139652339433598) (lf 1466531) (lf 1466531)) (node (lf 70925010313249) (lf 7674566185375712411656) (lf 70925010313249) (lf 70925010313249)) (lf 141304358985967)) (node (node (lf 33537051025421) (lf 864785696656195608) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977629) (lf 1080981572541087828) (lf 35738221977629) (lf 35738221977629)) (node (lf 893035) (lf 8781496932788888633356) (lf 893035) (lf 893035)) (lf 3211529)) (node (node (lf 1008911880453079192) (lf 1080958479038808092) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115288670369) (lf 806229005090111500) (lf 106115288670369) (lf 106115288670369)) (node (lf 7584194641) (lf 8707800039481580060704) (lf 7584194641) (lf 7584194641)) (lf 3293511))) (node (node (node (lf 1351813) (lf 11544002588) (lf 1351813) (lf 1351813)) (node (lf 130304812884109) (lf 1008923975550238760) (lf 130304812884109) (lf 130304812884109)) (node (lf 1126020867820241050) (lf 936852088599216188) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 8523833451)) (node (node (lf 10268893319) (lf 14363033684) (lf 10268893319) (lf 10268893319)) (node (lf 1515699) (lf 8265006131814288850990) (lf 1515699) (lf 1515699)) (node (lf 15772459235) (lf 8781442887394336833544) (lf 15772459235) (lf 15772459235)) (lf 70927023743073)) (node (node (lf 103914386186381) (lf 8264979098121896673304) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472861) (lf 8855464099248444571744) (lf 139101174472861) (lf 139101174472861)) (node (lf 132507057873125) (lf 8117288053041151606810) (lf 132507057873125) (lf 132507057873125)) (lf 3326229)) (node (node (lf 10773348927599102173188) (lf 8855301932278463594524) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 15302557828) (lf 990868891822161932) (lf 15302557828) (lf 15302557828)) (node (lf 141303419347153) (lf 8781496945983028166692) (lf 141303419347153) (lf 141303419347153)) (lf 3178841))) (node (node (node (lf 92919001325703) (lf 116559507521576) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040468655) (lf 9371981909726180720680) (lf 16040468655) (lf 16040468655)) (node (lf 121510733455517) (lf 1112518865097424988) (lf 121510733455517) (lf 121510733455517)) (lf 114852675792889672658419804)) (node (node (lf 828750302635278472) (lf 131956831289446) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543157) (lf 8265006138411358617658) (lf 4362543157) (lf 4362543157)) (node (lf 15369789605) (lf 9445804897225986129928) (lf 15369789605) (lf 15369789605)) (lf 141304359002353)) (node (node (lf 2214846491) (lf 8855392002071987912728) (lf 2214846491) (lf 2214846491)) (node (lf 12953575611) (lf 9372063008604333998182) (lf 12953575611) (lf 12953575611)) (node (lf 69826572574827) (lf 8117414153830718210074) (lf 69826572574827) (lf 69826572574827)) (lf 3309861)) (node (node (lf 8412526040113757855906) (lf 9150666010240467468316) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 184725470445649) (lf 936847139119169562) (lf 184725470445649) (lf 184725470445649)) (node (lf 2007219) (lf 8707854091473201627184) (lf 2007219) (lf 2007219)) (lf 3342687))) (node (node (node (lf 10470137988) (lf 15436447846) (lf 10470137988) (lf 10470137988)) (node (lf 106114751783081) (lf 1080969475228827712) (lf 106114751783081) (lf 106114751783081)) (node (lf 192422991364126) (lf 8117197971152999383048) (lf 192422991364126) (lf 192422991364126)) (lf 139104664527069)) (node (node (lf 102815008776339) (lf 8412417942723020161048) (lf 102815008776339) (lf 102815008776339)) (node (lf 8254890043) (lf 9298239982621621616704) (lf 8254890043) (lf 8254890043)) (node (lf 6913040425) (lf 9445453618654073847820) (lf 6913040425) (lf 6913040425)) (lf 9482770506747171700960)) (node (node (lf 10625756967207516225560) (lf 9372026936926361485336) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862469153) (lf 1112485874110955528) (lf 70922862469153) (lf 70922862469153)) (node (lf 1144046262788374758) (lf 8117306070738196004896) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3424567)) (node (node (lf 3288670245) (lf 1080958479844114472) (lf 3288670245) (lf 3288670245)) (node (lf 6241820755) (lf 1112503467907874848) (lf 6241820755) (lf 6241820755)) (node (lf 7852433461) (lf 9445795929609149972560) (lf 7852433461) (lf 7852433461)) (lf 3408241)))) (node (node (node (node (lf 1089541) (lf 95667712540696) (lf 1089541) (lf 1089541)) (node (lf 163834346455074) (lf 9150449844055423057960) (lf 163834346455074) (lf 163834346455074)) (node (lf 8255152219) (lf 1153057305299779620) (lf 8255152219) (lf 8255152219)) (lf 991349)) (node (node (lf 3557007385) (lf 123158187999296) (lf 3557007385) (lf 3557007385)) (node (lf 3825639461) (lf 1135030262943416416) (lf 3825639461) (lf 3825639461)) (node (lf 70925010214945) (lf 9445453616455050592264) (lf 70925010214945) (lf 70925010214945)) (lf 9445881521099734106302)) (node (node (lf 4093911069) (lf 1026915283241828376) (lf 4093911069) (lf 4093911069)) (node (lf 11658900736126696767516) (lf 1035951073959657568) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15906726115) (lf 8781587004781436207116) (lf 15906726115) (lf 15906726115)) (lf 3326217)) (node (node (lf 319523) (lf 6862999529118679597084) (lf 319523) (lf 319523)) (node (lf 7121298999747529801888) (lf 806234502648332300) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129722499121) (lf 8781641058972081029152) (lf 62129722499121) (lf 62129722499121)) (lf 3244363))) (node (node (node (lf 319495) (lf 14362574876) (lf 319495) (lf 319495)) (node (lf 1062952877965025420) (lf 1117010366607327272) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 68725987057693) (lf 1062952878165819452) (lf 68725987057693) (lf 68725987057693)) (lf 16980598971)) (node (node (lf 10671546503) (lf 15436791910) (lf 10671546503) (lf 10671546503)) (node (lf 2023609) (lf 8855274923874838855732) (lf 2023609) (lf 2023609)) (node (lf 15772442787) (lf 8707709954294892953608) (lf 15772442787) (lf 15772442787)) (lf 70926889590881)) (node (node (lf 121506840682637) (lf 963875883574624280) (lf 121506840682637) (lf 121506840682637)) (node (lf 7084401006900703232156) (lf 9298240000213807661152) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307900350637) (lf 6936714446720102334490) (lf 130307900350637) (lf 130307900350637)) (lf 3277083)) (node (node (lf 99517413499043) (lf 1008923974744932380) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399305) (lf 1071933684510515212) (lf 14027399305) (lf 14027399305)) (node (lf 1153054011731837136) (lf 9445669804630327558180) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3342681))) (node (node (node (lf 110512261243017) (lf 126455112319016) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 9372062974519473537064) (lf 1450033) (lf 1450033)) (node (lf 139103322218653) (lf 1153057309057876060) (lf 139103322218653) (lf 139103322218653)) (lf 114852675792886373586534460)) (node (node (lf 828750302635278472) (lf 139654083887216) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 9298167921729048674362) (lf 12416622761) (lf 12416622761)) (node (lf 16443547813) (lf 7674539165976971395084) (lf 16443547813) (lf 16443547813)) (lf 141304358904001)) (node (node (lf 10805829783) (lf 1080981568514555928) (lf 10805829783) (lf 10805829783)) (node (lf 12819325103) (lf 135799081689100) (lf 12819325103) (lf 12819325103)) (node (lf 69826438291503) (lf 8707800036183045177370) (lf 69826438291503) (lf 69826438291503)) (lf 3244331)) (node (node (lf 8412526040113757855876) (lf 9372062967922403770396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16107839688) (lf 1112510064575086618) (lf 16107839688) (lf 16107839688)) (node (lf 2023603) (lf 9445795912016963928112) (lf 2023603) (lf 2023603)) (lf 3195245))) (node (node (node (lf 11745353863) (lf 17047060606) (lf 11745353863) (lf 11745353863)) (node (lf 132503030833321) (lf 14362935468) (lf 132503030833321) (lf 132503030833321)) (node (lf 8657838173) (lf 5903651732698609958920) (lf 8657838173) (lf 8657838173)) (lf 9445872513900345131228)) (node (node (lf 981871590655615122) (lf 9297861658262689251352) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855787295844221082) (lf 123159665246304) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8121098341) (lf 8707601870102859120652) (lf 8121098341) (lf 8121098341)) (lf 9482770504547611443392)) (node (node (lf 123705863954589) (lf 6641584557038233780252) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421873) (lf 1112492471180820488) (lf 106115691421873) (lf 106115691421873)) (node (lf 1144045712696983726) (lf 6936768493214165762080) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3195197)) (node (node (lf 3825606697) (lf 8412499016312405999656) (lf 3825606697) (lf 3825606697)) (node (lf 14832804051) (lf 1112518861070893088) (lf 14832804051) (lf 14832804051)) (node (lf 16712114357) (lf 9445804952201567518828) (lf 16712114357) (lf 16712114357)) (lf 3252619))))) (node (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 101716705222821) (lf 900818892795314216) (lf 101716705222821) (lf 101716705222821)) (node (lf 135254360342678) (lf 806241101328810020) (lf 135254360342678) (lf 135254360342678)) (lf 16443547829)) (node (node (lf 11678236806) (lf 125356405981236) (lf 11678236806) (lf 11678236806)) (node (lf 1080969475564880044) (lf 1008922876307046484) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8657838161) (lf 8117261021547782684680) (lf 8657838161) (lf 8657838161)) (lf 9445872510601273245884)) (node (node (lf 2214830107) (lf 7822176175558769311768) (lf 2214830107) (lf 2214830107)) (node (lf 1548349) (lf 1117018065336205412) (lf 1548349) (lf 1548349)) (node (lf 1621357445350457384) (lf 8117360102938608271372) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3260675)) (node (node (lf 123705863938201) (lf 8855193845887406506012) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197744801) (lf 1112518859460280328) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129856946225) (lf 9445525687243228184608) (lf 62129856946225) (lf 62129856946225)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 123155503644696) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 1035937876733116456) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107586587) (lf 1112503468981616688) (lf 6107586587) (lf 6107586587)) (lf 1153058410315284664)) (node (node (lf 10182981046451145162756) (lf 139650862661696) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 134702859460773) (lf 1117019162968784998) (lf 134702859460773) (lf 134702859460773)) (node (lf 140752589652176) (lf 8707601867903835865096) (lf 140752589652176) (lf 140752589652176)) (lf 70927023841401)) (node (node (lf 4093878285) (lf 7084360455804573614104) (lf 4093878285) (lf 4093878285)) (node (lf 103916399599773) (lf 1117019165787357286) (lf 103916399599773) (lf 103916399599773)) (node (lf 1941613) (lf 8781713105571002810380) (lf 1941613) (lf 1941613)) (lf 3293453)) (node (node (lf 1017911383462019235) (lf 9150395794262824747036) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9445602263833815416992) (lf 1112492471449255948) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 111225898279995991998988336) (lf 7674638258362913259556) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3211601))) (node (node (node (lf 1368199) (lf 95668115193886) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 8486529186987256873000) (lf 4228259887) (lf 4228259887)) (node (lf 12839492374438441861148) (lf 1062963873282097232) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16846119099)) (node (node (lf 1677910025) (lf 131956428636256) (lf 1677910025) (lf 1677910025)) (node (lf 1564823) (lf 8855392017465150701620) (lf 1564823) (lf 1564823)) (node (lf 59930162520101) (lf 8781587002582412951560) (lf 59930162520101) (lf 59930162520101)) (lf 70926621089889)) (node (node (lf 990895282853224602) (lf 1008916277895102488) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808193998979228) (lf 8855473108646722584676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139104127590573) (lf 6936768489915630878746) (lf 139104127590573) (lf 139104127590573)) (lf 3244321)) (node (node (lf 125905692598437) (lf 9150593952646429409308) (lf 125905692598437) (lf 125905692598437)) (node (lf 1917146) (lf 806232304564568090) (lf 1917146) (lf 1917146)) (node (lf 1153054011597390000) (lf 7674692308155511570480) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3293533))) (node (node (node (lf 900812294652502148) (lf 11678351406) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1369129474381430824) (lf 1080962878159061044) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1135028616763703452) (lf 1153057310265835630) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139105067049149)) (node (node (lf 10404368998033204142098) (lf 6198808653873847435288) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711688377) (lf 1117010368217940032) (lf 16711688377) (lf 16711688377)) (node (lf 843815) (lf 6051252709085342334988) (lf 843815) (lf 843815)) (lf 141304224686305)) (node (node (lf 1318945) (lf 8486529178191163850776) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 693629117391912968) (lf 17114325151) (lf 17114325151)) (node (lf 140203907735787) (lf 9445723842328297963546) (lf 140203907735787) (lf 140203907735787)) (lf 3178801)) (node (node (lf 15503515811) (lf 864785697729937448) (lf 15503515811) (lf 15503515811)) (node (lf 14698586323) (lf 806241101060374560) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 8707854098070271393852) (lf 1859763) (lf 1859763)) (lf 3162479)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 6789194545579406164104) (lf 900822191330246696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8120868889) (lf 936838890433151012) (lf 8120868889) (lf 8120868889)) (lf 1040503)) (node (node (lf 679955) (lf 105565599039546) (lf 679955) (lf 679955)) (node (lf 483379) (lf 126458199900262) (lf 483379) (lf 483379)) (node (lf 8657838173) (lf 6051252706886319079432) (lf 8657838173) (lf 8657838173)) (lf 8658083903)) (node (node (lf 1946378253) (lf 8855193843688383250456) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504349) (lf 1144050658216755320) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449976939) (lf 7674692288364302270476) (lf 7449976939) (lf 7449976939)) (lf 3547567)) (node (node (lf 1008894837821505688) (lf 864785696924631068) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557105825) (lf 1112519958971924488) (lf 106115557105825) (lf 106115557105825)) (node (lf 70926084202545) (lf 8781496943784004911136) (lf 70926084202545) (lf 70926084202545)) (lf 3211591))) (node (node (node (lf 1122437) (lf 138548666662936) (lf 1122437) (lf 1122437)) (node (lf 103915460010125) (lf 963886879764807720) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832853147) (lf 1112518862144634928) (lf 14832853147) (lf 14832853147)) (lf 8523849851)) (node (node (lf 2080579607) (lf 16644636792) (lf 2080579607) (lf 2080579607)) (node (lf 1098979476296319140) (lf 1135043457082949752) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140752589553824) (lf 7674638242969750470664) (lf 140752589553824) (lf 140752589553824)) (lf 70927023808625)) (node (node (lf 88521223397517) (lf 8855247886883911794712) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472885) (lf 1135039061855010928) (lf 139101174472885) (lf 139101174472885)) (node (lf 1639378441600868458) (lf 6493974574551758274586) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3227925)) (node (node (lf 10773348927599102173218) (lf 9297996768450533867548) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 15302557896) (lf 1112503466565697548) (lf 15302557896) (lf 15302557896)) (node (lf 141303419363537) (lf 9445525689442251440164) (lf 141303419363537) (lf 141303419363537)) (lf 3342673))) (node (node (node (lf 1188972292462395396) (lf 102265856147496) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11879702695) (lf 8855473075661373751336) (lf 11879702695) (lf 11879702695)) (node (lf 139103322218715) (lf 1153035865829670992) (lf 139103322218715) (lf 139103322218715)) (lf 70926889492541)) (node (node (lf 2214797321) (lf 131956697071716) (lf 2214797321) (lf 2214797321)) (node (lf 2023575) (lf 9150666023434607001652) (lf 2023575) (lf 2023575)) (node (lf 64328745918501) (lf 9445723832432693313544) (lf 64328745918501) (lf 64328745918501)) (lf 116061638510497148659695712)) (node (node (lf 1302559) (lf 1117002668952191000) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 9150666050922397696102) (lf 4228341807) (lf 4228341807)) (node (lf 1135037413930598572) (lf 8781442897289941483546) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195173)) (node (node (lf 125906229502117) (lf 9298185919634883772444) (lf 125906229502117) (lf 125906229502117)) (node (lf 22549495889) (lf 1112485875318915098) (lf 22549495889) (lf 22549495889)) (node (lf 2056437) (lf 8707800048277673082928) (lf 2056437) (lf 2056437)) (lf 3244383))) (node (node (node (lf 17985404941) (lf 1638572) (lf 17985404941) (lf 17985404941)) (node (lf 97318524526761) (lf 1080966176693944378) (lf 97318524526761) (lf 97318524526761)) (node (lf 192422991364186) (lf 6493884492663606050824) (lf 192422991364186) (lf 192422991364186)) (lf 141304224653533)) (node (node (lf 102815008792731) (lf 7084252369413516525592) (lf 102815008792731) (lf 102815008792731)) (node (lf 9150449853405299277976) (lf 9371954901322555981888) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 135255904018598) (lf 8117288045344570212364) (lf 135255904018598) (lf 135255904018598)) (lf 141303956250817)) (node (node (lf 10625756950164884652056) (lf 9150620972045170425880) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862567473) (lf 806234502379896840) (lf 70922862567473) (lf 70922862567473)) (node (lf 140203907735727) (lf 6493992592248802672672) (lf 140203907735727) (lf 140203907735727)) (lf 3522869)) (node (node (lf 1384489) (lf 1008900885806055464) (lf 1384489) (lf 1384489)) (node (lf 14698569875) (lf 936836688792412192) (lf 14698569875) (lf 14698569875)) (node (lf 8121131061) (lf 8781641085360360095824) (lf 8121131061) (lf 8121131061)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 86871619387416) (lf 1335431) (lf 1335431)) (node (lf 828759099802173576) (lf 8265006128515753967656) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 189124053827608) (lf 1071955128611618852) (lf 189124053827608) (lf 189124053827608)) (lf 2023655)) (node (node (lf 945853788618670227) (lf 138550948364346) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466515) (lf 1035951071141085280) (lf 1466515) (lf 1466515)) (node (lf 8657838161) (lf 8117288043145546956808) (lf 8657838161) (lf 8657838161)) (lf 141304358985919)) (node (node (lf 51129237069837) (lf 954857689203769368) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311925) (lf 1117010369560117332) (lf 68723839311925) (lf 68723839311925)) (node (lf 909419) (lf 9445579719443640451084) (lf 909419) (lf 909419)) (lf 3227913)) (node (node (lf 1008911880453062808) (lf 1135001674567352348) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197695665) (lf 1112473779751305228) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584194609) (lf 8781587015776552484896) (lf 7584194609) (lf 7584194609)) (lf 3342663))) (node (node (node (lf 1105927) (lf 98966515908636) (lf 1105927) (lf 1105927)) (node (lf 846773498580074636) (lf 1026938374059753512) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1810525) (lf 1112503469786923068) (lf 1810525) (lf 1810525)) (lf 17114833147)) (node (node (lf 14429659287) (lf 123159530176596) (lf 14429659287) (lf 14429659287)) (node (lf 1564857) (lf 8855301942174068244526) (lf 1564857) (lf 1564857)) (node (lf 15369789603) (lf 9445525674049088651272) (lf 15369789603) (lf 15369789603)) (lf 70927023743041)) (node (node (lf 121506572230797) (lf 8855274908481676066840) (lf 121506572230797) (lf 121506572230797)) (node (lf 103915996946589) (lf 9298185957018279116896) (lf 103915996946589) (lf 103915996946589)) (node (lf 139104396091627) (lf 8707583863400931000346) (lf 139104396091627) (lf 139104396091627)) (lf 3162395)) (node (node (lf 95119098552483) (lf 9150449837458353291292) (lf 95119098552483) (lf 95119098552483)) (node (lf 2670694) (lf 1112510063635562508) (lf 2670694) (lf 2670694)) (node (lf 141303419347121) (lf 8117504231320823922724) (lf 141303419347121) (lf 141303419347121)) (lf 3211609))) (node (node (node (lf 110512261111943) (lf 14362673192) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040452263) (lf 9150666016837537234984) (lf 16040452263) (lf 16040452263)) (node (lf 139103053766813) (lf 1071977669606621276) (lf 139103053766813) (lf 139103053766813)) (lf 114852675792889672658419772)) (node (node (lf 87971199107208) (lf 136354877866086) (lf 87971199107208) (lf 87971199107208)) (node (lf 4362543145) (lf 8855301948771138011194) (lf 4362543145) (lf 4362543145)) (node (lf 16443613413) (lf 5903651734897633214476) (lf 16443613413) (lf 16443613413)) (lf 141304359002337)) (node (node (lf 88521357615255) (lf 9150539907251877609496) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575599) (lf 9298276037806919712880) (lf 12953575599) (lf 12953575599)) (node (lf 69826572574823) (lf 8781496940485470027802) (lf 69826572574823) (lf 69826572574823)) (lf 3326245)) (node (node (lf 8412490009117514285188) (lf 9298239962830412316700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 132506252353737) (lf 936833392875012122) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056439) (lf 8781641067768174051376) (lf 2056439) (lf 2056439)) (lf 3228009))) (node (node (node (lf 11543879812) (lf 16107536496) (lf 11543879812) (lf 11543879812)) (node (lf 132503030849705) (lf 1116998272247857216) (lf 132503030849705) (lf 132503030849705)) (node (lf 1843297) (lf 8707493781512778776584) (lf 1843297) (lf 1843297)) (lf 139104664527037)) (node (node (lf 120407194820755) (lf 8486204919017992585240) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124558541550665754) (lf 9372026958916594040896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8121098343) (lf 6493992581253686394892) (lf 8121098343) (lf 8121098343)) (lf 9482770506747171700928)) (node (node (lf 10625756967207516209176) (lf 9372080980121890029592) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96718788228421268288241712) (lf 846751500763291656) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1080995317913796782) (lf 8707601881097975398432) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3359035)) (node (node (lf 31338833158153) (lf 1116987276863143976) (lf 31338833158153) (lf 31338833158153)) (node (lf 696403) (lf 990890335050367008) (lf 696403) (lf 696403)) (node (lf 16980582645) (lf 9445804936808404729936) (lf 16980582645) (lf 16980582645)) (lf 3359091)))) (node (node (node (node (lf 872488965) (lf 105563317338136) (lf 872488965) (lf 872488965)) (node (lf 163834346553390) (lf 9298023796645367906344) (lf 163834346553390) (lf 163834346553390)) (node (lf 6241869851) (lf 846775148047990832) (lf 6241869851) (lf 6241869851)) (lf 1056889)) (node (node (lf 5704491033) (lf 125357211287616) (lf 5704491033) (lf 5704491033)) (node (lf 4094074917) (lf 1144037462198173792) (lf 4094074917) (lf 4094074917)) (node (lf 141302345474257) (lf 6493992579054663139336) (lf 141302345474257) (lf 141302345474257)) (lf 1153061709118619838)) (node (node (lf 6241394717) (lf 1080958478770372632) (lf 6241394717) (lf 6241394717)) (node (lf 11658900736126696718364) (lf 1080987070233444448) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16846266603) (lf 9445669791436188024844) (lf 16846266603) (lf 16846266603)) (lf 3178765)) (node (node (lf 811043) (lf 7084360458003596869660) (lf 811043) (lf 811043)) (node (lf 9445602264933595545776) (lf 1112479277309526028) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8657969233) (lf 9445723845626832846880) (lf 8657969233) (lf 8657969233)) (lf 3260747))) (node (node (node (lf 1122439) (lf 123155772080156) (lf 1122439) (lf 1122439)) (node (lf 1062952877763625100) (lf 8855446054063609479208) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 68725718556701) (lf 1071960077420576828) (lf 68725718556701) (lf 68725718556701)) (lf 17114816747)) (node (node (lf 14429708439) (lf 16107880560) (lf 14429708439) (lf 14429708439)) (node (lf 1564851) (lf 9297996781644673400884) (lf 1564851) (lf 1564851)) (node (lf 1053968771944571042) (lf 8781496930589865377800) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 70926889590849)) (node (node (lf 121508719763613) (lf 8855301930079440338968) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401697964) (lf 9372026976508780085344) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139104127639725) (lf 7674584209669826576410) (lf 139104127639725) (lf 139104127639725)) (lf 3293467)) (node (node (lf 125905692565667) (lf 1035945572509204508) (lf 125905692565667) (lf 125905692565667)) (node (lf 13960290440) (lf 1071955127001006092) (lf 13960290440) (lf 13960290440)) (node (lf 1153054011731837104) (lf 8707854084876131860516) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3178845))) (node (node (node (lf 756688309476966532) (lf 131952670539816) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 35737416622121) (lf 9372080988917983051816) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103053717661) (lf 1071986465699643500) (lf 139103053717661) (lf 139103053717661)) (lf 141304224768237)) (node (node (lf 101165808427144) (lf 138555109113976) (lf 101165808427144) (lf 101165808427144)) (node (lf 12416622745) (lf 8855392024062220468288) (lf 12416622745) (lf 12416622745)) (node (lf 1099008066820260004) (lf 8117261023746805940236) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304358772929)) (node (node (lf 12819112095) (lf 1117010365533585432) (lf 12819112095) (lf 12819112095)) (node (lf 12819325087) (lf 806221308240166920) (lf 12819325087) (lf 12819325087)) (node (lf 13503584177088541573222) (lf 8781587012478017601562) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3260715)) (node (node (lf 3154452519) (lf 9372080982320913285148) (lf 3154452519) (lf 3154452519)) (node (lf 16107962577) (lf 1062947928685772826) (lf 16107962577) (lf 16107962577)) (node (lf 2056419) (lf 8117504244514963456060) (lf 2056419) (lf 2056419)) (lf 3244397))) (node (node (node (lf 11678236806) (lf 126455514972206) (lf 11678236806) (lf 11678236806)) (node (lf 132504104607917) (lf 126457260376166) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510321697) (lf 6051225685288554807304) (lf 6510321697) (lf 6510321697)) (lf 9445872513900345131196)) (node (node (lf 981886983952629915) (lf 9371648634557661675544) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1126004373065261234) (lf 126458200129638) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7584129065) (lf 8781388846397831544844) (lf 7584129065) (lf 7584129065)) (lf 9482761497348356702400)) (node (node (lf 106113677910169) (lf 7084306414808068325404) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421857) (lf 936847137911209992) (lf 106115691421857) (lf 106115691421857)) (node (lf 1974385) (lf 7674638256163890004000) (lf 1974385) (lf 1974385)) (lf 3277117)) (node (node (lf 3288670217) (lf 8486285992607378423848) (lf 3288670217) (lf 3288670217)) (node (lf 16443482325) (lf 1071955128343183392) (lf 16443482325) (lf 16443482325)) (lf 16980549861) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p33565 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac68c4f95803e01bc39088030e2a3e427c9c14700e93e460ff8e2e8ff31fe42e54f8f8ca222927a2cf4501d53e361798c849f17090c1788087002a040a7c4c2f31ac13e1e00b81d69f0b033c40f4f45801608820b8c7371e8a05c27c1c10b19b93e061218f589eff383c3bd45738ae60f1a3f1c64f0a5e1f8c3e987271ecd3df6260852c9ef71fbc38c4f7988ee3dde1fd84429eeb071402f4ed181663b427b9c8a107ae22627b8c4431edf3c443d34f6d89823dae1f983b48fbb1f7440187a69ed3090c01b80869ecf049c0374f6585ca0e7416380da9ec71c54396c8030e593d8606281949ebf0ef47664717858e0e72029c02100a609b438b87fd0ed53d761ff83fd1e753d6e01a83b49eb3053c0424f5788c20ffc7aac3fd1e793d4e06580a68e5f1ff43974f51811a03aa7a7c1e104b53d360668f4b8042014a17fc29305fd0e5e47c839713693d260b68f478e6e3d1640087429e8700fc01580629e830f540bb8f3f8f5e1d2e3c1874a9e7b3cec1e34ea78c323a9a79dc5230a4217aa79cc36d02e53cde11e898e9e6b09241354f33811a0292798c4a107b5388e0278e230fb93cbe2b483c68c7b18f417f4f2d805601d2795c12f00e91df6401877c9e53284c1848a0a9d7b01443accebd0eb13c9e172839c9e4311f42234eb39d66065a3e2c7e10fde1f147904f25894a3b02791c4a507bd3c861fd84489e3f08f443b4f1d801638b23bfc7ef0efd3c6e3c187289e3300fc0414f178fde1d2278ac76904d53c4e3ac88010ecd3c4640187c09e1f13041da44078c32101a786c2f3112d3c2e0ff804e9e13003c0404f0789320f52782c24301093c0e24e83d49e0304942234eff892e0f5277ec03f01013bee09e80749df3007c0364ef78eda1eb277ac2c10bce13aa779c13f032d3bc612a80829ddf007c0274eaf82123abc76a473d8fde1cf2776c11500de1c7c400873705e603a2775c6630cda17aa725c1f51c953ba676e806c9dcf088c1414ee59c1a01ba771c52f1dc33b243e34387870e0e641684edf852e0a5400d4edd9c1a14ba76dc6ff0ade1be23b6c7d30ed93b663d783cc9daf120424184791be101ee008807a9dab0094769c11b00d53b46031806105d20362767c15d02be0b42766c02f07653b2e01280711c1a14b2764c7d30fc53b1e17480dc880b02ec2024e898c2a0d84744469f8c2a1a7a762c62f0c1e1aa42ad86929d870a4416f82ac85fb0a4c17e4ec18b5e0f7a75fc19b1c653af640087128f471e8c1e14ebb879a3ae639487830f5d0bf61af82fc9d6f1c8c0278eb58ffa1c5a732c6131cc918b6309862c9d670b8c02f480f90061f7217bc0b301b10a3e14782f6901b203c4064eb183120e8a757c71f10021cdc756c08d01cd3aae33d84649d53039c707871e9d4f0f94203478b8f9620043d247898f121e2c4054777901e1dda752c11718f93a8e0f184ec8c4f184c31346298c2618a2340c5e10d013a861b285768edf04ac66f470f8e1e1dba74fc6150c6e1a6a74ec11318d13a2e30b8e8a9d370a4c32183049d3315143414e978bfe1a02158c29105613a5614882db05593a4e2a181d89d23044c66b4e8f8e423a3640187448fef184c2fe82e10c4d1c4638887f70b953a2e25984ec9d13190c34f4e8783d215b42774e858bc60b42155c29105550abe14882ae9d0714542974e818162036a73fc9210816245a0f6c1a103d91cc63f787308d0f10bc07e42a985220aa2341c6870b9e1a0a73ec2930c7a0c0a73dc6130bf2396a73cc5ff0d0a39ce2ef84de943b0a4c17e4a158c2639ca3c2c6010d091dc650e8a150816285a1bdc34b06f60acc3b887849caf184c72b4e778c2e079c25d84ea874f173c06fc5e10801035e06f82bb01ad0e8e1d382b7074539d65108a170d62287270cc001083604b41e180711c321e62739c2eb0bf618aa738caef167e1b245a14e6f856e0b1410a4b5795e62d5c3568b589cdb04f4735c03300e91f661748216872f0b940bf80dc870b0e5c1c282d08e171c2c3ec4e69846600c403b4e67858a0e7a732c2e70c591d9601983b2849b093415987650ffe1dd2730c6131cc1398e01980769cc30bac3164e5f85c60ba40ca45678c32159c1e383eb0c821014163869e9cbb089403b421983c613ba109c2130572086272dc2eb0c553946728895e9cb30bb43164e5785da18aa72aca3d1ca728d42058a2e9ca325644a8c40b12a1393e0f484b309d539362fc86249c97009c03682691c931c8440187689c8f20043ac4e4585b60e82721c7251c831fbc3e24e3f8a3638fc00981a709da136c2ba83b50a92190430083e70bd538fe0f381e50aed38f62ff85ea9c77008c0fd804e8ec31c2c3b04e398a360f1a71bc5b907bd1d563e987549c6b16ac28d854a8eb7200c3ad4e33804e382c0364e3183e638be01c804e9c5b145c124821c8c5317dc3144e2b85d20842714c8090ff1389e400878c9c4b1d3c711c8030e29388628a852c8ee3203c3b84e1f8412018a70ec0c902dd386e3ac8e1990021c7a70bc5ab07b938562728a7e9c270d9c703c6371c0d384606882d09c1f200439b4e0d8fc61f4c3934e0b8362382639187518ffa1d42703c6150dae1a7a702c61703c60b420e5c3610c860c020ddc1bb0396006a701ce03169e13fc5284e0389e213d452b4e0183c613aa6ffc611164d07160db81c50035) (ReplayFast.packedGroup 6 0x417e82f8de31b8e419e12485170b1a419627290638ac21fa43f5875b0f2238b4830c0090775417e81f802f186a30dc77e905d807e05e40af815d20b71ffc02f50598cd217aa82bc66f0a914156013819b00e2386c71650538e023f6a81fd03f08da39a46d8819b197200840978d53011a00e4380871308da39a46d88021209a371c0f980cd00a1414616e904f8c120ab2826c22d1cc5412e01a84db0769190e31d85ea86c30d8432186a2a093090c13450478426212281fd03f1a1d4116040804505a1410e3918eb51e9941063248448a07f32e400f810500723f3a81ec51b207716b42a55039805601da81bc73d078540d621287a30e82039a819c6091d8540c626d8fe0a05f107c075502d8836110a708c0d31c21405620d9014a0573c6c035502988e2409e3e88792a04b135c2a786010769408e7138712a0430fa404b501f8ec208726f0cec90e111f5e046811301cd11b63eb8d0f1cd611b40ac8d53084a1f5c687814f1bc2406480ec73d0a2a0f0a80dc0b9017a006a80cc105025e3ab46a94ff7827a01e27bcc19b043911b66f08ff708da1f5c6878c35186e00cc3f38fc501023bf46e38075008a32e4082812f0042354c28a841f011a1e8c3b987350fb61efc8078f791bca0e1c0ca80c51f4d405e04c81aca02b11e422150138e021c4c0274f6d805206d47b680aaa023025c00d500f8c9a166c2974f6186d23d827fbcff71bbd1c3628a819b0e1a1e8a806c7131ed3389c1dc446d8fae343c7358de31bc211b42c38dc70fae343c7fb8ddf0a1e04bc6a9841f011a3da2236c7d71a1e40243eb8d0f1cd61f5c6878de11fee377c6f1850f025e354c20f808d0f461d04073850f0ee61f6c29684c10f7e1e643f48033076a0fcc2218f691b8e092423685629ed300cc72e8db10052066c3d187630e1a3da410e4ff78fae3fda803d0070439402e021805ea013041473550078ec61e8a3c3c6a30ded1de63bc87868faf1f5c6ef8ffb1bc21f5c6ef90058e3e400e28a900188361dca7ffc39b0b620a227fec4d509ba17aa7fdc12900dd3fe620f8f509deb13941dd4ec58ac23aa63f887949d4700b4104805e92a3007c0354813829e056c3f78d528fcf095404247d78fae05643fc8d528faf201c3f38de10e4e3c6c3b087d70d0e10bc07f801505e2021c1218515043d1f5e6a987d71bc11e263c4865890133edc403c02500d9200e321836105fd200611e88348fff081410682d08ffb00d40eb47e78fce37823fdc0810ff3053c3f7c4250f051f9e012810500e204cc6a98f1b0faf145421287a28f070094754469388222542307c60f0d250a8614682a08c7b0a4c31e45cb8ffe172a159c7ff05651c363c1870c8f031e0c3c047638f061d8a3abc7830ead1d063c187408e6b1e0c39a43e390060f8a3ccc8030f311c0e40187028e9f200c3a747d390121fe23e5c809100d1de640487788f771f4c409479d8fde1e723dcc7ef0f751c163fe87048f671ff43eb47b18ffa1ee23c8c7fd0f211dce40087728e03200438047a190021f9a3cfc8010f95172e3fd85ca87c71ec41f1479d8f660f8a1e1c79f07851e6e3ce83c28f331e6c1e147758f420f0a3b9c79907850ace3ba82b28e0f1dcc159400d8e0e0032381c70300191c36386800c8e131c2400647058e0a0032380c70100191bbe3778e6486a30d4476244058c2e3a8a1f6c3ed08093a1e30b8e869cb3184c72c4e4d8c26393272dc6131cb5393e30b8e4e8433185c10c469b8c2a1a6a182c29306090c0e14983028d471854351469d8c2a1a72315c6130c55189630986248d4318543504097852e025a156c291055913b630b84ec89d3185c2744e018c2e3802275c61709d513be30b84ee834f0a540d344038c32100a204c619081117762ee8ef49bff18346ff4ff79cda343a3f6c56308e61fb43e8c7ef0fa13aa6087808d1d5201c27fac61f0a153fce01a83ff1fe313741da4fef8d1a2d627dec42d1f793fb630f88d89fd7056477e4fe987860ee43cd88030f1d3f9e12781ec9fcb05643438193002a02441c1839500fe3f8e12782d08fe31f4c3f84fe1877e0eca7efc5151d953f760ac8fab9f561a1a3c6c68d0ac51c86401872100d9010e020804280cf1e34400871300cd010e02182d09fb71c7c038450589ca14127ecc02100cd3f5e09e8f2c9fab03343d7804d0e3b1e0c38e47298e521e0c3d783ce9fa7117c7ab4fd19f6e01aa7e7c06b0e42200c38a8067819a0132032c065001e019a2ffc5ff0cfd3f3624f83de9f97194c2234fc980723bba7e3c0cf092205da714c0391f41077615985cb1c521dca0eac1dd002607527e2c04704ae020a7e1c5ff0d093f061f384349f7f05841684fbd885617aa7ddc00b01d53e0e7dd81211f053eee67681151a653dee10f8e8d8ec21cfa39cc8030e711d267bd87488f833a343e04fb98e2a3ede4018720987330e461d82d09f6b071c1094fb380423e827d8c03507653ebe00f8f9083970a4c0e54fad85c6065a7d5c01501013ea6320869e9c93194c2974a5f80da39241364a5b94b6290c3588a5e9f4f0fec0534fa58d3209642bc46d38c3e1b4a180c29306be0c027d1c0391e17007c785806c9f43033c0264f9f914e227435888a29e5f3cbc0424f9d807e3cbc04147378e6e029c400872a9f37050c2324f0b8e42200c38a8f0a9f330dbc18e4f97824e)) (q (ReplayFast.packedGroup 6 0xadc31e5151804a043c7b4806aa29f40548a6c41b21dd452e28f851d22930ffc1fe85eaa28f00e47b4cf690e3d45160cd87029fab00847ea5143819a029a8a0c7730f4944fe046841f0e1944f624983cca277165489cc515099614b489587578eae1f9289bcef50a1e442a89ac7a5079544ce38e87aea23314542ca8039079e1e9c3d287a9101e389c75a852d22320eea82fc01f20bd44c63378460a163136c858512f8e2a1c4c3a78e27036213c41dd512b833606c2390c01f22421c84895512d8f221ea2841c51b0b5a09547e290830a9544ae01c87150f1e0eec27c8fc8a2531454893c52d0fba0f3a892c01f224714b4706806ca243007c88fc3cf1d733ae40365035811a40d26f1c0211bc544761e7911b90121e9a88cc4f51c5d445e28d85789a1f1d647a540439a1e4024021511183f64442860c243218144561df8764a227092407351118046132c835910f9c4a06c2073c5150f461d043b1910101cd443628a8772a2171e443cd51098a2a1e62883cefd06c63c62882c515043941c6080907101f9440e0158cb8a203002c10e50c58596096a85dd0c50d0d36266c480a691ff1a3447f4ddf88ca118c30086390bd53626003804c9aa7023485d4cb9826e01d2021c0431b12354c6ef8cb907f6106c23f80431b12032c20a8efd0f6a053c3cf8470a1ff08b403b50fd8f721e4a87dc4bd034d1d263a4816ea1ef0e9c2924cb9a1ee32e287cc433086243ca87bc0431b1243d601090c8a1e7134426b85eaa1e300e40108ef520463e82877ce410785354e6878d5321de010c6c4808d1dfa053c21290bb20d3121439c90689da33b4403050ef9a1e354c65c80431b1203240108d0f0066023471487150e5a029c1f990ed877e0ec26a9cd5321d704dc73550e98f221cea873c73d001939760198e5ca1cb17e426f4e33898238ca871c0bf081143862128772a1bf042486ec42521b7055423890d98f9a1f3c39c879101ce435e00383b89fc702047f18082a1ab0fc42f550d38e6a1f22868c1991c59433612b825905a13a8e01f8ea29fc70d8c7f14e1f805a00fc70f5081829e0202816c47f2059343e68780431b12046c687802521a21c9478b9081007e010c6c480cb219a0202868c06b1a1d433e1218082a19b010c6c490cb829e12140b750c99c52431e01c900ca18b058c861c3c70202191417f50c1829e021a85fc5810a59406600f90191c5107060e0801a9d5f05542128eaea17b0adc0b250bb82aa42e621280e6a0bf046c82f8fa0a16f145c10e50b5808a011c16850b3806a10cc2188ffd07693efe0b18fbea163089c0ea50af9e8e05ba856c4b1119542ae00b81d89c3714541108e1b00dd3d4e1fd8f52a153035c40a50a5811a029a844c0c901ae208283dc089020541e6233810120e30d7c31e503b89b640ea835c1fb1c5d406638a8ebf9f6e3b526f1ceb51f41371e23e84408087406473580429b631d843844c37846600c40394c35845a01e251bc06b13031cc439248138e5e1cea021cc37186a420402180d313da034401f89811bc600bc0318409043211b62728afe8087343c236898120fa36c48408ecd0982010c6e3838383ea3afa021d081005e343c80c8c35186e0194030820d00860e0c409818c9303420468789811bbe30d461b8a3701a627b409483fb1bc63eb680a9099214d27b67e289ec946f26046ef90190836343c09483fb1ff61c94720907b088611dc0c749ed9d9e3bf24c0c46d20d6371c8408d0f203200bc7d6805d01a603448388db103ea41e41d483ff1d4e395c4f68a37130228f427e810f0c3e28ec6a98de50a8a10bc842c4a308c941c60178c35186e136c7f983b5055a0ff40ec90a3034641c27d6cc37186a4064840906b005e00fc02f908908da41e41d483fd07fe428c7d6823721093eb67e283c7042211347d65089807e080c1058ecf00fe06340c7835709460e7a835d06b1bbe343c80c9081186a30dc094803f1de2378c012802f07f64294062908920da001c39580a6a0d7420401f8ef11bc6406461a8c371a1e00bc85280c520f2429c1f983a920d5429e27283b6a0d7009480c8c35186e1e3c3c9872d0f7241ac6a9808d021e029a852c03f00be08341028ecf00fe09d40c650a38a3e428628e85eaa13f187c7f7509d8c0e0ac284dc02f09b6089c10483b503aa075c304801700be034c15650998f221f0a84bc42f078d41e62369019186a30dc83c83b4a12b187c2418b20a127145c77c90919e361e8a847cfbd0bd6423628f83c6a1171e643e65089883613941dd878f210f145c3cc5081a102343a842c54b0a9e19bc2e250839d1615da367c5890c3e1b3a840c067197141fe00c81d6a0fb136c7d84eef9df23ee47775043a0863be283dc1591aa6045c80a507783fe163483b507989a2135c1d48fbd08ce14ee29d83c6a0ef03347a5871b0eda09241345075886217aa839cfb900d941c67de83c6a0df0d7431e506d8836145c3b9506b885e3f940ac80fd08ee00447b584149d5b053c0878eac9f9f00e400f81291f9d019e01c801f00ce0ee282fcfb900d540ee28d8227207540fe7dc8ef8a06300d48185019a0be40fc09e8ddf025e354c20f8efd029e406439c847920d31f342384fd19fa21e3a82fd03f007e30d461b802f20be3f1477e8ef11d9e05f40bc815d00be082c17582370812246454684111525) (ReplayFast.packedGroup 6 0x7ec89d529da3161e5c38e91549b97110c7208dcaa53700840668d88a533123475d8ffaa52f032447352958b720f728edc48123b54a4e268908ea52338940d6528f87e646a2946c3e508054a2e01f8efd005e0ef41ed818100c142fe28790bea51316541e74ed1807e3bf403081791da147fe23d91ad0f7e47fa943c6a11d120d6c1a152858c661962372c6e505ce18a26f0c5150336378429652838bee1892940c633051d49fe1b286a0a4fb0d74182527b86ba15e289fc029227d3eee7238e0f043e086c1e08fba9c1338240d952798ce6119293bc2dd0c0e07241575275866e08f2938c5fd24e149ce04680aaa4e30b84315526f85c217f4155526d8b662c12935c5b70ce21532934c35d1439499e33d854c87a311dc1e84eab827e3aaa932c0c11d4d498e2fd8e56a43b107c179921d1d1a448a930c33107451b461b786510da1497e0828f76a4bb106c238525b824601ba92cc1412495495e0cd8e2c8cf319e42f5525581f6021417c825aa4a7395c0cb524b8062492a928c49307a1493e018822f00ed493620f82f3243a002c8fd4fc786da04947e3524b845e01ca913c36f244d448e28b9122a26700e489983cea4930b7c1545247819605ba922c517033615843f9821ca487095478c5241807e3cb40bc807ea47f023439687390efa029491ec0e502d20c6a91dc3fb082948e620f921ca46f003c0394f87801e3e1a835c02320d53b1676291f4a46b1a345a14af195e21ae459c47f38ec61fca919c3d7119148c625984e8a45f01447b180a4a047408c0285133a266013a916c3cf1bc7378c3d4434b86960932915c00f00ed48a601c8e2f20463bd2102c03f041a0814767807ea44f194418e4ef3871e3bca912c48d07f6110c3df8e0f2439488e39f92218ec2088290fc13b045201ca90ec2f3023203aa0abc09102ae03f290dc2dd0551486609d8072a42f111c90ace4300dd478e28b91e2a427136426985ea8fdb0204041814f04861fb21e9c47b07a54846329850f1db9483e16f80daa41b168c1ea520b8a363ea41e342a783ae07540d182a70bd5482628a83c385e60f0c3ba873d0ec203ac005918ca40f08d403c520586da09b2901c03f1da23bf2814c03920520ee2900c12508fe47fe20d8fcaa3fb048403851fb9c1e391c0748f81043547e62ce851523ef0f443ee852ca3eb00e41dd51f386ea47628f8c4d109ae3ef423051ef8936251a8f6c0bf080d40ae223902b0f9147ae04a83f0a3d3180420051d78932033c8eb83d4a3cf19c42a851e58712081c14549b1804a1ca4035493b936224ea8f1c68d0abd0bd617a81dca3c3035c34951df80660ed28eeca9b081e2a1a8edc57f07a126c61b889b0a3b3126c0bb4dcb8f560f321d0c35902ca0aec1d049b186de360a49dcd8d06ea372a04ec9b11276027c04e4ac19d7601aa04ec09d158124ee49d88ee91d70a7c475493b924e028c49d51d7a2663d2a855c00f215547562c883cea3a700640ec51d189120f328ded0ab00bd208e0658822961700bc1da49b191de267c05089b094e3049c038460d88b2180433e42d986ce1a82159c14100e502be30682d9015e0aca535c4070d250c567fe8f5a86170c54185898b0612263a531c025004231c2185c31506160c3c5314a69961628ac27b8a2694c312041e64319811a00948de80ea86270a4418c8a7114d20c4c4c54315931a298418a8a6a94e30c64188830f132d0c66149829114e2298418c898ca38f0a4c14891c6a39f04fc1a151cda39a29e4534830914e147368e68a6b0622298a8e6c30d062e29828e5c0b50162006a8e4c13f0ce611a28e3c13f072619cc1a051c58e7a1eaa8e1c1f5053e06d28e0c5a922f902ee05d801aa37f07642e882aca37b1cf43928070a3770f1430b86150af946e630482aea36f2bf44a2841116050dee12f81df06f526b615a862a9347273c4d183111359248e24083d2923b07fc0fa8ca68a53248c48f8529123946d61e2880b8b521522387c70f101546ce27d89d08eef1ddc4024b0b8a0613e45854e51878a2c4630b86150ae91a4e7288693162e10345904693881e1a4c58851b18b460f3a1ecc5af07b146be1fd91a8a35b143c3b95141a2820f428d5c5870a5d46a609491a79ff6390c22151a58f4e0f3a8d1c41b0f3146861b1825aa33f12341e6519d80c2018c0f08e2aa33700ac87f51998282465e1148078a32b0ba410a4edd9dba01c28c9c1330d0d1f5e20f87d6a3230fec80a518f82b202028c6c5150441462e01c83b8a3131a8434d82b70b9e189a31dc01b1dbe079416846398c7218ec1e35187801e005c0ed518584b2460e0af8084a247092410f4b07804e132c8914b0589420f7a1bcc62f0c1d0d36356834d06f128965828a2b144e13cc5124b05960e140427d8b04960f2c2c27a8b06a3030f2c3c5846ea2ff16741e7517d8a36153231bc6370d3d3c8620d8f20a2f7009c03651798b5a15da8bbc58b079d45d6272916ea2e700e48b8cef50b1645b28b7c5070e161e528b6d12d079d45ae1b386a2a2d31924230516788c611a420c864922cb1dcc3ed852ea0f341e407e4fe582663f928b1c3c50a954586099842f08c5457e0228384a2bb3afc3d3515b803e048c0354e29893238a489983cca2b310bc08051579d6a3f628aac0391fb1454e7208440a14315442a586392141414e0cd90528c7b))) (q (q (ReplayFast.packedGroup 6 0x3a3c03553eb85e6463400580e4a7d31b8c3fb53e78c9e0dc418f4f9f8d123e7c35986b911914ae695c912aa6c317342eb861526c14f96098818ca7c714941e353e1886a0f1a96ec58125b94f7e212811524114f763279362a7b71eb49544ee7871e3b9a9ecc64d26c54f5e7208448a7ab128423253d3824e010a9e8c6150af54f3e1eb85bca79b193c77453638b064d8a9e5cec91d051bf630986150df94f2676f8e10a78f4f1c0cb53c5a78a11a29e3c0b303254f1693186fea7870c5c43453c18a1e16142965211825a48429dfc2f3022a3eec7ed53bd8572036a1ecc49f07b14eee217813908c94ee62c2911ea76f043c8708fdaa76b121499553b383de4122388c47f0e214ec601f938913d94c3e099842f261d4ebe094864d1db94eb63f78d5aa75707fc91453a986ea05da9d3c1a300354b2e2cd92caa74b14044e553a383d213ba9d0c42f02054e7e09f8468a73b00c490c539ba7263caa9ccc0cd0226029a891c2f322454e5e1798651112d4e567708532a727003c8c7539185e620e2896d12d07714e3e2728dd6a43308bc90c538d9f8a461414882db1c094e2e3cc87e8a32705648c95389805a034c97847dd8fba14ca9c3c41f24114e161ab825a9e67042c064829f1e654e0e2879000a5f70dbc6cc4f478ca61f0279cc10b25f63d1c79c4f358b0e3cd27a4c1551e92354a9c0c11d014d4dfe2878798a6fb4964021937b86da4cb6065932ca06f321481b9300a6f30d6c3505377883e44229bac04502c94dce1219104a49b04649265371878e4dbe3228302a6db042c97dc2f325f54dae0888f50a6d30a7c0d65367834612fa9b2c1ef03b14d8e287852ea6c31a1437b535f884a48229aec33703b14d6e20f91aca18b0b1c86251ff883647fa7bdcf7b01c905d61ba849d02e94d66148829503b14d5e0a082389b23162c6c85355879e3bdc13453538b4a4b2a9a8c2cb057203629a7c4e52649091e105820305a1091612282470e0d4d3687087a481eb02e407a4f3982aa3ce29a5c5151ef14d2620f811924114d1e1ae825aa64b145c9924f3982163ce29a2c36506ae1be29a1cec90a2a4cfc710534187da006a99fc7610eaa44ac1308f78a66f107c99b533d8a2a44ac99dc7570a611f060bb87c108954ce6287858722c91e063c087e4a66f04342214091816602443435037884a40da99ac375091605ca999d0010f7e4802998c137085e119a997c13504714cb608e81768e6f03246a98107011a1cda995c155084a11c2994c425206e354a771d2010ca63b8a993c68d15ed377e6ef83c6a64b09242b040f586be03d40b2532386ea09b2990c03f005a3b7a98fc251010a0d6414341d1821e046c0948d34838307440e0507f802241fa98ec291052a076a98dd2f902020254851531989ee234298bc41f022e111a98ac38f068d4c4e1e2854ca623011c7f1530f82b203fa6c5c129024e362a986cd8f025a3672985c25102be01fa05ec255230a146c2d68579017a0a1c2f1839b0d3d4c26115867b0aa14c1e1159266a16f066c85b5305824640b2981c549078a1182980cd5319094bfe0ea918704ee020a97ec0391de941161039044a5f710940aa80e8a5f30a5c1498100a5ef02040b08fe2a5eb13943468b2aa5e728dc0554fdd82663f72978c20b00bd41d62199074a5df0f142a752ed8f4e0f4a156c60305594b762728ec4a08b0a8c0ea4e059d9e411205ec2550a364b747788579050a0a1c04280bd06ce0b8c70252eb8c3202fc16852e9867e03bc1a352e78ce218da972c285050e0b8c10a4b5189ca16243468b50a5c70e2414552e1a0021e928e1c02923850dee16b837aa0a7009c82952879d3e4a1a18cc10f063147f600f91fca5bf16ec7e652dd84aa45e296dc4bd1d414b662fd862aa393128c8e44ff982263fe296bc033076146e616f91b8a5ab02dc75343ed8c320fb2969c51704414b4634688e391c2229c35f88e2a59f0ab40ea52cd885e04cc23252cb86ea09aa964c67b05f13b463ed85309d4319142924e019d4215d2259c4b31c0137ae39388069bcb10b48794d178b2e14b217cc42f0272119a0adc13105f2056c07d4cc1846a01da0ccccc11bd637948c881991a2e33046f587c91e363fea6f2c1990252345a660ced11bca4a7466083bd1e623b446f2929d19824b1e1de802f24054b162428470a3433bf48d08f189da33b44961c7a714c13b467db8481079a1e9471383b9000206640368d169b23139446a41999da24a746608199077a37920ccd2c50f5e1d2c3d3929d1982066479681051b22497e24c92469b234a746608d59829e3bf20cccf111b2237ac96181991ab2107c92f8e6aa58b0f348e892c39b2212346f552c189324832768d29d198200ac7688f2ca57f474495ed1c51aa54aee0a38e6aa03f08e473141999cd64a746608efd005600fc78c8243020a04dc07680f11bd6006c1e381990a1a464480f87c6a26b16148d69134a5731d443ae52b7889e0f1a388c41b088d196638888050cb142ee09b842f00ea004485d4d53820e354a95ac2330a9d4ace76c871d0e6a3622852c107214936467368d90a53f008c94f52b180920efa957c5fb0c494ab6788880f08860f04296476b8ea21daa955c3fd089a3cf2954c585079d4a9e0078082a54b16cc1ee4f6980723da403652a38e320142950c5770af60d9c291869ea53f) (ReplayFast.packedGroup 6 0x412c11384db21624b540eb90331cee506425788749883428c9fc4091a8a208147519243041a02dc2728c4120ba429c3c78fb7210e1094699802500e204149e98091044603645479231208931068538c199d7e1e3a102d243040a3bfc6da8dc3189a2f049638c01090230640cd91f718c230642e682bd055e50c47048c59188219ec09f822b26294b1e1028eff2486370c5e08db5189a30649fd917aa0b7056404b4eff840a3ae630b861912f9370e017803f040a176c2ec85cd059a0b3c8cd84df034e477c00d84012206025a6dac2050bb217341de8f5f252a137a6a2c7db2781081601f944904091fee01382f79d722982102c20d04090a0e24088ba841b4a2c96342058506083417b8205005e3fac6a287fa840b00fc98582049a8b00fc7f5924319c6109482d80808ff700bc9218d1d1abe466c735921f084a37cc082920900851f3e24c91f685ef083414192430ff60bdc67f8d792336398c6e182290b2a14546da8ee3265237048818d4485ef1fec106828305ee490c24091f71dfe1f3c679919b1b411f3e014944d0f9e4caa77fcce3233635a23ffd4591aa50bde3fd820d007e02042409243050600fc0178029029e058c0b087ff00be517c17b82e505da33cca2691f70f521f3c6938eff24ba11d42db8d230d12512a8edcf6f23211fee1068283248636ec68e8d970052466c7358df3020a1454a2693290f86357c8c891031bdd08363fd820ca0b7120401f930b029e0574238905b0ffe1f44a1087ab23b51fee01f802f010200fc985815d20b6034c7f1420d8506490c1068dbb22ba35e2106c28328aa066c9218d97007e12048fb8da11c12363ca188d9d041a1fec69c420d807e505c2579419041a4bda704c027024e0a7c9208e090e4e1c7c3aa8e27035a13d41db51f78a2a132c2ca91f6a89b1d443c8944ca8ab046c01380710e4e1c7c39187551c4e51363d880cb090a0edc20b84fb09e644aaa18c1291ff650c43924283807e0a0ca24c02f1dbd5056346848308e94ffe0aa9454a483009c038505da8a2364c4d3d0a71347145c20d910a90eb121458e4283807e21d49858283040b00ac102924100bd081601f930b040a1ffa141c87525160a0a4bec4e511791e6e7468f5087a316dc9ff4283850600fc01780830b16139401f887526160f42141c28310ea145c8538feb0f2234fc212879a850700fc43a802f1fd60a0c4be80830b1600fc98584e507a3090c1278e110a2e416c02f856102ba09d43f881950f5a0f424beccdd0a2e109488590a6850700fc040803f10ea4c2c7f5924302ba41743ff905b1c2250840bf824f050651442bf8029289250542db822b0a8a150c72c8a1d2492010c093829f134625f428089a6a893143c265852d28821f6a43ad2c710ea51248cd94691b72162ca2654698b0250fe28784e51e32090ca1f4875a58e21d255ec29f05e62af2a33c7db0a5921d6a2484e51cc608a443a858b008600a4853829f03361e3c3a781ad09fe06caa32c4b50a4a173c26f544d89ca21d6731802b007e490c43a807f289a517c02f827d11a921d6921824f09de21d2a31c7bf2321518604680a4a8bf39ac01582f701660ae415b8165220603b400d81a70bca174425b8401076951269639448a8bb50f47fd545b8c3e2cea91ac61f2469516699587d58e821f52a2bc7a722ed51562129442a89300fca2494538b16020c27282430a2e50fea1f8560a88f00fc0419243049e13bc2c59446a8a3162ca27d16d214d49de93b8346a893513c01f8cf92892020aa27c03f0106513c6b9811b004a090c038943d8a2e1c9c38f87611c4e50f2a27d4491e31513610c84ef00be0ae417b544b8cde1bdaa24c2430a2e3de43ae8791214d511e272887591aa09cc43a544589fe06b2a21d2c5204e429aa20ce27214d50fe3f487eb0eb61e44a1ed43d04394ee601293b8a87b002477a543b89962a829f6c07113974fb485349a59396261c0d589a4a48338441279240814b00a408e80a4a57b4af449140a5853e029205bc0b7081150e60cd92d2a86f109408882f32447066c28b92231ea1508601f930b1c22093ca105435853e06ca9fdcfb727f54b8e11592e2a2bb45748e84e09824e0a7c70480708f67141c3d987a8a1b30554995842502164362102c02b05860b3c102826f00ed50ce1eb8b1ca86339048c8542f972e2e541684a3994722c942818b26a85b139430f8589169d50ae39c87cd08e550a639887529dff3bfc2cf8d2a9dff3c1c77f8cf495432a844f884fb1545509e0878d54a84b317c63082d0a847167c77f53e582b24f92340c5d30d014f2683687a480b7016c9e45421807e01fc0bf8288a83308aca0c541f8fe2157aa0ec11b0b1626c2a0dc10301fa04c417f54198b6e4fdaa0bc67b277550566f98d5d0a2e4edaa09c50f0b023b2a33cc6732775199e33386788643040c07e8321064e0a2a742c5d71d09504633f940f8ba21492752cea5024604246434b0d97ca048c6094a6994d22c3458484fb14515036093810f1905502e07280e9001650261e082208403081c10082d0a80f107c224540585e24b4aa01c6511e415006241868d16454ffe33784a30df5479e11591e6a7fb0f1423353fb8f4e47429fcc67b0a9d3a967528c96a7ef0e4414553f5859e0af406c53f385220a540e953f183f644aa9f7c38505114fb6713871e80d7)) (q (ReplayFast.packedGroup 6 0x5445c547aba47e1eac92191d1a33e1e9c788811f232145e62708ac184aa146c8bc47ab80b60a4c14b842f1dc6040c0828137029e12245608b5f019205bc78b87ab23a12b060128ac0a48748fc02d8b8309120f2415a82c3019203542548826a47f48fc8b68b72a47f2f9c91f915d174148fe0648021052a0a5c019801b006e013438a8eb50e721ea46a9919f179a32e4614523d826e3b8a916c15523c71094814516f8072378c89e482387f6208a8b6c03f289145a64dc83111355426e09c8ee29f4f0ad416180dc907317cc942483785260a4441c8837061220ea77fc295052e00cc01f801a80e708d40394ee3885e4be275fc66f02992fce707923897df428433a8550929f106c65d47498e923d2a4a6d0010e3d252e01a90ec929312a4482c485104d1dfe25c84ea8ebf05bc92e879f0e8517d623f8df08ab3002c7d34427829e0c240b6429b843248c473b81d683671a340ced41f0f29054e3df844a82a3016c0a9829b036605448268c9882a3054c0a8819d053606cc2138e63004600e411682291b1a145c0cd85f51a6e39ac09b8d9b08f6106c8d190070f1e1e9c8fa85590795109e8268d7683670a6c0ce815102a6016c2138c8f03360c7c647802919260a7c26581b2884f054c0a8805b25fa1e3c40793c106f7130488a41b3a7821d5c0d9429b833a05440a9829b21e20dec02d8e6b0066398c082822d0452162c28b8427191232e46658429a3464bb2213ccbd053e00a4179923f28ad0dee02d837a8537054c0a8819d0f9e109c2c2850f00b60a6c2728e6b233204dc0828ca118fe093c04682f30486020c0428037029e3bd487480e4884f16140ee437ba09a329a18fc2291cc50a6e02d8ca51cc608a47718ca083bb00e49164151863e054c02d815103ba330c28b8e63045a08a466280430b023b8a0eec151063e06740a98021019239ac7318105045a08a4021824b03ba36e20a8c31f033a054c02d829b02a64664021831f033a00840648e6b026e092c0648021007204746078c0b1a7e4bf4179878f0e723d44213842902a10c7e0ce815300b632545f78bf31ae600e40108517033639ac0198e63020a08b41148d9500860a7c2fa8d331972364c20d8653235a401c38687db0e9a1dec04593d9035a0dec18f45f583361dfa14dcca30ebe39aa0eecebf1b6d067e1c2828a833b39740a9c05b120a252467690f118e50546179808d0e5a1ce491f8703270203942fa829b033a067c0a9815103b925264828eff00b6252464a805b023640c44a38cc50982504a4a4c9051dfe016c80c92fd0f1e203c8188d950a1e16047be8947877e3ec2482ceff0aa6016c84d84e50b1640c406b83bf0932032c4a3894b129a086491885bd0dda24144a48501129d426e84d805b22e631aa295cff3006a0ed426084d50a563ef48b4509ba83a426a858c01f1c51426e77f805b22e640c49dc8c98a0f7016c8184eff80b63bfc83d8d731946406467c507b80b645cc647915d18d937962158de4a0db45b48c550618ab242da77fcdc31dfd414e087808d20a541160aa8d53084a50aa0fbc11d053e193c0fb50338c920be277fd45100b631cc819904500b6330c1fd8efea08b016c662805b192a154c06b80cb208a08ac1df84e5129648c4274851d27f141168228042a0bb0bc40a7907aa06f1fc48f1503380b63254639811b0a1e40dc06b90452066010a822ced50e461cbc38f8e270196435c052503780b631cc64a8ed50e3e143c8008cc29f17066c9a58f8b231940ce0659037027223c487183ed0d0d408e8c5868d1fcf1e4c3e8846e9f7347f47dc8fb28eff023417987050eba50e23afc105233204dc0218c85053e023417994390eba1d7c397873d0efe48f40524eff998631cc64a811b24821c94720902c9dcf21a4924881a9b87008c6e14ebf8ca60822751c2f32871387e01c91369b8707ec9144db588361e06885918a899f13942c081fb0996131e8b791f485eb08a409a8078849700e40fd90231de907de9f387810a6507c614f819b00521ccc39587550ec21c040d981ad26964b4c047808b098e133c0f881f704960bd2630c12b0ca6112a62cc4b50a49082683687bf0e21081620d90288123180c158405ba486081470f8ea304120314048805b059217342eb85db077a313462c84811c1236d46304c5998b2016e02d8091040a082475192431b863afc1e48e5d1dce33cc6938499209642c496a92712066506469584af1d713b9e75f820500b6370c0488ea324860314104915d1b42120482590b107e640cc20a94190f7236943d594229d7f016c6e18091040a08247519243041a365c6f9904b21624b549389033283237dc257848b1d73187c5904e098b2a0f2c3d487b10f4a389c3d3880f0a2a38226e1c515040a370c75180c50b2a120449187a70f4a1ea44078e270f62382629683b709e6105a6e1c091248608346cb8091248608341028e5d1a3a3a8c062848502363b5438f87231c4e1ec41db841709ee13cc7ef4db5a096089c26d909b080241fc1c7867b23260c148e740919d72024262cc2bd059e081406c8ea2849f143c2b087e90fd61d6c3c8906122090246048805b840a3a8c01f9389261608240168e1f2486016c7f3824f034248c42748ee7237d0246a238091040a31641068e5d19d931660488205041200b4751924328d2083472e8d1b09ca) (q (ReplayFast.packedGroup 6 0x21a61e98295052e006c01b802700da1c7c71387270ec2016c1dd911f09c22b048a3906117150f4e826805b07a6089c5ce872116dd0f4e006805b25ee02f45b79173182d015e1c7833c803b00bc02b8b85005e00d45b7803316be0034007801d07a62dcc8bd87270ec20ad4160820f0522066c7168b8b10d208dc5bc829f03ea2792434c51b078e1064019802f16be00d45b7800d001e00741e98b730f562d943c1814f010e090c89947ab85260a5c0ac813101f50f4e7788b8b231e145c9db8b6485ef19c411b405780ae003c01982f7006a00bc1e98bbf1de22e8486780330b4600d45ce81f326a90f4e00687ab07a5211e7168249106f3c4c13447ab8aa60afc15a82c1173a463c5ca8729174a08ac107825b174207cc124884a8e530a4c148881687a72e742f18553057e1a8c149829107a621a443e8ba1053e1a345d28bc3071e4c2a17bc01d05ed12767db92c280af00cc00e8f691771003602b849d22da2e145fd90b100191276006911b22fe1eaa239c23b10910f4e12e82c1056a06a40f9820f10910036006805717721eac2ce8b9907a6020c01f81dd16bd0f4e006805717721eac2ce824307a600343d5805722fe2ee21e9c515052a0a443d387ad101e1d6c3b6852d269609a42608b9d03de00d40ec41098492315a02bd2f9021238a441b83d32136015c7db87a71e0d0f4e15f82c302ca021202cc6a30de9015602c80550035015e1e98e2900ae1eaa1e9c7ab0b461eac00683d3106e2f0c1ba849d0e52032c7a043d38212211c440800d1c520f4c84d8b95108e042441b87ab04922efc28d85790d12122482243d3908e003408488370f562ecc249888104922efc28d85790d12106c1e987a50f3e3d6423948479c52003441b87ab0b522efc1248847176649443d3875b216e449a423ce29001a1eac2d48bbf0492042441b909b172a0afc161816502aa211a394c00d106e04143948ee3020e2e52394c00d106e047c5d941099c5220dc00687ab04864be4084867b0e524d4c3b687ad161a49445d94b0d8f5620dc121872926a61da47db8e29021219ec02bc25d00de45ec0828b0d0462015a394ce29021219ec33892f9106e00345e18c5b24b63edc3d3925082130b0471487ab04ba0afc12d8243001a0ad41498291021216a41d2833f04621ca460d913317851ca63d592f904863bdc41b410982124be43d58e29001a3afc12e82c1056a08445ce81f510bd0426714883705260a44394806f22f60414084834504622c347718bca8e534be43944ef7893a4d4c77b83d48b970fd42e551338b46392a0a4c45701e20522714c7ab106e38a41b6825d22660afc15a839d267e151445092f98b461eaa714d16d16f200345d2801f1c5220da899c00d22662e943d5913304ba0afc15a839d22da2de44368ef90e463edc75a87a7079e09947e451338f5620dc12e82bf056a0e741b6886ca24f3afc5ce48378f5600345cc8837224e168c006911f17313afe01a8ebea24f00740138be51d7f08c497b483797d61eac41b836f180600345cc92f900de3edc3d391d517fe16a428d87270eaa4a645fb866f0a92130426d91c317c920de0068b9917d64be43d5825d057e0ad41ce933f10da20dc2a288a10b4a3afc6014eff846640e239ece69198230220b4c1f31091015e15f82b505260a4419e83450ce20e92006c057249e4f6401f80571cc608d40b4800d0e7a28645fb473d8f56097402b8e63046a05a400682b50582083c39e8b8314330504735473d8f560b0c15a80d5143105a63d58be5182a2dbc2ce81dc801b015c3d58e63046a00345b58bfb03e6008c2ce9132801b39ac16182b501aa1eac160825d041e015c73193d9006e04d41988a1916ca066c01481f5011a214440c8169001a1cf43eb4a1983e6226e0678818910b00842d181ff2265015e9ec803f0f56097450c8e63047222145bc8c3d0a2a167402b8033052a0a44893917f09821ea40ec8eb503de3d2c0678b78910b28643d5805704ba0afc15a839d0bc61754161829106da3bfc7358885267e1a1422f889b01aa028440f533f85260a44447c885111e0c444524a198f56015c12e82bf056a0e7450c8eff16f2504c604802303e6168c8994a198f564f641b68a19007e1eac1b6941304ba0b0415a820f16de07fc4284a198f56504c12e82c1056a0a441088a1910a206ac4424a198b4607d450d89e70a86286202bd3d9267e507c5f2805727ce4f6401b87ab03e6008ca10c04f1c4a44aaa0fd4130a2a2fea99fc7ab267e2f94a098bfb26421674019825d05820ad414a8291224e1304a0ec21703b1504e019823325ed4cfe9ec933f27cf00fc5b5533f80ae4f6401b87ab03e6008c02793e7267e1c6a02bc7ab00ae2dac01185a327cd015e260876527b21eac2f385d505820ad402b84ed0c5607d49fdc86109e621729f3c7ab03e644ca6d8cdb123194f660198edea7830a4c14b93a0a7730fcc26091dea703066c995c02928694c561148146a61719c419f52f7852a0a4426d81daa47f165429647aba47e1eac97b52f9820a04a40878bf71dc62f1a97bc05b16d64bb624083cd25a71e94713918aa58f137c1da52858ca620ba924c3bf1041490e149829116ca2dbc5bc8817853e0bcc44147aba47e0f2415f82c30f5605943f3881702aa05445f04817a486016c15a82c301aa032440b524380b6) (ReplayFast.packedGroup 6 0x35440468fd71bb2107c735813b0332041491249578e024a2c02e47d58fae1f5492e477797e61caa380ccb7004201740338d0d00663cac7368d51007237640468fd907f61c54396939880bb361c02e8d0d0e0206643bb89571ba60ef465b80391f711dde6c380cb0eee00bc1d8820d1b5e0fcc38081991b0e0174686811b004a374c76a84990e461c943978f17015a4cb42578317107e117c4654daf8e02361c02e8d0d023637640a68491107e083425847779b5e361a380cd8700ba343408d87011bb21ddc6e98ed50e3e383c2448d531aa204e4257883e9b5f422465b495780ba34348ae8d868eef08343808dd91b0e0174686811b196e032476a871f1c1e354c6a8813921511c061fd8d8700ba34343808dd31daa124c75d47019b0e0174686811b041a32dc064877680bb39ac08280331b0e032c02e8cb701ae00e44ab8dd907f61c046a881351bba39a46d74ddd833237646ee8683250936be0cc80211b5e0a7c7a180ac8e03361c019805d196e255c6ec83fb007200840658e6b01c2023485281470e56493c380819b1b5d255e65c8d51120f121491648c392aa241c281895691570f9c9f1405d841a374c0198d8700ba32e495f8d5080bb39ac0828dd31b0e376424980cb23820fec2588cb7116e22ac41383a9255e017446188c90a022162a26c6831195512e94c8d0ca893023408880a6a88f09640434777a2b61c8c32eceb50e5e362232dc2571f7d0a3e31986570eee0a3a2e4c65b0b921972a1cc29105ba0b42a1ac6b7168950ae36f86a0a02700e48094749819e1d22718c0231c61508e0ff81f5194142be0aa90aea5871acc96147ab806a1eaa41cc31110711cde0108736a3cb088c8f240578276015a39ec0350e794bde01a92f687a70e441e951e78b6e479a92fc00f19712fc60068bf0988f0074623522f804248ba6c4c0211b110a9e9ac82a6a217145c88592fca06f4bf427290370f29469e31f83c6a0130b6493f80849a271c2c38d4cbd997a344c10680429eef12448d3424b8046092a65ed29d19793d0e39881fb2545379e2468f769b1b071c7a14d13893a344c01994231bce402477d8d8ca013126424e8d13079a40249698cbd0f5e1d2c01f908124bd508e24683cd0f4e12746898f111cd604148c8449d893a201a896c4812259507e2418425204548ee23c923aa7cf3f148c28e04a15f354c2448107019242ba7bac19b03ea211a05cc02b007e3bf4883910300ee059405c80b31ee94ef68248f18a6bb07fc9ae53a98b6e19bc9899084a6e3033440d515f9de23f148af535d8b46475a8e0c021091a03348e053558bca137a423c58d108d4d4e46c8e6110bd4c8e2ba8e011f514c3e1ba8198a357143c8d5530b8b424c8a712c0511c4a4fc2727c5e50ba210022b6c56d1c9d449e0c791270325485e0949216a5f304b49204ea98d1211ba5adcea90ac31604272850f0ac12d5e9ae81d695f33c4c12d4af591c62be45ab8b5b15e92be635786b70d522be25adc6c90d662d6a57ac6af0d4e2bd25adc6bf16b54b0e35386b115d94ace16185e9080d491e2429246a4cb15c40f4877ea25b44b41e652518772409c962524b826e30d2842c66f2109490e5f987be9fff09547ff5219896a137a159c235056547061fd92b2a2af143c2c38e48a2a300dc77851479cae1be2899c2350ce24702893c2e501b5439e2d583dea1630c0c3239370a13704d49255061807e021a829c2f31f7641163bd831a8977079c25d84ec95f7136c7af40b5816a2bec57586b716852bee35a86cd15f502d636486c70d5e2bba059c0b3016a020266dcd110226336a817ced711753fe67cf88cc9ed3147425f4f4585964ef27a0c0b901da4082789c08306c602023fec4db0ff93bde33791c0892b12549d44eef8bf6189a425c85f10a2098c42547418e821d8c7a24ee383360bcc014808d21ce3fe275fd1d50b221e9c88f875b1c5300147164b0d83f62c3261ec13b240d282614f8a0891130a7c4444bfb82663b8a5efc21100bd015e14982910452015a434c12f1e591eae16082b525ee1cf4113821687a70a4c148822b2615013e0fa8852803b0f4c00e8869009e0a5414b801b006e45b400685d505820ad42f4829317be1eac107904b08024c3c777915116c91eae5ef804f052a0a5c00d803722da0034148873d109a3bbc5b7829f16f21eac8298b6497bf013c8b681ef0e7a1c845b78b0d83ea2dca39ec2950522136c0ec404f852a0a5c00d803722da00340278b0d1cda4e6ca09873d1cd6304c5e58b6f020a0bcc046902f22ae1cea586c04f052a0a5c00d916d056a0b0c5af8b9d2096499406d8729819a2092027c2b522da0b040d4820f052a0a5c00d8037001a0a443948b5f1742008c0f9804f109a1c5414f8ba50f5627945ca4729856a0b040d4820f001a4e6c6608729248607cc5864729983e1ca45e64b0d80460a44426804f0e2a0a7c5e889e5811a4512434c01d052a0a5c00d803722da003416082b505222e146168869182a083c01181f3009e1c547db917b177239ac426813b053e30f2434cc2d003a45b45c2800d05820ad4149872117724e6c90c8bdf187a0bcc10b81ff109d0f4e00e805b07a62e144348c151cba1c845dc4869803a0f4c02d8b85001a008c7b48bb9243e4e6c61e872917bd0f4e1e9904d10d2016c5af85e7058213b46e18ac1177d))))) (q (q (q (ReplayFast.packedGroup 6 0x225444588df06223022424cee9056a0b048b6821702d2179c2ea8f0b10922dfc44b800d17ca509c26f885a97cb178c2ea829505260a4401881d3045e3bec5bc8e6b17061a1409786531e1a2d92424c57f02d245b47748f0b0b8e0ad4160821705260a440ff8849109a213c5f28e23045e010c184831110a21ba44314e238bce175426f933f18192f960ff85e70baa00340b38e2309be216c5f282389c4700c49f88edf098200dc71080211c453c2e2f185d50526308c0068e6b1cda04ec0978c290d0a307c5e686531e193ba68b681690b5e0ad416082170bce17547748f0b249e137c6038b0d267f132c42d4f0b80ba178c2ea82bf056a0a4c148839f0cfe307c327888d267d3ba615a85d50c4e0b0410b85e3057e0a44785924f073e19fc77481ff10c221344288863062e3fd635f81989e17179c2ea82c1284e137c276885c9dd32e449f08b789d271c9c7648e20912f13042658faf16dd05a62bf82c1056a0a541488169112e0f242d985ab185a2e8428a8b07180e45b49f18217003e01b439380351d923df40ec4897a2da05a47498c470afe3ba4785889717413c2e006857f0bce178c16082bf0b6209543f3869f02b213b42be850d1e162e549a683ce9e1744845b2934d25113ba60b48e93188e15fc9f18bab1846007c28a85b100da2c1c7748c4f0e4e30343278ec9006a010c296822309824c72749c5270b5a0074611416982d2149c2d5801d175645b47d194549ca7433c13444738a4e007414a829103de07d4606802d1d26074a0b4c57f02d2394c8b685e70baa11cc26084df006a3b7c01b8f0b22522eaa785cf0b22522dfa239c2b50582097410b84731f5f00d49ac4473856a0b0412e821708e52176430885d09e6216a729c2b504ba0b048b682171ca600d42394e53a2da05a47d785151ca53ebe15a82c104ba085c14a829103b211cea1384729ca70b0415a825d22da085c2ea85af0c4e45b4260857f1ca62d7c29687e51e36201a729c5e9058607fc430885307ae0ea42038e5282d309742bf82c1056a2ee462385af18c645b410b8b8503fe05a401a935909823ebc38d870b1fe905a612e8c15047605a2a2ac01d16fe16ac5c24be589962f94a25c13b1cd5509e0ff81f516dd4fc60189358a7c72dfc2d98b72912f44845b9488d911a0c2444b53e186de4cfa90cccb1025231ba709ce1311b114d629a921890cb1a9c4325267a7fa499a9d0c03507614e6635489dca6b70d5c13c83a4a6230d6c34f4e9183a23a4466f810719dd4a2e2cd85991b9946ce2ed8400840700b41014e91823e3a42379c6f30b8d2606012898088770d641ab9060887310ec21c515d8d7a1aac5584b37885e10ac04b42038406277a4e7c2cd2621271663781fb19ed26ee089810f1a4926060948ffb130202b221cc9cf137610e44e24b1b8dd60e8a552c9fb0a022a9258cc4ed144910fe2178460887710fc21d843d163510fe58c843f166d41a6095804299b70d640b249d993a61aec35389d893bf06840eb476f8ede277c094942693bf1dbc66d49db9f06010a4ebc6130c2a1bd24e9c9d713b61abc4ef498593a641a44c284f7130d41a628191b293a726244ea84f913a5384e27d88d49c0713e446b4dc9831603726d7c14d2742050a3b7c12702221dba5a5c6a7148929264f785011535291e5238e03169629245a44c3b98762e6c5db8125174d30ee6d78c3b02422fe26d7c123025a2fb26bec35505fd351e0238080995b00841fd93988fab1f5494e8cac9a0700c403a4b7b807e017a3eac7d51a062dec6be8efd1fd636ba6a2d35b1a891f565bd8d7d1fae37244348d472516010c23d8d590fa92dee5bd8d031c2645740214e1396f6340c80c820d19592dee5bd8dc91cd604dc6a38155084a41a46a94b7b9c26010c1068b7b195948fe2c4861f16b148962b7825aa3b7148c1e34e139c2639ac08291db2279384e94c8d029bc319347904daf8ff2351a5bdc0cf23161e4c3dc923a969f187c5a74b778a363f1412a8ac11d1602142bc8e130a9117de3128e4d0bee152225bc4b700351dce87183ed08060fac081434f84ba0aec165839d041e212a126c63f0d3507e6241841283bf077c8268cbc83bf077c28a85270ee610640198e5d077e0ecc1d8860503f2054465f83c70a42137a0fcce6d129d077e9128e5d194200a40cd851504ba2ddc5bd84cb0a5a1f6c3ef8e471c4e1d446d782212256090c1a781df03f2020c01b8ef51bc2022c12652258afe16042c98cbf03321f9c7928fcd029e324c4a792248ee71dcc3ed904d197a010c1df8765098248fa6d7ce5d1ef232820dacdaf0101012e011804a835f06d400281aea6eb4b146d481ff19494b160fa81fb19614a16179936d03363a348c65225a58a44243e651c1890a4372844ce6f26e939ce2e78e729f7312dc0d34f4395960c245764ebb8bca177c21a4ddd80464fc26ecd3d70fc1374e65e82f31a6d2d1e28a8db494971bc425544bd834e17942ef84bd27c1292627c8a4a948f291c5a38a4909e6293a5a3c50109f62d1a523c50309ee13f45234daf818210226c3c04901b935463a087e48eaf1d5c7104d0d8e821f2265bc537078d2fce2bc857503d213b24abc3bd1c2d1c062aa8b2480bb017438089571a1a2fcc6ec8fdd1dfa1fe46a84bf38e0201745f9928b1ba52fcea2589578e0201744ab8dd310d2) (ReplayFast.packedGroup 6 0x45c2bf83130b7216ec81b8c6286270c4c084828100b61eac6234313860e0424140801d00b60a5408b81690bce0b0415a84eb098e16e41898215182a07ec272887313e6294c13f88868627178c2ea85b90b7619fa140c109062609cc2638083006e0ad42ea85bb0c4e09f413f81690bba045c287852700b615fc2f384e50502137c51283d71dea1e543f8855f09ca11cc26584cf1692187c5c844739836187c5784281822e042429381690afe179c2f184730501131e0b485dd022e131c27285e90586101c57f431382d2177408b8e150626131e084805b077d0c4e0b481170a4e15fc2f385e3062611ce2608525078e106428791ad28cd0c4e15a85d5021216ec31381690bba016c160829125fe085423983132876306a239caa313ee13d455343138212016c16082b505224bfc10a82bf0bc605a42dd869d154a042402d82c1056a0a4497f82150baa16ec31381690bba1ac41898a2507ae2922189c2b50baa189c550429596fe16e45c24281806a3ebc13e931c822f05a408b916d1715045e0b48117189615fc1409121177d0a060b48117189600740848e5d253e305a08bc10900b605a408485bb18ca0ad42ea8627057e178c16182c10b7250942ee857f0bce0a541488b8b022e4f3c1408a2509be397401a8bbf03a60ec400f8223187e149428a864f078e3b74226812d18ad0a060b481090b7216ec08b93cf0bc60b0415a829305220a0413e82152742183419f91cd187d045e0b48b8b02120ad415f82c3058216e4a12857f052a0a4408b827d042a397428a8bbf006a076c2609124822f05a408485bb18ca0afc16182c1056a16e4a12857f052a0a4408b81fb182e39745df801f006a074c1118c3f0a2a4f3208bc169021216ec63282b50baa189c15f85e30d3a16e408b827f13de27ec35889f6822f319415f85e30d3a0b0c16082b5284a175473a81170c9219fc33e9199177e007c1898223182e132c99e431393de1b2c4fb410982d20afc160873d02d20c4c23981090b6a319415a85d50c4e0afc2f1869d0bba131c1608b8b042e07fc43f83d70c3e27dc52e8a410a8a1aac52d487f912a2892189c2bf02d20b0444b82bf02d20b0439e82b508e604242da85d50c4e05a42ee84c70582085c43f942711260c4c42e4893898e11cc08482b50582085c43f94270b6a17543138893112b150c4f448938bce0b0458c454184b60212189c2b5058211cc084821707ae17542da8627057e178c0b4869d098e150c2a089ef13f24574189487f91264d62189d0771721045e73a8a5b0d5a1afc3628b42821322540848bb902d2317c263857f022e2e1478c82432642392c60a4117803e4eaa084c2bf02d20b0412d8f19112a131c2bf8083010a003c0a7831310fe234c08b8b8302123be43938ec90eda3884260889e822f107c08b82bf02d20b0412d8f19098e25348898b8a929b3e8c26348d3857e05a4160825b1e322d7c5df8bb31117107c885487f82d2131c44a82bf0582096c78c80850626222c041800f0bce13ac2bf88d3177e0924272887e91a714544698b8316d6253492d48d38582145415f825b1df21c9c38f8ec90eda3884260889f2002042244fc2950522219c13493650475222e16082bf056a0b0c0ac8be116ca50bc5ed841b21250c4e15f81690582096c78c85e30bce149444a82b505860f1c20c842f06262f845b2942f11163be2189c895057e05a4160825b010a178c2f38525078e227c21782c302ca020c0078f19098e15fc15a82950522234c2df82170dd2471c11e81d30626509c6048a632271234e28a88d3238e16fa469c293052208f41858b79174a3be4870871e913f0afc21782c302ca053c1498291027e115c0bd823d239a2e943f78bd0912b05a42f385e305820afc161825b0a4a020c04283c7001e01d407888951df6059244ac2bf02d20b0412d80850106003c03a80f10bc617a421a4849910e287a263c169098e145c61844c782d20b0415f84c70e7b096c78c44c796e622540b4857f05820ad410b873d180e2c3442484c68e7b30c439e8c2d0a5a1f6c71392fc912b11cc0b485d505820afc15a84c1112a30b42da85dd00ba189c8b68217113e301c44b9358913f2c34424861f14a1225644a8472912f003c12d8082912b130416082b50996301c7af82171f5d224e2a193f290931394618447382d2212423981ef0afe0b0415a82171846312c01f824904d21da47db8807175600ac76f484982d2224a239c16911262254424847303fe2dfa239c1691092225423985c0912b05a444a484982d2212444ac893184521260b488491127007429385c0911746b438f484982d221242e0488785260a445028311141921260b48849189521ce14982911e520a4c148830d062e280a424c1690bba175416082bf056a092412d89e313fe150c4fe84f30c5628020b4c5e70baa0b0415a816922da212429385ad0b5616a400e94551cd2085c6118627284e3034276906b0e2a1d3c9fd8ddc909345b42ea82c1056a212462394550b6616bc10b862718c630b40ff861f10c121268b68169109216cc439800d16fe39749ec8037181a008c0fd84cb284121ce15a85d5109216c4313916d02d2179c2f182c100ae397433f821509be21cc265888b18363024327886290e70a4c1488887112621cc46988d104fe0c447fa889e91170a4c14885010996)) (q (ReplayFast.packedGroup 6 0x3a7c2a64749986e136c825914b08be4ad239ece6326ae39aa386c141240d1c0624190228d3b143c6da46338a2e1e8a2f4c589206d035608b805b01a916de20f91ae8b4f05643f344c787e63dda14bc72f0503023465640d5822e04242f385e305820afc15a80d50502095414b8ef1001e13b42bd869f1e4a0e6c7ff8287042a071c7f0429784aa04242f382c109da131c16182b501ba17a420385d50c56021414b83df0b330efc8db4297829e04242bb83c50a1a15ec15f82c305260a5c23b92a10dbe0594144810103de04143a48db517ed131e5c18b6b0106021401b814f0627106c928428181aa045c02b81090baa0ad42f482c30bba0a0418983df07ba3e9c3158407098e3b7c01b859917062dac5c584e51dea1e3c7888b27260a103c4ad45998baa0ad431585dd0212007c2cc85a718ad166623b85dd021216648ad8bff09ca3bd43c987d1083636d4380846e8b4f139491488d70a0623522ccc01f0e3e1c8c7138eb525fa3e845ff4313801a0544625428181aa0a04293801d06262dfc6258c430abb268c97e431385820ad43d582150bba04242ea85e905860f7c252862b080e0c4c5c58c65182e11ce30f81fb14790c4e16185e9080e175415a862b021211ca140c2810bba035408485d5056a0efc1ef84c708ee12943158edf006e0c4c6298c5718b613942c08b4e86270b0415f82b50586106c1898b85284a408c6314313858617a420385d5056a18ac084913718ca0a5630f859316590a062ee810907ba0a043d58c47052a312c272858116110a5608483128503177408485d505820ad410a828081ab045c95980d5052a3b7c01b83b90f221ea42ae8b7f251200722aec5d5056a18ac08482c3160a4b7c5b580dd1722187c065895e8627165445642958bce0b0427685d5056a18ac0848035042a0a5453440d5a566179c16084ed0baa0ad4315810901aa0efc57f8b0109ee2c0a06ac0572032175415a862b02120b0c58292df01ba300c30f80cd12bd015e08485d5056a17a4161831300ae2eac06a83bd0c562d7c203855d160a4b7c5cc80dd1786033c30f895e8abb0c4c02b8bab02120f7c23b80d5077a2d7c01c82c30bd2101c2ea82b50c56179c16084ed1766106c1dc90290f2a053c3f88085048609545df84e50ac228e45dc821504de4bda263c3bd052b0b0415a8035075a085414a40d58626015c08483dd1755015e2ea85e90066015c8268e5d00ea0354263845b0801131e08483de81ab179c2ea92c680af00cc2f185d505260a4406a904d00ae39b472e8075188e010c6218685181a04bc329829f17aa0bcc55f40d580662fc402d8e6316fe397487f8229181a311c021819b004603545ea82f3231a1d743978f3281ab010c6238b7f17e2178c2ea82b505860a4491e8c430d0a035432980c9053e24c2189c313005e00cc5af800f003a3bc42638bbe8627007400683131dbe00dc2ae8b9d0b322ecc2db8b9502b21f9c23d841b226a2efa2ccc3130aba2e7476f8037001a0b0415f82b505862feca17808d00b62d7c011801d084a1c322aecedf006e003402d801d05820afc15a82c327363bec02b8075020a1574319859903de169c61c935f17b5169e082800d00ae4e6c2d380230d3a00745e8829f0a2a066c800874d035918ce2f185d5003a149c3428109052218cc2d3869d17a20a7c3298ad08c67042416082bf056a0b0c1498291182630e455e8bda8b33007400685850b3218cc34e8c5b1ffe315a34ec5b70b4d18ce5f08fff17c516de89f801c8b4f00746049387179515765b28b83227e2dba189c00d1cba016c5af801d05820afc15a82c306262ecc5fd942f09d71094884878f23150c4e20d801d0a2a165423d9140822f045c60383131846003400e803509d62e849cd8efb179a30a49ce841f0226482460f44eb8626308c8b6872116e5131e2c2906c88e7139451c4313822e301c18987ab185a11cc5d08b73006a3b7c01b85150212131c5828db51851131e5b9905f17cd11ce08b8c07006a0ad41608313042e4d645b981090baa0b0c03a810507ba0f7c1d484770c56036c06688c307f630a491e8e6d179a43745f34313822e4c846034117a2da0b040d482b5041e045c2f385d50bd20b0c586831309be151c293801d184611cc1d4862b080e3954263805d0c3e28f2263cb73056a0b0c2528be701ba033c48444738baa179c26f8527003a0b0415a820f02120a4c148847314d217742a98a07141e28a45168a2b0be618cc18886bb0b4e195c3e587f488e717544d64313858206a415a820f052b04242f385d505820ad4315816989da291a08bc5e7058213b42ea82b503520b0410885e7022e137c084862b148d045e15a81a905820844293801d1846045c0b481090baa0ad41de82818c5629a20b4c5e7058213b208bc1a91cc62e840cd82b5058208445868e33021227d4160854b13e2146c3bf84f113e50426084805b050211cc62387ab08e60a0400e8109188e16dc62782b50baa189c15f85e302d21a742ee8313008608ac02d8295022e0b0410a8c0d03f627cc4fd89f70aba1acc4f1827913cd11ce08482b50baa16ec31382bf0bc605a434e8313050216e465e8c630bba007402d8295022e179c272847304fe09f411184df182a28940fd83d71cea29543598a5088e729fc5548aa707ae1ac454b431382120a0400e805b052a) (q (ReplayFast.packedGroup 6 0x3a2464692d119152af664289a31901221e642888719112abe37c916b0325257e2519278831b05ac24e810f00b6049c02183e502360744082818d1ac247241c986730946257c842842d155e2af437c85fb24e218ac1a082b706092af6842842d23920e4c33984a322d60d840c88341239e08c48dc4aaf8b522aba4afc39309462f645ea895f032e034c4f64ab38bf6494a557c4a3278a065a4afc3930ce6128c2e086ff0df64f14938819106820d9c74d418d8d4a1274087816b02360744093804300b600bc454861f1a9216845ec8bd5031a0e2c4f686a51abe17149bc8fee831b0f94352849d021e05ac082811b03a2016c01788a90c3e35242d08bd917aa2abc0c6819721c6257c596809f0b8a224c58b4aaf81a602dc4f685c51659237e30f88e311be1ab44514aa9892e4832454ce4d255e0ed2348c1f522550f96082810f0252046c0e880690ede05ac6ad8025223e168c2ca859f1a96358c6b3838f23ce08ac3389277283105ae094816b021e4a746438bdd17b60ef47af802f07620e9c72786050bd60f94454416b82d6149c08d810f03a2128494e8105041a50345828691190249b496f8ef3191632340bf80b709061aae2728b1c8d231284582825d0d2216fc339839327aa064c0cb93c7085a45ac06d82ed0df11a4625083db160a2da45b285af230a3f146468e0509060e2c30f81971cb248ca310cb5b214d1876241923482d7049c087811b03a24a74554811b021e074494e812702d6083464441f98c3e07e20b5c4a1160a041433d90e70b6a4f549cf842b085a4abc201869b02fe05ac84a8d6c82ff13bc74381eb010505ae272817f191a05ac77e417f8c3e2d4c5aa86ab167105ae2728b2b164e2c7459486ab0d221874310841102d6256c0bf8ae2955312846418cbd1e323bf41ef90e70b6a3a1c93f90e31aae4bd40cc419d89ca067497e4aa79f7a377a552cde525dd2a8e30f8483082d2a5e33d86730b7d06ce01c83b909ca06ca541cb43168a1afc5774a7f8b5a45f253dcfbd1ea929de19f91cd0fa9298e5318a790d4e29da531c6b30d5a2aba52bcab314f61afc5584a538cf6499a528c2db05c60762524c41b0c9a371a51ec2c5056e085a503d19302b2005403f4771940e36cc1fd8a3d1ae2047c02d8771194128f651e805b194128f65038db3006639ac79581051a7a28ae140872f0f864642503ca071cda35c2503ca070086016c0ef90af217634f2507cefb160a3fdc506c00f04e6020a503d0bb1a7a109496f81991cda39ac6b881050916436a502c64d272a3782501c47b0836372a500c201051127fe8a5905693fb0b8c0f0820e93f70e9c8ef49c99392277435c89c693931acc36589c88acf16bc7e645619e2605920e8c5611a66159c66b81d11a5e3e8c1068c7c93e70ff4949456783a234bc2b08d3313e60ef463e856720ee34e22b3c5611a6600cc03a89f3077a31f47e285671a6e16ac28d83c721ce106422884771d76462c27687930aea1f4475445678ac234cc0198075020a27cc1de8c7d03a234bc5e48bc70b2e159c8ef83f3113e1dc469a49f98c7218323b8d18b213240522b3c5611a6600cc03b81d11a5e27cc1de8c7d03fe3ed42b383df08ee1dc47e68d35083640a40a781b514751dc669d8e4d0c3e295a2b3c1d10ac234cc019807713e60ef47da83a900ea34bc63e81ff07ae16bc69d92611c9a187c3b88e551482159c35c8a5c93e700cc2b08d330eca4b5c26083f313f215fc4fd8c7d007201d41ed8077020a11dc22d85431a6a34dc956878f1dea34e42d789f293f700cc90149f98066074469789f903fe480c63e49f98066480c3b285611a66074469789f10b2e163469b8e171a7127ce63e81d11a5e07fc69d92af0c3e28ac7da8a8293e32a047da8a2893cf16ac2bc456183a234bc2d185611a5a07d4240920d0f5a1db413482430f523ad478c8f4d18f90f2e7b883ca93c7139412492448ac3074469785a30ac2447466b49a38b4644722b0c9a318fa3bfc2b0424f89ca092412745619a6e268c63e81d11a5e168c5e48bc71e5a493c69892890f4e1eb428a880f0fe214b446984c11a6a477c44f8d39049215824d1c1d1110a34ba4a6c60111af0f9c2004895890211c241bc83724ad1c868a987e083a322543908cd71cba0742469c5151c91230e1c886f683a307446998d2d0e42335c01990ff253e34da44fc45b08aa3f4a443c595223d1c860e887211a651fd6013907320d5074644f81d10f1e0ee20e8c7f51a5a074469b84cb110e1d3c1de8ddd18f9227e01c8894912f398c98a8e6a910f221c44ac05b18f9224e1ff92aa910f1fd469681d11a6e133c9528d388feb1fd469c85b304aa3f1443fcef1010a01140b28367097315ec2bc84b909d91fd60e88d370b02143c5e48bc709ca1fd402d8c7d25fa3b143ca82430fe2189c2af85bb0d1a34ea3face5d19ae088c69881d11a6e160402d8c7d003e4bf4908878f1a6a203c96f93dd1a7507460e88d2d0f4634e43fa8dc318f91fd61de929483a3074457d8c7c83a3397466b82271c6e11dc3d18d390b72136c825855107e64bf432484590f1e34d478881d108951e8e2dc8b771c6d1e26714806c8c4f020c0228285263e080221ec2e70c4d0d361ad8fa882d705ac21e878906990a862f98317054117f607782fc818317f417082ae8177030405d424d849a) (ReplayFast.packedGroup 6 0x11ec6cf47899f6e1d6c3c4486d8492145c831457789c213d4824857686ab08dc2a542ab83a20bcc43583031cfa28741aa85cf10f60adc43682ab2785362ea2293809a8b14546f34b77826e025483c47dd8b2a4a2426587dc863f0edc10fc4f30825071672783b4800b0924002910481cb335c1e480e500b631f4778800f006e43fc64c81c5192e466465c8e5d1926074464782f3011a066c0148db0838b335c072805b079231f4778800f21fe32640e2831f1925071628a8653083611ec80087bf088e039e082807481cb00346a28e6b1b163bf478c814f048607148818bdf0e7a03940e88243029e0414073842503a103967f981d1028204145fe8dd3113e02348ef80e509aa1cfc7de8761078e143410f41c59b163bf40a78e6b00660714660924f026a07445bb8e991b012dde3eb8e0f0f7e2dda74ccd751b3638a601481f5227507166a28d8b007e3c6477e8e631cd600cc95d8d7101e203b411c83c7003607149328569037e017c1da9263148d362e7358d4519ae00341e48b6d1c52227c6c54e2999ae39ac0198c971c52330492781351932323c0e88515033644fc20f8037219e401a714ccd7192e35146488c931c523a6464c859d1d5314544698e9ba0021f6a74ccb6d1cd60414019800d1cff38e4218843321e60ed41f98a029c53335c6498c971a8a3244735810503a20bcc5f293490ef6326469692270a36323c64e85a91f4a287410985a303ea2842697c4cb03ea34ba6efce39085610b487991149b1f167488491a497bf440c883803f00563bf47e28e6902ca0aec0598bde9ae33bf471c80f11e5935166b88ddf1cd604140198d45197205040e88595287e4d7c6c74d459cd604147318e291b0a36046a281d1026a47fc3ea4d45a69235143ea822f099635ba714cdcb0b3a3674214c5150851377e6b88cd71922326c6e5c59d049d35c60198e6b1c5232e40a081d11ae236146e594370fa935c66ef85911ae232f473f91229ae339a46b88e7f8eb61fa49a74ddf9cd604146ef8d8f00520a7c3be91b09ceb391c1104e3f8e5a1d3c7b64e299c7e0f2473a8e7f049216447148e690b82139444093a311a939fe28b8d810b1610a2714c59113c638a46ba4e759b0a377c733c5a31ca307d41e787ad0eda4ef271fccd71922326c64c85911cd2278c6474e338e9e4da26b8d257224635c23bec2f303361e9c3d2874f0efa3eec0d6825f063538a628b85910851388e3b093da9c2b1eb48ea4e099fe60ecc1d884d514f5379e99d93808c67145c20f82f30e8218ca6efcd791cd236826e5cd831cd235ba6e4c61727a1371e87081d09b170efc96b4d6d8042446269dc42b07fa47aa69cc36f04d934de26d85509a6b4a646c04a7fa07a29fc12a8ac11c7218e474590f305960ae41628431187d34ce0968fca9a630efc4294d2f8a6606bc18b826c9a5b0f248184cd780920f2406b80cd249131f602d8151193520de12481f3106d319628b824927161e32631d29d18e50abe30482ae83c7078c7454b238b3e3c0a056c4a9118d02a659086b31645000e05680030151317e39c8d5298b708f448d41eb866608f20f3c1e703d6006a62bcfa9234e1a7a3d9c4cb0f664a22467c8cf0a022362629c025189f05ac0384c4188363fa261fc165165130e60fa8ca8924707bc49184810f4a1ea471387b107720edc01b84fb00be031420b42a1862e0a82618c3930dfd1c5e199839c8e1f007c75b89508caf0aec38b42a18be60a843878656985b04d40394c2985e63522611c33b1d31307e15e82c90739306e2728dd08b0b1614685428f86920a3a60bc6130c2a1bda60ad24f028d0dde15d82cb042d0b5e16b8349061a0dda609c3652449257e09f895e981308ac9354749a8261d220efc05b03bd0b961728dc8980f0d6ca154a63877a298a1a6c6df0699300e1f591ec97ff12047044bfb9ca238fa3afc47f0ebd2f9e01293b697cb383c9264be3804a4eba5f0c11f1ea52f760b3815097b7184c9b04bd180463cca5e6c1071e912f2e1e2931a97932fec7f24bc7864e200a157c2dd055d2f0e1978e4485ab0ae473342a185aa0a825a2c2e316892efe30482b0974b002c0d64ba183de031402f4b99833607cc80941cd881a103c52041bd837a073400d4b95a1fa10525c5ccdd022634624d7d16906120c5c4d74b83885e38e25bbc41f0226379a4f3c51b13cd2dce24290d896df16d47914b5b999a3bc46584b4f8b3e01721accb4f023a0d620f4c1e91d1615d25a9c6170c2629a2558cb5315622a7c3578a9a96ab113c22e907095631ad43638ab096a72aac55686b115312d3e6c58359025633ba545ce7f081a10445454b4987fa438c1f8435986b2046c08f8d1086b3362c675435786b20d5c0424b4586ae09d41d249fd84ea27f21bbc6c304ca0dda59cc5471f852cae22f878480ab0ba48e5805501b5070e0e1921a830b0614793427b85c609ec1ce4b29a16a021a58cc465074d2c5e248848f1b310b9e1738eee83d315d40f48578961b136c2a54b098a2a4242538c02714e12bee25d801a95e34ae492b498b8622262a531c02f0761295e5318a5695c70b2c1084abf8a362c4455ecfbd1c71221e11885508d7f08c462043e5885a18e4233418d96762cf435f8ae882d74a74087816b031a50341f2811b03a2009408288870cf62af41c7822b068e473c9d48a7f0fee)))) (q (q (ReplayFast.packedGroup 6 0x1f3c69e80311df600340728c1503ba353c6a1d2a928821e920eecbcf0062145494485950f4e07744078c810a5a3cb4260889f076934f660a80731a7a39b459180e49a7b01cc3e78283182a34f473680e50932016c8fb8c7e9a7b149c73680e516463bcc6404c15a53a1f3c14180730792305469e805b191238540a88c8a9a7b01cc14187cf182a3534640828300e61f3c5ef94511a9d30567eb813d190230d46444b238b2a07723e7d2bf0f9e0392141c7cf01ca0a0c2ce83cf186e126479942b3898244a2141c2830f9e4d7407242838f9e0394039828324b239a465e85a319ad0a0e14187cf01ca01cc2d182b31912350c0fa8f070f5a1db49028cbd13c7050479642b38f9e168c01980e504ba01cc1598c15007e3cb45ef810509122c8c69e89e31aad335e24c8cd69a833cfc9bd4c158b460f2488a8c7f190613040fa91c30ed64812591c5a3241a1eb43d7876d0e963afa141c7cf01ca12241418d5290db139443647cf9cda01ce7e5807301ca2c8c44b8d411f42375460a87ce9a832c8c0398fcb1aca388c7148c151a81388e03980e51aca4a240838b230b4612645d04d6580e62c8c60a80730b462c8c7e58fa11ca236fa6aac1dd19612c8e59180731f96355444b8d4a9aab2c8c03980e51f96225c8578cb096472c8c61bc5a317330f247dd4b2380e603947e58b991ac6321c01c90f103fe3ecc6b2871b1d6a1db43d48b231ace44cc7b88d54973301cc7e58b99249e051c61b888519952e6603980e51f962e648578ca4973301cc12e8fcb26ea168c07283c91c4600a404689e31732332c6669133199e2c8c3d3874f1ed9388e039825d1f964dd407283c91eae44526b6c24320c11c2612e8fa685074714906407380e639ac77e90e302fa0a0a039c0331f9601cc384825d243e39747118d6d1949388e7e5929d0052321c65d808d03360bcc8c68db11c4600dc5ad470980e63f2c7e98d4b0e12321a7e9c0731f9635b4658877d884a363a384d2d322fd01ce0198fcb00e6487c87f8e5d197a358c6658dbf0b2300e4010837d811a0bcc0cd87050e120f04910407380663f2c1be8d4b1ac6321c0398d550b2239a46a045918042066c2c8437d9f960df466588851ba90df60198fcb00e60df43be8fd31cd236a27e9c03300e61df47348db302220bcc8aa87150e721d6c7a89123083238e46e0477d804200e4046819b17323f4a1beccb1197604447348ca500520a7c3be8fe506fa0f3a7f2c29f05e638e48c28a1d11060ac42e985cf08693f4e38487d50ec20bcca048704982b305479644978b2a125a7e5ce6b020a0fec5014f6d86f644aa718c02902560a7c5d2829f1ed901ce09d80728b2307cc2c88e308c0f181c8ef421b833600a404682f324720a7c39f87550ec206b4130821a9f8700a48a24fbb86f644a27d3d44b203d3e860158cc11f251c16088808d03360bcc382873b1ea138ee71d859522513d563b692049c7736fc66580391eaa38ea7abc4c11eae3dc46d98cbb033600e471d8023221d3dc62d192049eaf1db43d692c09eab1c543a78ddc9ea70bcc8fd47cf8f9e36a27a4c5950b463752799cf2d020a2e82795d2e1233d3ca632981989e1b4f248cf4633823218ca0bac7af0e961eb43b692cb1f0205d25d0c7af0e961eb43b68ba09e1712649bd4f03a2de03926f1c4991bc60f32780c51b20ad3bfe92f8ef09de7016c39e4cd786da335c1ea4eef853e0db412490529dd3268c02e83710fa93b7638a872d000509ee21d827a8b0b16742c247718ee21f5276cc1050e693b1602d8f2d265e40e25d0c02b007e3c6477e8243029e09a45d0816e9d7f0db49028ba102ed1cd614f87349d6f04d4735473589260fec0658ed90e6a000a73ac2551b91394e3298f009c6718441db479982a2334228cc5190f31385611690829bc700e46f14d359cea1dea66bc7af0e964cb263ed28d117526c614f800293470db498747fb805600fc8ce8f188b2338cc38a437d999a164465842ab84464fda072c2ab00b60392142c11103a1039666b80e518d60aac142837d0ff6323a1bed03b1932165488e428599ae0aac1e48c7c84a7094c142828906fa08fa214c63908690aae4d18be919ae324421482ab001a34d43fd8d6f1fe638546c1859525121e9c4078e5316160ff479d89b11d330f1c217816a9ca73fcc5f484c109aa3ef41e3850d0a5938564d182ab085234d43fd8d6f17d2003471c904b085610bc201844d113e0744240810f137934d64d18d350555268e4d182aa88530aac66b8429007e268ca298d848853324475f8c9a8557385466b80e518d633a4155859d005e2e6c00692890f4e10a4554c80f221238847418419098219241da88931ead10a60728cef01ca33a4155859d0851125e2659128855703946788e1501ca335c63582ab09b6412c28d802f1c720f9c24b8231204a4fe42004497a09638e41f384db0a36125c2d491b520ae19a4200449799d633a45cd800d079233d41d192af06de125c30f8e9915d50aae70a80e519d2339c15581f50a36039466b8c6b0b4638e420c8aa919ea19c42d48eb6955300fc2d18aa90f5a1db47294eb7a36a07a4344848123013a6644984b098070d9c62b42ab81ca33a466b8c6b0b4638546758237079238e401f82ab10ee020421785a9180612bc8174e1581ca33cc2728ce90b464c943f88e149bcf) (ReplayFast.packedGroup 6 0x76c1bb9438835f0124696804e815f02bc072804f00e60f242f7805b007e08641f19389035e13945b885c51a5618b47f641af81ca0f2446a85c50946120446240af80e606bc02d83e3015e513c69140af80e6016c1f183c908f602bc2e2894e815f467c3d487b10f4a1e7c713841b08f6013c039805b07c61a941db84e509ce2ef4308846f06a63cac31a904b0c1e0fcc4088413015e105210cc03f271200b4918829b09d239dc10c8231237d06be039889118f1013e0278073093a06bc6368039092e33f494487a91d6a3ecc2cf41af835e01cc24e804f092e33f494487a70b2a2e7c5ce802f079a2aa467d459f81ca01cc027849d092e33f42ca878b00e61274027945119fe125c67e92890f5a1db42ca802f173e2e7402d803f13da33dc06980832766017a24bc073093a013c5cf8b9d079a33ec24b8cff0a36190c2bf859f1a02415c26b84d11579125e24b87b321e2039224bc49d00e6013c24b8c6c8f6701cc24e804f28a233fc28d83cd19f6190c2bf85a30b3e33dc6808ac11ffe078c82b4643893a01cc02786430f1741b4636464380e612740278497a8a233fc71c841900b63bf467b814f0b4618421fac3f907ea1f4a1f5c3eb08050f36027849d00e6467c3d2879f1c4e190a0d7c04f093a01cc67f84e50b1645cc8bb8c6d0f5a1fc402d932519ed013e02790c720d5013e027805b0f16013c24b848d079a1e943cf81af16fa38e23c5c04f092e12341e687a50f3e1eb43b6849d00e6106c78688951a16053c2d181f51ada09a2027c497091a0f343d28e27035e1274039804f1e1a31e48bc83b6809f01cc24e83c9077e31bc109804e8e6b27b415b885918ae0bac1718ff8892f125c1e483bf093a01cc0d78c7516c2149c00e87351c7210b4215840309022bf422690f3075d1cd624b849d0bdf01cca288c78892f06bc02d849d00e6125c2bf858b0b46167c6838d0b00ba146c7808e3903d21064344848108de1e2c1e64497893a01cc24b80e509320f543d2879f0bde146c1e387351a0e10bc9da8cd88e6b07d407285ef0a3612641ea83c708321eb43b68611029e412404245ef893a01cc72885ee892f125c28d8efd029e0f1c20c8611890222543c583d48bdf513c6854497805e127403983c90902514469187351a5617141fbc8a91fd90f8e2c585a31a1506be24e8073035e125c63b805b00e6127468491b10f4a1e7c2468efd029e4972146c05b18f106be24e8073035e125c02d8c76835f127403981af092e34220d7c49d00e606bc7338c76835f07d42d1928909961f743d987a70f5a1844271880f0e9e1db43858d2f0a5a06bc28583c10a260a342f7861f0cb20fdc04783e29733016c6544b7d8832356444a4b7189021cd2591c42f20e2116400883b4940710b41e3494f894e231a448cf0d18e91f3e02d8ca48be70c442f986588f330a7c773465f8cbe1bda39ac4a30cde22ec946840308561182388c6090801190e20d918b112a356463644938d8605da232cbb70c8638e2147c12d28050a0e1df8e0880f704dc217941708ca14fc03d907083bb07fc61c407380e643ac0ee40ada53a32ca039c2831cba0a3c05680731f960a0c434909b01ca39a46ea8f49197a04742448ba107a90a3e1418e5d015a01cc7e582830792426c9cd80e52062332c6ea8f49197a00e47d981ff1eaa1c6a056c2831cba0a3c94487a71f96149c7a480e50792124c2449109015a10647ce85c089270a3c7e585271e92039461b8d54851f4e6c0394283851e016c1478283079200cc87f837b1c750a3e0ee828309263b146b8828f0be351446eb428f9cce0a3a249c03303ba0a0c147939b01ca4dd42f887111962332c2d18029185a124c65d471183ba0a0c147939b01ca4dd483580230e2a1cb43a780c90e2230b49ae87d5053e2e9405247119e92475a2f8d2890b2a132c6aa87ad00524d0a249c29f240a04743b4874f174a38fa147c28303ba0f249cd80e5051e016c0a88ca51b8238545918dbe851f0a0c6d481dd05064e6c072935d194a3cb409a84891b663504906428383ba1f3c5b8828305ea4e6c072828f23363cb476c8cbc851f07749cd80e5227a1ea475a906b006643fc0ee939b07921e643f38e6b01e20f1c2868f2a85072dc43e7803303ba0a0c43480e5227a1e9c3d687af1e221db43a58ec5185a3cb4082828f0e6a1f52147c105007e124c07083c90b4607d475f826d04d20dd41218a030e2212a483085f1051e03bc448428396e21f3c00e803303ba0f245cc80e5227a1e9c3d687a91e221cb43a7875b0eda3ad48358d3d185a253c3ea8125053e00a45be82830012001c05583f323be13049954b7d96ea39fa4a7c033185a124c2d181f5240a047c4a79257197d253e5be8e39129e10c42198c15088534f66598029123a3db25ccd39b03b92dc63e7803303ba4e6c0728b7100b643fc8b78ca696e307743e7939b01ca44f43d38f11092600cc1e48b71173240e479681051a7a35342d1858b1b59353625488c70a860ed41f9902c9a7b0f246d585c10b4602b25ccd0391e5a35c49974b7183ba4e6c072913d0f5a1fc45b8916f193e32a42d1934e96e307749cd80e5227a1e9c788801d00662e646538b711c72047c2188433205a30568798f6a973307749cd8f028f9f149c0ee8ec50b2a2e620f3c1e709d90a0e8b88cb483bb34f472e80730506)) (q (ReplayFast.packedGroup 6 0x3bf40158f2d04ae03c40a3815d097a006c1f78096811f146c04785ab1c7209a414e8e35046e146c2d5829d0a9219c433b820d1c7209a410980991f8a189452384ed1c9e3aec9c983b4813316ac28d820d1c7209a414e85490cee19c471a83390676026c19480990aea138422280390042147471787131c4e0eea222cc75023e31aa04dc213013614744c1898709fa18944c4409b98de31b404d8c7a813319c431c851b0b5638e422292e7058a026470044458d3e058ca23801501f50a7628d85ab1622083471c81e9093213142d5851b04d2084c14e8e91028a11149ba8c7519de035c94b44c596de3ea2222c5ab0a3609a41098e91028a111428e8832888b31ac634847f21b90a7687c929d16bd09a626d904b036325342a4409b8b42269204ccebb09d9023e28d800d1a0a34641e384190b1633e40d88c7320d61c4c713871b0eda1c543a78f11007200a40fa800d175a2ea428d819b1bba3f0c0d684c5099a022c047829d0132026c8fa912f0aee09a42d482451a3e1f4c23e864b088906c62ce800d1a0a33e40fa82370a360f1c68c819b03622c2c1f38401074e19dc2fd91b51a3e187c0278d191a3e123c25888c88b3b003467c8d0503ea411c28d83c71a3200bc812819b0362235c1da41b18052146c1e38bab175e13040d8874d1c1e43e466e8d590fad162e28d83c70832003468c8d0509b6412c1f9801d0462010c095858b18e600840ff8f910e2a1c6c788876d2082146c2a491b50afe34e468f458b9a3204ac28d83c720960f9c1f984db175601cc2008ced01961244300836d236a1f043288d1e8b0b07fc0fd8da68a3b07fc4e2405780ae398c02d82550a32346c2d98fc525c9146656080bd0c2e29fa264c00d2076398c12a8d1b17722eec2d986268987393c8ef4499858a3a2c700401d803a398c68d401d806a412c28d90250039108665790391a090f8e2d58e350a3607a4973917c87c3146c1188b0c801b298488d800c879f136c14143c98532000a0c8c13f06fe0642159c64f1f310a3609181211bd1080e26d8231040646820bacaf9010501ce9d885d700e502be4e489b280e74ec471c85db009f3fac21a401d88020f9c71c400d801a02bc00e816700e60f246f1828c801b007403980af001a161478387a90f621264027803502ea0ed41f980cb082905d6159800d809e02bc00e816700e60f24006815100b640c4693400d815e01cc1f1944f02ea013c7f980af003a059c00680731782349c68584db08f61afc66b8d14850719ec44340af809e02bc1f08175003a01cc02d84c3006a059c00683c917760a0a1b9c035050502be03983e1003a02bc2618d08815f0f840398373015e0f3c3d7874b08420074261c0cb17fd10861f0801d1e1632f2057c07307c20dcc28c83cf0f4e013c01a8175003a059c00680af1b1e2aa42128b96815f01cc1f083730a320f3c3d28e271c661e9c407804f060e05d421b801d02ce00341e4851d16ba363c89480af1d06192421084c309924eec32c854f8d4a12ba28ec035155114661f08073177605d40278ff3003a059c00692bf19c211962178139078e3cec04a8b4901f90f86027903b00e600740ba83e10b4638e495f842f19b10f8600e81751c7210b4215842f257a0f82220c23127f10f861e787a90f6205d400e8167001a013c0398b972426039467280cb15450f56946904a82eb00740b380730792110424c81751a46162c0a883d51a0e1eb43f8934e82eb01cc220817525da31d20bac01d00e6110402d84651a421264683920d0f5e1d2c3d487b10f4e203c2d18bb517624dec065910923f23a0c31884c3099205d432c83e10829119628d801d02ce01cc220849900b6341c90687af0e96013c016800d26f6344426d904b078e08c4727854f07ce40942324497877e22b2146c151051911068e8801c88473b6c04243738b2a168c68441fd83fa0dcc13640af8846146200ec0af003a454489640e58b523c0200ec01d01ca0f24220804f009200d4057807325a645fc08b8ba30505120630f8b2c81cb013c03980e526422d7a072c0af003a1104072804f00e60f2424093b11fd62e8c3be8b96890300d45b08282803b013c1e4801d009240c428e401d803a110405780e5009e01cc2f7904b251a120471c844d11751106220804f079201241df907d0072125c7ea9288892f01cc4428d08888301cc05780e5009e125c220859d022e167a220c0af01ca013c039801d0882167e5d193b118dd16762ce8073009e03940578497079e1e9c2cf803f1dfa3fac7e29185271205749bb942e8b3f16741e7859f0f4d1106039804f01ca02bc00e85ef23623dbc22045ef98ee2eec9d844418792146c83e84db20960efc1f984410c9215242a785a9046217bc3288ba7276117be5e293b08883123422084191c71125e5db8bb3092d167e28a859e892f4ec463a40af815e01cc24b8d27251217bc03987a91d6a455414645ef80e6125c1e480af0b82349c94487a51c4e165402780350bde00fc491885f117e4a341f681bb161517be039918b18f1167e8d18c748a3b01cc24ed29d18ed0bee09882fb01fd125e05780e5093a0f242e0804f22e6125c016803f1b224e8c27484ef15f641842f282cb20b5127602d807322e6350c63b449780e631bc6e58c7688f70ff482543cd8022474a0d7c51d26cd02be0d780ae8433) (q (ReplayFast.packedGroup 6 0x17645858ecf1c22227c4498eb2813f078c00e8069001a00fc71c842f085a027c016932106aa09a402189db0606015c1d1904b115212bc2298455136626e44d589b70d7a3e2204fc1e3003a38e4216842f08560034201809f17ea2fc401790f3076a039444f88931b32120c0b589bc813f027c006801d1c7210bc2098e39085a10bc215800d090a437c5ec8bd521e6039424e8d60882735cc7578d3e86ab03942d484d309b22afa134ce39085a10ac28d867b0462110477b854d24261324262409f83c6003406a8c2704d235fc04f93b11b4d027e00682691afe078c00e802f06aa1c7c3da84c7085e04cc0ab908508120174454861f09062a8c209809f1381131e0138c4e86ab383c7ee8e391dfa352420c8eac84d3003400e848521be38e42178d4883c7078c0d4800d04260eec69841e3801a4a748188ca2817b032c40c407381761022027c08d019a32b47b18f4a803b0074006807303c6330c0278dcd017a1fd46db40bd844e02f480c8d92803b149c00e41e3801a01cc027805b1b99023e006906b195d01ce04785ad0a4e00740068073008604b402780d50a3638e420c806f0e4a39040b985490c9211241f983b5001e3bc20b9c5ad04aa445c28d8b111c722b040b6849903c63a2c7d482cb05723ffc61f408f809e003471c84190a4e00740398043025a3fec39187251d6a39040478caf20d6369c26d904b07e611243248651236a0172047c04f1c721064293801d00d2146c8d7847d00ba16a40b9826906a901ce02780d500e608ac28c4073809e0034293801d1ff61c8c75a807322aa32ba039c04f1c721064293801d0a3646bc23e805d0b5219c40b98548809f01cc293801d001a09a4266800d0a4e007403982691c721064034825d0a3605cc585854b0a920f9c11b86710c72013c0478df11b2636dc24ec5a109c105ce8b6803f005e38e4268817317f61272047c4b10bee023c6cc85a1091e516a047c03f0246496c3938755011e009c0fa912b0982131c585408f9b7a12442d0808e84d3146c1348e38899b13347d18cc2899b38e420c851b001a09747d18ca322f61c9c3aa8ca3004e0eec1098069225613042a58549046e192419d83330ce204a490b898712fe1b3466441738a3638e48b68b1103d2190487c8434811f048c92d87270e4a1db478b837504d643040b9407380e616a4084857f0a4e007400684cd0a3a36dc6228df103ea13846c98ed7011d14762d4857f0a3a00fc6de90cf1c9515de0918f768a3b146c1e38419091e46ba270c02706ea07d452f40738a4e00742d4810904ba146c006907d078e412c1df92af083201cc25884e11b2637c41ba849b0c3e2a6c57582310745138658b928f209513360068e39083209741dd85a90afe13842a184cd001a3e8c6648ca3004e45ec725812914be1c941218e410a3a0fcc8d486c50891147695383b489c3097400683bb208d13366db8cc3004e41ac0cd80390e2a1c0c7db874f202e2542264c56f010502b60568726898b0af43098c5123764d6c52b449d87de006a1f1c51d03ea31b2194c72d0e9e38c212bc43102da477c0d8d1e90a9105b687c83c6815b1db4985401d803a02b402d825502da16cc0418085001e00dc0a781b100ea0f7c0be929d19960c4c64c41b180b612720b6c05b001a346c66280211cc639741148db9197a0a7c0fd906b03364a42056c01d0362095c1948e6b1cc60414056944b249e04d4198821302da3b0423b83e319324374644416d842605b41f1c3e3123a12f60fd8daa87c7035c133c0cd103105b66598c9919a6329c0fa837510a102b67318e6b197a05b49cd8f25230a1a0c50e80ad253a332a056c0ad04ce00840ff8f910e361c4c3b683e317ca35aa1f1c5a11a71099e6699397191105b665e810507c6332c6ea8d9b007203247d981ff06da1c6c38c876d1e2e099c7c0816c87c70f8c7608477097a4a7464c44bd997a02b49bd80cb24761ec43a343e3a4c21a0c25e83e31b4512f665e893b1f1d0f8e65e8ee9114a194406b8f8519a50ca681c83bd1ebe36343fd4257836234241068c77007208d6010900d1f2106c60068d1b1bda373c0d88cc500423e4438987191e2e08d465e8fc71b2a4e6c5f28d5c846b00346628dcf00423e4438a872d046a36e43a78cc506f6377211ad09b050235720d8c00d1bda311c62490391dfa3cb40a78105036208e49d88d9501961d7a0d8c3fb045e512c09a8db91b2a357401480cb214a204c3eb409b9c26140c7014099a8461f5202bc0570085023e253873480af3ba497d8d7e803b00740478e150f46016c0068c73004233e483581fb03361c543a781ad053e015c1158042811f089c264401d8a36023c71c801d0b5639a404d8099042606c471c8e6901360264735851b0b562c440f48499098a200c0a390f90ee60354a138856813716ac28d82351c6a12641f1401d801a026c00e83291c720264109800d0a360eec12b81b18362477a222c987130613f44c4442190be216c27e886084af398c28d800d0086135c2a381e90562200c12b88628777161465781f519450ca671c80991cc60a762a1911484af2134188884e803b08cc00e409b8a3608d4899809b0a9645f40f484990c6d026e2bf8235207240c4109944b2266003404d8585077e27a204dc00d0842328c6648c9503ea00a41ba826d0ed63db204cc03f1e32) (ReplayFast.packedGroup 6 0x1e148ef42e784ba03541138ff30d8d0936352801d087a162c12682d58d1a2192126c24d087a0034241801d1ba21a942c582e70cf6010c1b78ae90dca516a126c01d0d4a10f42c5800d0b521a3443e847d0d4a1df400e858b05aa093455642d58d4a007416a8231102516a600e86a5087a162c006880b0d5e007440586a5153214fc2d446af803a1a942c58884887b0074352843d1d3e120c35746c789b611ec85046af8d5e1b1a21ed04d003a10f434686cb10cb120c43e46cb8b1210f621e8483118d10f600e800d189a097406a86a5087a1b0c9578483031a4de443246c3a3e24c0a21ec00d003a34746f7880b083610f41158227008636ec01386ca887b1a9400e824d0aa21b0c26b843d15611d7e6bc8dc1024633fa173c6a5167a21f43af86a705ce2cea442c6a5167a21f43af86a71cca2cea173c2e7087a135c981488389ae152243ec6a5167e4de474f887c8ebf1a943af887da3120632432c8cd0d52232a361c6c3286a2bb2431c3750f1309243c48f1490b704dc03c4851a6da3a34751484f895e505a419c11500e21c9c3b091228f5f045417993bf00e2090c393871f20c21d84707814f28150b56021836f04ba09243d7927f05a9204e6db85638492158a16acaf705aa0974124938515711fce2c78c648fbb106c2128d5a8f5f2ae49bc8ab68ac7145c2b19256835739345698a5903562d322b1c7f30ac51b2e32887ae8d7329c4721828e8d63145c5f3458b8b161f72244ca8b091118c622c904a861f2654533830f14dd02d605a86310d621b2c35c8b588d6318c405a8af70d622bca357c6e50d5d202e23e8dee90070f14216842b242615223fdc4610312119a3fac2271a6d1f762c485a11ba11f5e1f9904a8fa7183c1e346b5a55e412a357c6af0d6a236435888dc8d5f233446486af118d1aee9b786ba83cf00bc0f347c18b1a4d3a262c4c51de51cd62158b76851b0a3498646c38d861cd2262d19b09891ed616087b489a74c849d841af89a606ba2b7c5af0ade300c042434f858e0d3a127c587049d1ed616589ce8f67186c4ec47af825a40aa3d6c2bd059a085a388c7110799182e1e6860b0f534e9c86a41b7807e0204789802d05760b3c059901b036e402a3d3ca9f14e61ab454e46c990f221ec353887c8913477448d44878912121c3d345f596761b2459e4489891217d46cc47a7891611f46c9478b93761e2a3d2c15901f91e2e0b58ce48efb11f42438dcc8ed7236446e86a711b51d7e59f8b3d0d5a2ba2363c89d118e1adc46646b58d8e1ad4470474f805a0e7479392f08e9b0c2c021474b92f22654132898e8d931a9c59f46b3805a082c16f805e8c97192c35986c90d6e23823a3cf9700851ace46c86b311b9108637184208e87146c405426194da29941848a7284bf09844da898704be266a130c74304c609844bf474392f609944cc46bb900649ec50e418d831a1aec5a086c915d91aee36186c10d762baa39ac6a90d822bba389c9af133a26a4186899e8e1b218c43288608e0b296c5a58a408cef190c33b4703916222bc35388b28d9b058ca2346bd95064b0c5a086ad15d519de0cc865f9f3e238a32cc65f20b21bda18bc3171e862b7218bc659062e0c4456a465995760c34561464b9142228c35788a688431084467850309fe2342321c88f111a0c3418b88828c6f0d9c1b185788c6b265c4c5898c8c6302d47388b3b0d662ba2222c4450c62140c9d2463193aa13fc4e644898912379a308c1111a91183e32382fe8b97172c50b45ef8d4a129a2e5ca430d5a29122d6c7251e2e38722d4c61f0bee129c59d4519807e016c7e285190ac1168e0a787828ac31584040459d823a491a2c5c5a3169d161611b855082e70a7c09381728a3b187c56c4519807e3c4c15d80b30422402a270d1c11a910f2e20d812b0795136681383b8899b11f490b41b183620ed21fcc19b053e00a46c5437d87f2172a1aac2b10c12135c585431980520a7c8e19429015509a694684030856119a0e5c2f328120c620b9cba50155027e014837c811f0dc45e6401d811e3854047903b011e146c2d6809f260e007204fc01d17060074006804302e6337469f8027011e027c7c180710e463ad402d906b190905ce0b9876f0296023c2d68255222e072c0069391008505ce047825d01aa16b412a91171c72146c0b980e50a92315c2298367076a003c043409f811e16b412a8ac11f8a461488b8e8b01ca482a047c08f1cd2027c006801d04d22e0c66e4269801a027c00e84cd19da2eac682808f02aa354c0838e0f0e860d5413444cd813e0034631809f001a2eac5d793b1011f00745c1808e899310244d0449d8562182433a8466811f027c006849d1a0a369c6a484c51cda023c26c8d7e893b027c006849d099213346068c111bbd136662f8714899b127404f84c90e1a003424e809f099213345ec8bd51bbd1336006849d013e132402184cd0072008c71c84190e0913365c08b7f1bbd13260068cf918e6337401c80231f22279438a449d813e131424e44c7890a3ce2262cfd717bd12760068baf175638e4215842d21e6100c58580e511264abc84a8d1e84d34cd468f41e38e3e314a04fc09f03c600740068e391dfa10ac0ae840704d24c841aa93b118a2184c209c61f118109a60f1801d013e38e477e815d1f8a461401f802f22da2cdc00d81a71f72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34021886d1abe205c6dd46c7801a1b1a05bc02f016d1b1e21e81c50afe1b0c436877c8d8721b468e443d803a0714246843d047a3fac3b7814b106910f677e803f010639ac21e901f02f605f426986131db51abe7a0801a8b8f07d445645c5803617940d345a58ca61c847244595870e1be22b1cec911a513863468562891b171c00e85c487ef07d489c41c587ee00bc0e286a5115200742c58fec88cb3dd467c43f7891a00f401781c50d4a11942d283f688cb07142d0802f038a1a94270861f08ca2362270c48d1b72071435281f50c3e4d4a246c02f038a1a9445485931fd9119672c87f71cc239348de43d5825219347fd8be30e4a0f049eb437f87160dfc16843cb811a490c224436b8262064a1adc2f30f35071600681c4843712341e541c580760714796813b020a3f5c7348869003a010c10d8dd11b4e352461487dd2445086e01d801d038a3cb409d80431fae39a4434835520ce37bc6af8dbb0436222218cc08d2439071600681c50076007468e90671a090716006803b038a0c6402e8117184e0094251866f0bc21b0c966804307e6452c6a4816b20ae023426d8da7053e4bca18cc03b038a419c00e8df7189a312c251866f0bc21b0c966804307e6452c0b58d5f20ae023426084db063236ea0e2c03b003a07146e88dcd069704a4134c3fb1f59071601d801d005e02ec3be803f0b1a139459280b7816e10241ea805f05762b8a05dd231038a13a202cc4e5164901061ad8058807700ec020803d801a373a01dc041007600f405d800d04d24a7465742699afe3cb4881810509c102ee006803b007a01046bf8dcd08fe12a405d8d7f110a32ba05dc033207222ec05d88a4807b010401d800d007a32bc7368e6b1b9a041409791911a920a5c3e141cb98523d4201ecfd71b9a512c43487d52692352201dc00d007a010402e803b1afe34140e58673090a046c3ff8d49027209a441e41cb9a0a50c46e6403d808200ec02e803d0bc2373201ec41b1a0a11e48d7403b8082017401d85951e3d00ee23281cb1afe1f54682812100de1c7c3928f171c4e1c9c3b08485184230943ea90a70772002401e803b220a4cb41b5834a831f128c0998159031e464a0e5cd050d5e128c3ea8caf1df21c8c3978eb50e4e1d8409380cd1fb2362400483f322c2072c6a4418f831e064c1cc8e808d5f34143ea8feb27be3522232c00d08c90f2e1fd83ca88cb34143ea8dcd083611e445143bf80de1c9478b848526f50ede06588ee86b71bfc1ad86f4866b03340658c9886530cd407d421f8b9a46ca020c00d0081070e87181b4808301040e1821f06520efc1db88a5098a22fc2c68df2876f12a46ca84850066311c62488a5163e16346f98f2d20724cbc28c43299b2a0ca41db925900862dcc8818d5c876f36542428033095200fc81c924f0176010c1b686c715c10ca66ca8cc503fe12140678f4b0e2a1c643968f1706524df46f64329819e00841fd90a526f6357484d8cbc843f070c02083bf1cd621a47eb8105027635746f68043011a11946dc803303ea0ca43c787b708f20fec1db821f063111964348d5d011a39ac09d80431fae37b437290e924710efe020929d1989070e02083bf08ca33140e1843a8bc3128c09f839311922acc8e4446580820efc68d8db903e6410a21dc23b10e10efe0208d1b188e312421d8d95077e3fcc24290df1aba17842c68df308ca010c9e9806ba6f6009403545e19b2a046c06588bf016e100c204877311f21784163813905fd0efe02083bf1bd910ee0208d1b1bea10ec6f680250d5e010c0938f95198a3f44372cc49214e134c6f9443b80820efea188d1a8083165c21d88b91cda10ec45c885f273a01041df8cc30dfa145474d43bf917201040ff83bf0dc91bf602188d319851abe8e3839309461bf435748b98876010442f88b91e3e233c7d18cc917022dfc35748cf9756347c5d786ae917301041df88b903fe28a41bb8409160122e66398cc3200a3fea42fc5970082084c1dd885e914f0a7c6db40418b2e0102451c12d1145070e946840311622c2a020c02f087601047358fd70276398c0e188bf01774a3420491df037e02ea0e1c8a5114e477c1d387850385229e73c81c380862cbc3298db703ea0a7c51d81c31591229694684030e9f22c48ef40418e9e010445f48a3a42a34ca020c02f251a102402083b5251a229c452474f914622e43a748c9894619cc61848b9805e100c20483ed0ba60aec165804115f618ac1088a469147228c458c5d326a9228e201874e892f1394527443b8b2e125a0c2c43b0309125e24b88b10066477c45c88a7117d125e2cb8497114623162cb88b1a51a22fa453c8a70805228e4518ced005e0ed42cb80cb117e02dc2018955114f174c2f288a709bd22b68ba90a69147165c01783b50982228a453c0b708120aec05d862b037e2aac207891e914b2a2458a81bf2681228e01288959d2601b2448d37f111f1e3c853474d867a1d32446c45b1cd5221e8c5851505e610943a08796910b033c06b882690fb4644432d0030f7d204e08e88ea9017106c2bb4061807e01823bed4311bdd1d3e11d8a908dcb27c43b246cb819220aa055c0ab21a61122363c43b0e9d1abe3398ff3006a0e4c4af91c9094610b42158fbd0dfe3ff40d19271142a0762342c0350c7216a634287851fe110f681c86391672) (ReplayFast.packedGroup 6 0x148453d87351e752d2653388e300864a144c14b4389963772285c5930a152d0628a93329047035c4114b3f9dc24cda59dd46523bd2ce62d784aa8f7b393c87b4427884e040a20bc3b90f261ee420b416f9392046c01280cb09223fec8d787270e461c941e084190ec21cbc78b819b17c205bc82e82208f33032c3cc47638ec61ef258fc58d163d2cde7db8ed291ab160446a4b2f819623da544ca8900e12cae72692af075d2c8e84e82b10c12477a58fc82b104320841eb88268ac7158c4084b178276465a16ac55305a92c061fd8b00962b04ac57c4b01a2ae194c6ec41f183e2000a57ec4cb004607ec99e460ba6b2182a02fc33100bd16a601a85a895f300848a14af7878a4c8a4abc95700390f862d583e08f6b0ae43da4aed886247aa4f3c9e700391e8e3d1801c95d738d400e4ae3a1ce007256cce17003916ae2d5801c8f533b7c3d446778df219da0b9c02502e52b5622e8b2294f70ffc53d4ac9806a3822388c3e90e2106de16181b6958718e433e4ac1a55e39347ad41db83ae41440ed42fb88660bea55fc653025643bc2244abda3160fec066847917292aee76e80509573501c4aa49b18e8e26c402148139b8635ba264c133085e055c093829f0991180e09b804310260ac43018609266102f606b80bc956f16d47e64ab3919e31ea558d1cb01b917fe2ff8aab95ea47340cc4679893e19e24bad00912e9142e011850a9553160463b4a9f890a22ea446c88d25ad1d3694e8c6e801b00343a648a7801a229a3a3c00d0e8d0eee00683ba80af003402b4a9d801a3e3254cc00d17152a2e0069068951300349e94a83801a4c0253fc00d17ad29c60068bd294db00345bf4a67801a37ca530c00d1701297e0068bd894b700346244a57801a3112021c00d008529160068baa9487003468e4a41801a346a514c00d1b2d28760068c4a942f003460549f1801a303a4f6c00d18e527a60068cec93cb003466e49dd801a347a4edc00d18a127660068c4c939f00345fa49cd801a33124e4c00d1b7127060068df4937700346ca49b9801a37424dbc00d1b9926d60068c249367003461049af801a309a4d5c00d1a3126a60068dec934b003462149a1801a37c24cfc00d198d26760068dee933700346fb4999801a35fa4cac00d1b31262e0068d92931300346ae4983801a357a4bfc00d1a7d25ee0068d5a92f300346b04955801a32124a7c00d1a9125360068cc2927f0034664493b801a325249bc00d195d24c60068da6925f00346de4923801a328a48fc00d1ae524760068db691d7003467c48e3801a36ea470c00d1819235e0068d0491a300345d748cf8b12427a45cd009168522b62dd8f228a17187c28540319fae3bec0188ca68a1707ec26580511a26142a37ac0cd0de922ae00680b71afd229630f868d13b9228e251819290230fec63046c78d8e051a1bec37d102122260058be0910b427415883ff161502ae14f841f005202341fd80aa90db170401d486b874e22ac2004869a09e42aa423c25d194a4dd40cd884690bf49c4349484d84ba08ec0ff821313e9205e12e823b03fe411a3eec81910aa028442647d383c22ca23dbd40d022231a23d7c515221a3b423cdd0c50ac11df612891828ee7145c81a41c58a2a07123a7c42524a11ce6497893f061224da303c2b107fe181a399c22d10d51c865e887330ec23a8a38cc1fb0de91bf64988927061a249237ac08d02220a7c91746e586ba11c20e2c10d083e0712363c03300ea3f1492786c70036025c7a0874e854f3ff415346c7834e3ee426146c3947a3d3a358caf500b903f61f68407086203f2322cc7118d24d2463b45638ac61f1a308c4cb1a8917c68258ca88b3f032c40a41858c8a0612269cebb078d0d6e26b835a88e30bfc32287d288cb1934794443d8a2e3c147bc435ba14605b213dc639165639e48ef41c5838a394a101d33721a642920e2c2f31a19061632383c680bf00fc13d818500bd02de00680b728960714682835b1a3a080c232435b816e512c0e28baf1a0a007468d803f09a6020c67c851504860c0e0fa84cb00524ae47bc41c5838a3fac77e87f91a91071605b81c5091a0e4c18185c10ce20d6c09f91c912be128c77e83ff085a065c8b5914686b70c0c1ad8203838a170410180b686b70c0c1ad8db71eea37ba1adc30306b610f4358877c887b357c7ba8d3e86b70c0c0ac877d20c2090ca2e4303807e02dc0e2848d07260c0c09f86732392128c041819724c63b6a1aad10d1fb50c0e7f58efd029e50c49d6421ba46213bc57d83b5059640820e5c111060502de00680b7038a1234251821b0b8219bc966804306aa37443088d49214e10943c7873903950d5602180b7038a1234251821b0b8219bc9668fd70afe1b0c0b5802527da00943d78d5e8607448c212835a8437071405b848d1fae00fc017810900923fac0418efd0ad2053c0ae83c708322cdc00d821b09a60c0c3ea859f1dda2f3a181c0b71fae00747f58efd029e071401f80830ad20f1c20c84d3060615fc88e84d31b1e2eea181cbaf0f062f6210dcefd02ba3f148c284a3034e3ee42ec8b0b1c220e1c44f8196816f07142bf843d060602dc2f8821b0fa902de01f81c50b8202dc6e68c1b1ba2106c23c90a70f261f44238814f20c23a1c45e4303838a10f42e0857f0d8e21a4734903906aa150c8ef83a70606)) (q (ReplayFast.packedGroup 6 0x45b402d843f08c61984335866f020a03b401d84b70afe17ac52d8fdf11a1171e2c685c695173bf402d805d091a02dc46c805707462a2c4e0859721c62b92545c01d2096266c7ba892e91b3016c05b8efd11b22a2c2468ab9259200ea55cc05b016e059477e4a8b8ce60be40b248d980b61a942c5861f11b1162e2c5801d14fd236601786a51152016c352848d11b129fe2d085930079272e4e5816b13d1272e083816b13c926c645a88c1081e20924d0c91f1eea28a24a6c02907ef165c1fb42038922032c01483fb0405249e090924090cb0c3418889268d83272c7b3444782a2260a09dc13b12e627321bec923077644e209dc94d027650c44f6413b883639ac1be8043027604d449d901d15050df673581050836194c4329201089224ec1f9939b23be1304360437980e20d4e23c841b0e3e1c943cf90011c82497423785110a2640546f0844706a60df41bc4973803a008a433c11f020e25ea353c9730d4e25c2361c6c30ffa219c10689b690cf016c3fe48478906333a3fec1c30d8632c43da85530fd313bc4be47c19cc23994144419f8f6a463c7df81610956081c0cf47a19fce0ee23b3c48521c62c741eb8b248d871b0c2a9820d00451b0e2c686c3049e332a361c6c3049209ac3b387a10f811b0e4a689a11976211c11889b1192e2dbc667825d0aa6092443386c314e21fa43ad87fc94e3092428b878c936325344d08cbb04620dd466785b50ce234da4d0c94d06de0db46678b6f192d01ee03d9096929319bc1d141af853606ba45bc50f0b02067216dd21b05520b6c14546ff8c92194c37f839118e122262c79326902318e4a0841b38a1e16040d946f5a2964c1a153c0b7133d07c642582890fa9008e011825d00b607c44ce894d054e054401c939b134225ec48e809f087b512c02142a780b6253452b899d04ba03544d5801f02a21bd40ac88111352143c8c587810f1e1e5c20c8fb70eb61c747b38071087a3d340218105123a07bc17d87a5044600d404a82a6902305440ac805b129a462c3c7875b20f610f448e46f580b625344bd86f51352143c1e546f580b62534066907b049624721e5c4250f0107c601186f5209a07c49cd877705ea010c5a0815114cd07c601186f51022008c37a904d00b61ddca258e5d00862a2c4448653079625544c18a7114fe25fc06683fb00720a7c0f843cb883e0fec1e54889939a26244e48039173d20460b388968deb1bd401147e180b62f744cf47df82a2290a3bbc15114511d6606789488deb016ca188abd13d9008e01189b720ce2672096c8371239008e011812c8b6f009440387270e461d8439788891c590d2e24889890b6e29020b7c16f148105ce24886530a1e20443e38ec90b0214ba096c3fb095211e463e88b68047008c05b81728047008c0969431052e0d2c05b944b13d90d2ea25869d14850a5ea258a40825b008c0968297016e40c214bcc3d11ae02dc4f68a4311d607cc0668d0f24ad04b605b834b1f9e267a011c0b7004604b40b9c99d136e41dc4a6412d808650c40968a4314ce4e6c9a48982825b010ca1880b7025a235c01e939b07f6143c4a7841f157d04b602181730ca6455c3f08e41025a27b49cd83fb02562ae2096c04322ae1f7c39787db1c8e04b20b9ca4127360c644c44023804605cc14b45598e5a1d6c88080a6852f39a446b80b713da41dc52141739cd202dca18894d0e8e3be43918eb50e5e412c1f9929a825b0fec716800b1629008e02180b70046267c4dc899d11c604b4521939b130602343bb8280825b07cc97c87270e461d5439783fb02e5008e021812d0ab2010c05b8023135626dc4a6939b03e600e437a897a8047010c05b802313da24dc9cd831912a9008e02180230eb24e6c14b894f007203340f98ebd24ad1d6646b81f3019a0fec7a68f6313610a5e75182970eb9156648e88eb12624e6c18c897e825b010c05b812d0ab226dc4a681f324ae1d647e44559a5f21c9c3b092571f9e2e5a096c0b7123a24c4491812d003e01bc39387230ec21cbc71680cd0ab11ff686887fc91b7210419d88da90b321644aa4bb38a2a45925d8c51b162205b25d7cb6d16d6146c0b649c581e6190a1f1c3e313891b064aa8a9d0a2a1d043f285308927046c28a8fdf0a621b04249413d827a340a142c11d05092eb687e81f897570fcc0fc4ba98cf6114c8258236974f16ac28d8ba583d2126462b49e79d1249f44f34ba3853e2b2a5d0d2af1c9a477a5cfd44b1dc6010a57ec64d0b362e2a42cc85912fd268672e89b690c315fc2cd803a90b325ec3298afc90ab193c32989a088232164430840b0822215442b92d510310f561fd83d4973b3fcc69d85ea972f02dc49b4b8ba7961f1a502c59314092e0626581fb1c492dfe066841696fb3d7484b4b778a2a31025b8cfa31b012d762d78cf496b3033464e4b4f8c9a33d21eac59307a92d362c987e2969716ac28d8aeb06761522441c5b926110f661f3888281cb0074072866f093e0f641d4846891cb032c472442988520f1a441d1e91106100259cce4f10d52c6e2cb8f7c932f049424880cb07f62d2a4c0c5970b42334a24ac25d1e6d112e12e836d0ca604944c789971636264a20ec3db16720f72150c597138105be1fd811f0922032c8d789811ff605bc20e872503523c5c720849502ee0a842254b4b86da3d1a39ac42f078e) (ReplayFast.packedGroup 6 0x203c299864f10d901ae49b8f35133d001602f8937133e27341b683f30196047400287691e690016124850f0eb600142ac405f814a0c1c006805b00be042c99080b9024a0db40d68ff303ce04840d1806b093621b20d1c00d02ce016c0d182cf057a307c06c823d019624520d1c02d2642016c5648a7b0752068c11e81da83cf0ff40b388d1023a070479d9097096d070652081b7849e290a0d6c10b024a02e407f801d20ce290a092c12500b600744dc800d07e6032c2428b95214d049605c805b11ae048400683f3007a00940658f670e4e1c8c39287610e5e3c5c05390a500060224005894f085e06b48c640b982ce02e2085c03f00b60c1c498810b220625fc08e903905e6023411c801d11c6092428b90811ef5042e02d893111d603fe09083be80bf029407f830702ce017c092814d00b60c1c4b9880080bf00b4990803f00b6003418381671e5a39a40a38e6300be008c1d3821f09523c64366878505fe06dc86686b3090a0c5a07fc91d00b624c4011801d132e2722052c30702ce06a4052813b0046003402d803f003a0e9c5df878504723c4c73182ff024a053431a40a582ce0294006805b01fe440c796802b08be01dc02f8307035200345df864305fa49a483040ff80b60c1c0d48237060e06a43cc40a5814a27340cd851501fe255454e82210eba1cbc065946081ff10bc05289cd03520c1c0b380cb01ae180c08e829f005227b411f807112261c9c93782b1177e1d8412085d323da3e2a052c10b085e070484b80cb249627b4286819b00520c1c0b38a890e4e1c8c39287610e5e3c5c11080a50b3a0bc4044814f1b5e03fa0e0c10b03520c1c0b380cb01ae180c14f82371dcd042e00e899f12aa042c0e08eef126d07064aa8307153a42c40e0873313d9070600e899f1d461d84393810b248104960908125135505c66a98155091605c20d6c2f1084d012ea029158801316c412a8ef1010a457c02281631401001e14f811d005207cc0648007000606b439880092545001e06487530eaa1cc438d80a5000e012a0d3c51511a6107c6a8418d9d8e20520b7c52710c102fe3928f1709364cb2058c58f09c1003602d80b7007e00bc00680bf01623cb48ef8e631dfa493c0df801b01da051a058c02f1e1e02fc825800d00b602dc058898b135626dc4d485971c421f9478d8ed4816306342bf80bf2096003402d80b702de02c47488fdf13d227942488e2107f62cfa058c0bf2096069c0c6857f0382016c24680b1001a45b401780b7007e1b3485982470952102457682a503ce1b642b586d50d2a2a8421c92750c15079e8598aed054a091c82581e7079a41fc938823d06720cb437c42a589ba3cf20f3caed048e42cc017801b274e079c0d082d1054a188c79e42a5a3b64e9c8258ffd0f522a84152823d1dd6182a0c6c18d017e412c02d834482df016c05b816f007906360d380bf2096003402d80b7096200ec2438a7f166a13747268ac3174a06342fa852326210d16352803a8383016c05b8a5b139e23447108e0d24b505be4dd816f0695069e006802281df00fc02d83631e9e018a05fc00d00463bf4058803f017e1b3407740bf80b6003405b80b11dfa008c00e81a7047600bc01f8fc5017e0702120c9191526103c54241c1939605144c841a7807e3cb476286c681df008c00e855300b602dc254840902ca3b1411d80ef00b602dc0d38a17123e27c448e88eb02460d4c92d41a78a2a016c0d383f7136e26cc45589b511ae048c1bc41a78002009c62089aa81df26ec2428a8c817f0fb42e28406816302c416582bb00b6084401780b316f502c6006802320960b3c16582bb001a45b4017805b016e0ed474584dd095218ac05f83c521660fac07786a50076069c37486dd0afa090405881bf23961a4a058c05b016e195c15d802f076a1374315800d095240e40a2803f068a070405886928483191c93e41a7805e0ed48b6904b09ba003402d80b709520aec31580bf078a03bc0d38edb1e31069e8b682cf21660f1401783b520960b1c01f86390d0a10a418283ef003607040df833d20720512077c05b091a2e9205fc2cf058e0aec02d80b7007e0f1c79d809307e202fc04385690ae600ec35283a501690036017805b016e2c2c07782bb058e003424688a9074a090482581a684830aec02d80b7058e0e9401788a9091a1304120805b091a02dc35084af016a017449785c71335090615d805b016e0b1c1d2801d034f00ec2578c57016900360d3801d0d4a03bc167802f161645b402d80b7007e003433982f90076146416782cb058e0aec7f984d51f7a0f1c2b485231e76021c04992eb0f51003607782c7034e11c400e86a500b63c6400685690075003602d80ef057602dc163839d003a0b3c8b683c7212e10b42158315098a090444281430019069e35280ef059600bc585805b10da412c2688661034e406c830466180b643122a7c66f23e103be88380ee896f27a48e089e481df00bc02d88d901de1a9424688a90b16016c05b86a50746015c5798adf096e102c57444b780b602dc2a740ef91b2010c0178b0b22da016c05b8a8b1dfa10240b2842f15da12dc330904b0cde134426b888508ce03bc379805f0c851bce8e68c1f211d198601f842f2206016c0218b0b00761bcc3738471047a119c8e680ed0382221225bc03f085e440c0178b0b0982))) (q (q (ReplayFast.packedGroup 6 0x18e482b8fc10a961e8c0348f5b046d038e64787a3192216ac10981f50b42278450882f301c6324c5a5898686ab233445983d711b90d4e272855e869f422c23740b780b602da1a6c5b305110bc60ff805c85d30bcc0d342578042033455d42358752011400b8035009208d490780db05d2076211ac3a9006a3c948c28fc5009208d41eb85b304ae0f9c14e8197032a115407883a708690a7600b8a51073e085c7c3832d215508d61d480171e4a2b0401a918518ae3f1402483df160a393c1d3821f09da2fcc2bd851b04aa183411a8af514a24e34a0e42359e4a08d402e425787520fcc00b80351e4a0f7c08485b31e5e053c0ac8257053a04140cb8a5127ce2f1424191e2853b023457c872b1c1e42e212bccd9046b00dc11a4233827e12842df8a9712be0e4c2168aaf03e304fc37781971cb2498c8e441c1990205b6212802502d60d52077cce118ee34a4a0f8d26817700845c040b9978a06cc5b040898fca3c6c6294005800a24ea02fc04901ad001e05c801d0046017c0039103053a216a003c0b9003a008c736904d0132001c3a48a5f135e131c4e7400781320c1c05c801d0046181c07783f31cda0224002804901ae001a044c0b9003a008c73680991452247ca1b81d080bf02e400e80231cda413404c816d046602ec024805f011102ee04c83070172007401180bb02da08cc30380ef07e639b482680d7000e022600e89a11331001e044800682db02e400e8023017603bc1ff83fd1cd6117c736904d01320c1c2a8854d09a2136c84e936f03e21bca077c0b90066003487640bb817200748758022817300cc8268099060e39a403a80ef1cc6084c0b691df03824e6c85d8b2301720bc41ef85490956146c12b80bb010a17f43218a4b148d0d2e065829f0e7224ac278892c868b36144098c9085e30c1c29c85b5078e0e8c4e241c182da477c731803300ea026418382f10a720f1c22a83e7074e07040a342f1806601d4731816d23be02e47348099060e2c8c85883df08b60d1205cc53f0a8a117c05c41a5802e06940ba416d9cc614f41e3803300ea150c1ef84510a8e41340778e690426026418382f1162207a424c834d1f523c8c0a3816d01aa509c439884885e339a404c83071646398c29e83c70a860f7c019807508a2151c17890b1068b051c0c4864285e3398c29e83c7006601d42a183df08a20264183939b01e212ac12b8084813300cc660809883e3035450e8f7511c10266019804300ea03bc0f881990b6a3c8c55b814705e238e402180ef03e206642da83df209a2adc28d83450dae46d45888f231cd20264109816d01ae2de444d8bea868b2fcc0f484c285e3010c07781f1033216d41ef8ab71e4639a4019904d0132084c73180750faa095c041834f010a212c0238a4b19b613bc07883c70a7a291a12bc5b5156e3c8c0198075209a0bc46a38081268e096c00a82c9057e051c08183c504ad0bc6862807d0ac205d407681e5003503be0198efd1e32255c1de80ee83e31a940218e63006601d4734904d0426026417881f10b5614e42a2854320120f1c8ef876508aa4abc1eb8de908f21c120f8c0431cd200cc826809904261a9403a83df1d6207c45d0864b05fb0d9462b42f1a09a1f542c785531cd2026410986a51cc61a348048a590a8605fc8ef8a4d14aa4abc2798a5c854b26648648936810f49f4182835f010d091e3cd808284433ba445041f3a2d61a8c1b2808483cf4eac4cc41db82ea01140b2854083834e6c21a41b78d8633320d6c4ed15ed068e0ff89ee824b0bd444b410b8836224205cc3d9078d001e025897f01920a7c0038913045a253a044c737009702e400680050086059c085804b22da0224092813916fa186416782bd01b2032c08d88f0824b046c00683f3004a01bc39387230e4a1d843978f17024a032c053800b219600744d493730109049608d806f0e4a390400683f3260902260b38069139600341f9806f0e3e1c8c713872f0196009486b80a68097042c08d80890216012c05c806f0196016c3928f1723e621b2044c10b0236049401180050086505c23b80b9021600341f980cb004a01c439187b10829012e05c80230346049402d810b1372032c08d8025001a0fcc03887270e461d8439780a70112002c02541258172016c0858069001a0fcc0b389cb024a02e4085816700d2272c0d641a3821602e408280050086008c09c81a3035b032c012800d07e601c439387230ec21cbc85280a71e3a260a0d1c05b001a0fcc092c94f0196009451b90a4821702e400280430216008c4f18a450216290c05c805b11ae2344011800d000a010c1fe83ff024a0ea40e086bf1eea23aa092c0b90216290c02d88d71d9a13040928a4120fa171c47541258172016c46b81b7021702e4002804302ce042c09288eb003a290402d894d11ad0496017916d001a3cb42628135043e1462085c0050086493c05c801d22da00344688a41090a042c1fe83ff1e76425c3ff89e4821714544d5811f01ff45348c840b982ce03fc06b80cb000a010c09d80b913da205403781390e3e383c54140ff8172046c4f640b9800a010c50c813a814b18144f9406b8aa2252453a400580be2984536813b014a248c1b987e100be04ec052892314c224dc002874901fe27b2002c05f126e0db44cf80a5124600d44e68587000a0ed4260806b0ed2) (ReplayFast.packedGroup 6 0x101c06b8143082a0e7c32b8cdb076e107c1df8c68883f05544724415876e0db4203d1c119050ede6408b730fa90e7e06b83b701c506c63db940d18e103960d885ab0a362c4471c801301c60e7c216842b07de415c07290f3020a47045b243ef9c72146c3d185ab000e2e9c5758ba90a910e7e0d8801301c6001c1cf8c6918ea043608691c0873f06c40098ea51c723aec20c85ab0a36038c5f98689073e0004038871f0f3e121423743e1874e3f021cfcbf30d1212143d041b1970638e428d87a30b56004c0038ae315b212ac7d281b1010203dc1cf874315d6381c3388575046e00d457d439f8b562ec41d68ede83632b8c23b8e39083216ac28d803703620d560f486890f4106c600785ab0a362e0c71c83d90769056e01288328027004c8c78159002a02140ad87a5020604c4372415b96de004c0ac81b51fba463c00781b1008e13bc1f0815b05360f1421885f7051e0ed41ad841501a90a6e5c98b8f0b1201620adcfdd036e0564042918f008e00545b785b907de0d540ad825a851f0f147ee83d8836316ac28d8e39174e10c40d8401380260e7c0098b6f05360f840db816b06aa0fbc1ef8477051e33547d690a707e61e3c8258fb725f232aa147c651051e1ae43e387c30f761ec42038ca91756412a203c68d0d9d0fbe2dc817f0afe070c23c840707de3352203c4790ca20a3c3e387bb080e32d41b786d2880f1a34368841e86ab06642038cbe8027070c5b7829b160a12842d5900906aa004c0cc9401197d0d565c98b8f0603120c1aa401396de2c142d583e102fe16e408484a103860a6c0d28427085a10ac87983b5001e004c0408f6906023ef2213ccb708c10c060a785cf0cea0c04234846102f605e420c842710be0c5a213c783090632320d2c3ff07fa029484781a51ed10ef634481e885370a6c1de8b6f0386109c2a986c320122c1425085b928020172213c427196232d42d58b04877b0a6c21b83bd084e32d41cfc39f1c71109e0e18b6f0f4608ac1c785b9051633548048e610c3e2b9c59686b716650ef62a9829b16de40241de441f80ba101e23c83f0877b070c23c83bd00ba0fc634681a6877b154c3da822b0b7213bc5478a950aae2a4214dc3bd080e107c0db841b16de0f841e3900902d614340e1842720aa10a401a823105362b041f8841488531fcc655442782d6322c870914f0e3e0fcc92085f0883f12847554407878a0ef45b78407160a3aec0e185f709d2105620a8cd50b42120220ac58d00b1101e1de83e116de40240e183f1877a05fc5b783f1090611e466a86c309ca04fc0b589be87e309741f78cd50c3e0fc483e821303ba288a1f8c3d716421bbc73086b5250607742e543ef89ca2c741eb846c86ab1a342bf835487c32dbc0038c7918f60f363468483034d0ef62d58e39160a0e7e75d81ad8b562dbc7e281ac82e3032c1ba817086cb1a3451042cb859601140ba436389ca2352129cc3521fe05f478441e3a35a518a071c93b01d2038c64d825307be16d464e868d0906078a129c0e901c6326c49d82530d1a327455b8c9728620d92129c47703c7038c64d81a789ca429c3ca87930fe21f4423784750782053c782856481d303a464c80e31936042c64b40e9993224ec0718c9b01d20f7c7e68477193a4024346858306a903a60718c9b02fe070c4be40e384a624ec0f18ec108ee159c64b80e901c632640d38c910b2e158c75b8c9284a732740f180e9006632e45d081c3192e12ac2478eb883c731ac07481e3212e148429180e31932069c6488b6d16d600941fb8c8f03862e720f1cc971ff6038c8028c98834f038c64c851504aa020c01b836304aa24ec04287b50b6603a42b390972542148427640e981c624ec07481e3034e32442d982550106021402281651cde094a0f1c0e901c6078c39e81e301d2323c071802903a202340cd8c9923323bc4649803705e636c20f1c1a7112e32420d3c0e3193203a44a68c8e8293457c041808521120d32074c1d101c6326428a893b0292324c85881e318d6049c0748c9d034e165c648825501064b7c01b83639882325a0d3c93b0b5e324c17980e31932069c5378c9725be08f2074c64f0b2603a20f1c93b006a324c17980e3193239746818c91020a165c0d38c970ace32741d188a906de14720a4c1d10292038c64c851521c1052692781e318d503a67728e8281c716ac28d8e3901c6053c1cf814901d20f8464940e99cd231ac0e8841905e6049c0748e0f0f7e412c26d83f30a9219242298449192d0526003839f0a3616ac071863706c618e418287a3191e074471c8c6b077a324c11b82f3024e05244c64363873e146c2d583630a910ef61cf81d10c9219ec64b8ea524821c945718e4108ee4c5a1cfc51b0b5638e420c8b83175e325c2a4854b0c920e7c2d5851b17060f3471c40e38b56146c0718b831c720ef41e6cb6d16d60f6485943bd8b56146c0718baf0a9615243248b83192e38e420c839f8f46001c63582370ce2133464e40e381c6136c1b1c7a3192238e45b68b6b191e066c1b18de5192d0d8e64781f5098210dc0038c6b1d4a009c705924081c707443d18c910a3616ac2a4863906c632744f380e30cf6324c1d185a105e60dbc56b40e38b56146c2a4863906c6279c64e854b03a238e421a86810462038a1b1c36306cb001c63543638b56146c2a486711c72)) (q (ReplayFast.packedGroup 6 0x397405e80991c6e1e8c2dc8c35045a43fc1298307036e3f3409b82db001e42c409e83a1010102f672e8141015600c46658ca723324b7c8758a0f033602f46698c89050a038c14f837105e60e7c18d83c11a69050621b813b1cba02ac018800701aa398c7358ca7170e08a413d80bd16460a7c0a08cd10b661f9c1ef85fd02fa12ac06b833522be1bf20a0c0ab000e397465380311cc608a405e829f164618cc644939b082902ae01881411cc6077c0db82031cba08a405e86530156038c0b98611195102ae0a081df036e00c47318203045202f43298e5d006601d4082939b08360c6465480ab19150c6628785810a5e46b43ed42038282077c0db803300ea041401882691969077e0a0813b0062077c2bf85b30b5e32c402e85150c9a3a6c29741df828204ec7e28e63006601d401880d507ba0f7c0ef83a90406397411487e71de22c8c727821f017a053c2fe817d006e011425584ed01c6035c1c2834b06263292101c1df07e605040198075020a00c46588515229d077e0a0813b07be398c01980750062035429383b503be2dd47da8515040603a49f38f251f4e06240c38ba1039e0bba101c031028232c40198075020a4ccc8e080bd026a32020efc14102763f1401983b51d160f7c73180750062149c72e822904aa1f9c591827b017a15ec95085fd21c605f436f80e301ae032c4b0865310ca1f3c14f8924828300c406a80331cda038c02581df25be1ed40a085b304aa1f9c1ef8dc903c74a844498e8b0769050673680e30096077c72e803300ea149c0a083df08b6114459d83c6828339b4071804b0406077c96f8ba1006601d40a08e5d0c0e32e48588031017a035c73183d704fe070c349845f0c85077e73680e3006601d40a08cb900620eda0a9c811256d04f603c845d239902f60ef87d48063001c21380311cda04ea018c427017a078c792813d194e00c4669939b273a340c6658479191232f408283fb17ca19440a9413d884e078c7928319027a340c927812f21621a0c2148c87199e211c65d82f30c9e0dbc56e818915b510a618c842703c63c949278d03020a106c23289810f8a3a0a18cc709084d078e213825d1f4e109c9cd939d027a340c0db810508360c6421481e3197d10a620d93491602322a18cccbd19120c64668442781c6035c06583bf8386209205ec25d0352001c39e80bc840739b444680e307b6012a05ec20304ba4b140d48213077e02f40714415866a035c0e1892884070efc07184151cd604d4101800a882b001c0d4825d203d0efe00381a90e110e7e08882f31ea641121c1c1fb03fe35ba184c64d176507f67fe823b03f90c0e3e982d0854331dc67e824b1a4d09ae3298a1314160c2450f424583fe12f20fec48d0776084c0fe89f50542017210ec2e328724732026c01f1df21c9c391876d1d6a09ac7b0804c843305ac54c41d78432075a0fec6a50b1612344fa4149823a049c67a41458092033c5ac41258a2a0c0a086d199024902de3da91850b66095429185210d3e13b42bd40ad878a463c0ac8015010a040c1ae941a814f24fc02580b7132901be025852707b601bc2138477077e1054025406f8096002c1ed806f0b5e127c08681b680df32cc66983750c3e226473288ae8017002c640842918d205ac21c400b8096000c646849b001616cc1f88c8a8017000c646861f001632242c987b50386029c59682550f81002e0018c8d0096059c003800b18d2321c0b5838319021ed43d185b91916162427784e5028a2742001c04b00de000c64087b50b764b7c64381c3015a322426d91e7073d02b60538ef1006e2dda053cc8b09de022e2c080588007012c037800318d2001c9278c891906265c6438567049e322a037c08b00de3202045c04b16d22d940b387b50386022c3f48c8a811709540a4406f80de321c12e8383085231a2037cc7f0096059c96f849f1902084c0fa83df0ace05fc06b8c8b09ca032c486400b8096001c634806f00164b7c0018c8080df2da45b2904b09b6452c220839e801732340038c6902d6012c63f800b0b7232040fa80ad2481002e646804b01ca322c005868d08ee069a005cc7f009638dc64082130b1e07d424d8a3e8007000c644804b0706321c0b5806916d22d940b385b5093e19bc0058c7f24821c7c71380e5214e322a005c3cf10063e6a001c38302d62d8c5b3859700de1c9c3918ec90eda1d8439781fd088a1a9428a8e211d062c1c2608c7f1eb60fcc01280cb014e000c005808b1c36087412287cb10711116646837502d601bc393876d261607bc0fa8c7f08d2322c764859700960e0c6438b6916ca388426085011eb62b24560889f093648cc22244698b2e1e221c1c38308d232221c1c38319163dd463f846f883611ba1c1d25b0e4e1db4034825d1c7210642378c7f03ea0e0c98584c1191a0bde3a182f715d511be3eb857688d3165c92d87271d92388426084cb18fe3d6c1f9880a887350c464380cb090a059c06b804b104e127c64691f310121d12214c429000e3222214c42708523204641836d0096032c242816701ae39ac0a381c312b224f424f83a2885339ac0a0887d190d109e0828e6b083f05ac0838c68882b004c06b80e50026038c24280cb23822c7c64543bf8ffe32021cfc01301c6001c0d8814301ca035c203839f0f6a13bc5b98c8b09ca2cba1cfc0e30362) (q (ReplayFast.packedGroup 6 0x3a40c780c312a9022e0028031011629840258a6d01d202cc0c78955016e267c061c50f00622f9c4f640b787364f9c12a8fff0bc20a1c103823e816702cc3f382551f8a300c25c40b38116029c4cf85830d1a143c002804b01d229840598bc912aa10943ba87f106a502ce04580a7133e160c346850f000a012c0748477069e1064212895502660564503815701fa49fc598408b8f6a2c1496f80050062070c05584ef0116398473292830c5a4abc56088a905160aec007856105f208fa045c08b052a3352055c3df04ba03543da92df04aa3bc46e48085001e078a049c48501c50006620800106f101be89b8cd480d70614182401384aa02142d98f25180602dc2bc400580d6004c071804b000a03940db846f0026038c025806f000a089c07280ab0062419c63c400580d6004c071804b000a00c46368ca501ca32a404985b70155024e002801301c6012c037812101ca32a428b806b194a00c46368e19188101be00980e30096001403780e5195201ac652803118da048c134406f80d6004c071804b01ca06dc018806f08de31e2037c06f20ce02aa037c01301c6012c2dc931f00d638dc25580e5036e1ed412e803101aa1fd482584db161a192433486eb0ce20fcc946850d0516081c037814116c20b44850841b008a02cc04980c3029e510a0a0c06b0026038c02580e5036e048c104406f836e00c463c828d229d01ae00980e3009601ac96f806b002601bc11380d7000a004c071804b01ca2e64655868d0b72032c2c4897480df004c071804b00d616e4002806f00d6004c071804b0b720014072900902822e6434685891559050600980e3009601ac71b85b9027b18c43fa4121800a089c1158ca080df32ac5c982e680d702ac00980e30096039409081df000a00c40358c6d1956218c654406b8242004c071804b01ca00c48258ff309b600d423d87ab20fa01ac1eb813d22961afc84b8ee9083e050c03781af154d04f6090801301c6012c07280310c322d8409e887080d7004c071804b09b602ac07281df028201aa090c01301c6012c07280ab000a16d424f866f13ae048482584db0f5627fa090d067195101ce12490648027004c002903112450016002812100e6039411040278f6a19c41158c090722069ca0c40058242009c2da8005035200c463880e50ce205cc1158c09072250643da81a7a63e147c10a82eb0f0d05ce01880e5034e31e2013c031004e31ec09080e518f216240398c75000a31c40d4841b0d1a11f40b985b904561ed4972851704861e343f687eb006e1e4477a41738062009c63d812101ca31e405880aa804f01cc01387fd02e602ac09081ab20a905ce09080731c6e08b42554027824205cc0b38121004e02ac03984ab1c6d009e0138073024206a412e80e5036e33540ee81ab00e21c9c3b680132616038a0d5c1230406038a039c121000a06a4018822d01c6039403980ab035631e465f81dd004e094c66a930b166e1da2129c03101ca31e4013867902d6002c038871f0f3e4ed20d5c073034d04f607180ab0a7204f474c806e80d7038c2a8867b1dd201aa039c12101ca00142dc92df2012094c03981990d1a162491f87f71cc206aa039c25302424b7c07290090b7200c44418e4d1566009c09085b90f6a06a411592e50486220c7dc92df1c9a130412983dd045a42dc3ae8751225607bc1d483ad25c601cc558824084a7048496f80e5045a038c0028cbf19aa220c115861f1c9a032c06b8920845b004c090c005006204ec4f68a61009629b402180e3024205ac0ac919305f6004404a90f31fc1048602580e3000a010c09d801d133e29b453081210456069e7ba80aa824319ec09f801d154a257c23380a7250e4abc45240058242001400e899f0276069c18381a9286e2554099842f093a1322090c1210b7203943da84ef1c6e11dc00980e3034e070c11684ab04a6020c121829b19aa2dcc00590970a1a032c7bc876315450a6e121943d124d094e01b800f04ba0354071829b04a609ec428800a84f7425c69d914b06b60ed2129c0e319aa187c0658416845b069c072812125be0886a1881b68243069c00980e3024202ac82a81a7004e004c0718121015601c439387550eda0db40d480e503ba0fe413641a7806227b4072803118f2088471b85b90f6a11dc27781c3214e069c02c878f0ab615543ad8f788443004c0718307035202ac1b6803118f202ac2c683e30426004c27282210b6a31ec80483a306c908864fa8a1b149e48c4277858505720b1438b420381ca04140b58159231e02146a38015268e03ea037c0ab01ca050429c822101c6122c1e3820307ae01bc21784aa8443077c66a80310f1231ea101c89d24c220fa0efc5a10b1a335209ec375134604f466a4141828205ce00980e2828303940b98cd5015616340a0813d044105ce07280ab0026038c1ba84850b4240240b98f7315d105ce73283a306661daa0a0c0ab02ce0e8c09ec2311eea32aa09bc6391c7902ae49b80ab1962106c0728cb5210e223a05ec47102c60d7404240ab815624dc55b8b831fba038c05e83a31dd23f740718cb500ba402434680d70196250a05ec03118de3f74071811b170632d402e813901ae402406588fe815732040188c6f02d624dc00980e301ca05543b98cb4806300c40558137017a001c65941378156001c4e640bd8282) (ReplayFast.packedGroup 6 0x31bc00180eb020a03f4071841f06ea0be406b80cb013a245448b832f0146244a04ec1eb0672027207ec00300e603ac08283e50942118c2158483006201cc250800500022d7c5b08003062a070c11d8a8c81d701cc0508031000a00045af8b61000603ac250813f07ca118c215848313260c5411d40eb814200c40008c6f01c60dd4075817118d103ae0718031000a000400182f90272035c06588e903d623ba050c031000a31dc0008c6f047a31c40508c7b0c9e0dbc07e80eb1fba038c1d1848b023a125453c845d14e503ae0188c71000231bc0028c7718d206c4212808d05e603ac7bf82b281fb00c4638800518ee31ec327800118de166c63a80c388362eca050c0fd0062030c6348c710002001411e8c6f00e6000c24f8fdd087e038c335836d090a000c0008a8714e63d9474a891b0142299207ec03118e20004002823d18ee31bc63a841b0ca603f4071814d08fe112a07ec031000a31dc0008c6f00e64ce47928c78818700c46388001000a08f4637807301c2109404682f3022203ac39f8761224631e42d786bb131a052c58281428127024c39d87910062429c63c4093806231e4634808d00e600040028d5301d22c1411986210362090c7ac90b8811301cc0018001000a10642128c8b1902002c8d580e90c9212842304073806227b40128001000a24dc4e6816f000601cc7ad837c80e7000c09d8001000a012c07480730946029c01889ed139a24dc0b785150fc6010c09f83e514da298426081fd1d9605ac04a919280e700144e68515000604ec002804b01d2458401889ed011200040028937139a05bc5368a610276000c296852b0996248a001c003000a01cc049851719a1024e039850d078203f49468107086e000c1f9850f0a2614445c68b89078e009408f9097089a1154229871f0e461c940b58c8b137a270c707872f011a49cc7a884830f3a17ca039c0fd0186000c1f9800500e633442cb811f0e4e1c7c76490e10a5a322c0918fdd012501ce061858d00e5047e08380fd000a314c76a8fdd01d1041e018800318f2419c06140fd806203f40018c7907e606dc0028c77020e038c23f841b023e110c9c187be820f00c400180fd18f206dc20d80c3000a31dc2c3850f07e6000423c85a518e204846348131020d0486089914e820f463c0ac8015008e495207ec0030441030e00183f3000200146598cb50a1e030c0db8001006248648a740c3800224dc0018cb5000a00c463780c301d22c1411986c10fa9030e0008937000632d40188c6f02ce032c08d80d70186127c22d900911fe0172061c16701ae00c40008c6f0236032c24280051966000c65a850f11e6117c994800b2776316a001c3f30002030c09080e301fa2dd408b8485020e227c44980d70236000a083c10701c503f607e81410242035c07180c3000a2e145c38335113e224c2428173823623ca0abcd53001503f609080e301860fcc07e81418b2e050474988070185050609080e3090a030c1f9880702471c7c3918e270f620c7a090c0c3024229b4530813b02460dcc0128923000a0fdc4e641218242048e000893716ea045c9f382bb1d4e3c94957841300b9048679280c302422e445c993e70576048c7ee84a1113e32343fc91268247030ca188cce824300144c0928d255e1204241928d255e048430f8b028243187c1eb8b20820f00044058cb081fb00144058cca81cb0d7c07c8164818700c44f680c318f616bc0028c770002231463740c38062001463b80c318ea000463783f315fa2922061c03116be2d84002889314f6227c5be852118d20f1c22980b718f64abc241861f138e041c0d880e9230a4f9c62b838b0d7902de0188ec113d9022e2e7940e8007032c4794001800a00044e68003199601bc66892df079a334a037c5b30155000e0028001134e33440028001139a0954042814f1de200dc2d983df08ee136492e400180de04ec12e80310116000463a81b716b6004c01b80e318320ee2000d43101160004001841b00de04ec3da800500622d845af8c7918da16cc12a84cb140a31ec8af834d042a0bac05b80e9094a1bfc3d740b784aa02140a78ef1006e0c4a001c031025231e4001811f01c5000e12a80850062056474e4001800604a40004003811601bc09d800500622d845af8c790b660954313808504461454638864526660564074400180de04ec002800301d2004c000400380de04ec0b380010b66000c004c4ab07bd000628a808b171a2e24000400380de04ec2dd825d01aa11fc12a8dc90012189c1118003038a101a045c06f02761ed42a984ef0d860014018808b1552070c23c805907e216ec63d408b80de50c4361406f80de022c059c2430c41022e037808b04e609540598cd50c3e21e4045806f04aa02cc002927f04e609e466a84830c3e02dc9e78b2a816f2a6c94187a680df02cc045800500de038c02585b30106003c02280b719aa122c204861f11522c849e78b02816f01bc071804b0106011404585b302fe1024042857f09ca1d9c57f406f940e020c0078037008a02dc061808b0b6602cc80484a11152187403784251919030e250808b0b6602cc66a88a90812425205bc03113da255421280b7133e168c3f340b7884a02cc053850f0d1a46b49bf87db0f9a4f74021813f071e50540a7819308ee0d3a059c08b000a4b7c2d8804b133e))))) (q (q (q (ReplayFast.packedGroup 6 0x50c307838f27ca03149cd84311c9a11dc0228037002e003c3da84ef036a016c00080db00aa0af48f28137013b001404e801f2316105c3cb8a390e3a13ec028409b878a12d47508102804f00640a1816102b2009c05780b7212e0f7c07a845d1eb6016c06b84b51c9a1ed43bf86a1000214942eb8201013605140abc15712e2243c27d896c82af055c48684f71221055e27c850312dd03d684b801907ca31647ad40b782b20022057c02702b2058400c805b01ae02bc004909701ea02da04dc09b0e1902de84b8019016e022c31240f5801e51941da40b7a1d6425c00c8143010603fc1378271047e0bbc19c82f8815f016c0ac81610f6a4b9403e80090f6a050c3508019212e0f7c3bf80ff0116189405b83890c96016c06b80af000102de84b808b0c4a519405e815305622aac1718a46804f05641ef84ab08b6009c00a9159017a016c3da815902c20f7c255845b004e00548ac818500fa00dc84b83dd075601d422c92af02861a8400c80010a4a1764168838923ca2bd4144814503de027400f903f00a1009e0ac83df0956425c1ee83ab0032009c07a92db0035009e0b0814300321ed40ac83df0956425c07f808308b60f741d583a908b213bc95786a1004e01d405b800504e21b2205bc05b000206640a48145016d009e957838923ca0d041578a468033050c2dc8e37252a055c0b081590032009c255888307524b2209ec433211900663d185b90286055c0ac801920121ed471b84ab212e1dfc0ad817704ba035402d84770002438c69d813d06b609ec5f78ad5001e020c1388193028a36941258d7a8327001430d803916fd05de0bb8c0482b738dc0ab814f08ee016c0c9811b02b5064e0ab8e3702b2006425585b9027a016c3d190eb08ee0004067809d02e300e430f841682b700044a885ad0001050627884fd12dd006696f815702b2050c94a85b90f461ed412e80d509de05041d48019000e053486183c507b1006696f815702c216e43d181430f6a006404a8f69043e10041d3838505a2188c0f986588283055c87187a30f6a13bc003825d01aa4b7c0ac85b900b6412c57681410022005407680f7076a020c1ac853b06b6305c30989fd130905060ab814321c61e8c3da84ef000e097406a92df02b238dc2dc8141076a053400790c301060f148b1854904de1b8c523414195da001c0a0835a82af050c71b85b90f46016c000825d0102005400790ff02ae02f407d810301aa056c5b78dae82b710cc21783c50bee12ac0c4828f076a43e474b800502d9055e1158081008a050c71b85b90f6a009c0ad819302ae479474281710955064e2dc93c10dea4b220abc1430b7202040228027045638dc0ab854d0a3e02b42554157828616e40408045004e38dc02d822b002a1ed40d3828b232a055a0adc1430b7202040228027045600543d187b5010a016c00082bd02b619ec0b68193042a0a2c0d3c3230651064e30985d72012005c00781710c962d145e181d282ef2d446004171815a2c320b6cc670aba31720adc2bd0b72020411580150f6a016c98983210fea0852013c7a300b6009c1e994190ce20e4460b820082af4f94255414384a2058c04241419876053441e413b89b6084a091c3df04ee09f4915808280f301d45068078824309541a6411f810a09bc17741079cc64b5c8ef83d71f6a2e8407e86b081ff1ed474285250bb2179c7f140fd9056207c132881881d301ac19f40e3841a035a06cc1ff19d102de02d90a8815f051440d40a1819a000204ecd01049634aa049c2291f25022625080d714c64fd444982c3056a0362039c4cb0eae2d0a005c96709ee25aa002cc5715e9000e789863b010500060498deb0126002c0398025000a14540008cb100063b2404e80891949027600083f71961022658d8f5a80e750c404940058016024c0029431199500c617c81390cce34ec04a90e30d0d002e0508073012600040028031001603a4582809d01123224668823302b632f2044c09302d6009403887271d920224584409d8126000400281c11965002e0498eaf001500c6049802500e600040028fdd01c6035c08d8031196601c474780ae8063024c0398fdd01c6046c06b80a1004a000c0008005006201c43938ec9016e32d424280cb013a01749ee936320661f5204ec49f013902de049802500e63f74071811b00e21c9478b80d7015f1214065882702ee205424f80fc814301cc00280b701d2070c050918518ae024c7ee816b160a12840018001006203fc0578093000a05b466940af89062a3411e81f1027e4e7c0f580ae81ff01cc582857f09423f740498003000a322464685150fc6459c09f8c82816f02dc0508093004a059c08d807101ae1c9478b8eaf00161214065859f02ee03f609c89a2816f0284049800300020014659805d016e038c08d8ed501961c9c38f87251d921d847078f171aa6320421792470926053c2608f8b1eb6327a05bc001000a32cc0498fdd0381028603985af012600940398b0501c6046c038871f1c1e035c24f8001000a00c40ab84850196027633c8c5a812701cc002803118ee028404e8c7b01fa31d424f8679016e024a07ec0fd01c6000c41140fd8062001463b809d18f6028428a8073094a0e4c0758c69022603fa075c15906d50276018800518ee14540008c6f013a31d474d900e813b028401880050002) (ReplayFast.packedGroup 6 0x3c602d80eda0320002062c0bb02723eaa05dc009004502de2c9858914cd028e0188009132a2f744cd409b890a11e44c5403184ba002406a8031004616c412a8dc9014602ec254805b1de21f9c7e280b721c6058c062809a806343ac004805b01da02ec018800120321f7a076c009006202ec3bb40318176097400480d500b609542d88eff1b92028c00080cd003a10bc1e3852101ae2df42048373006208fc48c40e580b6000406787df01ae05ca06ec0cf1209031676382eb0b3102ee004815907361f9c0118133114502de02393ee81470aec16381611651026e7df8b2880fb01cc48f401982a239d44ec401581020214007827300ed002600a8055001216ec12a825d01aa37243da8385024207bc778803700b600048068f4c802b00242dd83df094a4b7c00c805b0002028c01b8015020a39ac03e809b018a02dc05d8da1049635da05dc0dd0176339a06ec01f01ba2e040858d7881bb2e046ba40b78032002496f85bb014600dc00a81051cd61ed41ef84a500fa026c062805b016e13bc00080dd01761d7a06ec5bb06c5031602a87b504ba03540a182d100124b7c2dd83df094a041473591e506b102de0009019054101f63da8055001216ec1ef84a5014600dc27784770386006402d8001057a175c2ec80dd0a4a0f1c20c807d019e036a03ecbfd226e300200ac05b000203343da8055001216ec12e80d507be13bc05b80c50146050c0728391050e01f400a861305d60c0a00ac0a3002a00242dd80b701ca0e44143807d01e60f7c252805b00aa1ed427780c51d8e03c407640f383e60d84320810281e3002405180150b76070c96f88c30656040c21891e9136103b600485bb016e0f7c252805b00aa1ed4277818d0189039600485bb07be129402d80550f6a006412e80d509de02dc73180c51d8e028c05e80e5010a0a1c1b483850de2175c2ec8525078e03c41cb88f709ee23ea072c0090b760f7c252801525be01f40a680fa818b016c14586f105ca055a05bc7b509de00242dd83df094a11dc0e1805500b602dc062800101b702744ae84f712b5031602d82e51d8e0a2205bc7b509de00242dd83df094a016c13780d7103220ac27c8828814700242dd83df094a4b7c00c80e100b6020c05180bd016e397434280c504e209bc06b80a106b2053447688f911fa239c477834905ae0c343bc9280818b397404180810f6a13bc00485bb07be129412e80d525be015400c8143033e0af43098bdb187603fc13a83c701e2261205bc0a30f6a00242dd83df094a4b7c00c805b018a035c05080b6818b0204735803301e203b400d90fb078d02de11f8359029a23a2051c08301021ed427780090b760f7c25281c325be015400c814300b6028c07880d701420f1c04580ff0f7a4794a3280b304de396c12040b3818a02dc48684ff12cd028e00487b509de16ec1ef84a500b602cc05186e301ae02840ab40a380120e4404085bb07be129412e80d500aa050c3da8c1705a2028c02a843301ca07cc1a082e10ded028e02d8019001216ec1ef84a50142035c05982ab07220a2c3da84ef25be0f1ca3287bd076a004408083250146239c47c84ff11e9028e02d80d70002033405180c592da243c27a8968814702dc49680a312a502de27884f9121502ce0048391010602042dd83df094a070c96f80550032016c763826f01660cf407283c725d2198c371866d0a4a179420082408167020402a801902861ed402d82dd01fe08541e38035037203dc00d40af85a22af462a409b80b60282013c485040900260138255010a05642d9806f0011009e04d802702861a8400c80af018a17342eb867d01b6070c02d8001016602da06dc159010a09e430988de818b01543da80270212050c16881c3015e026c350801900b6000424180b3016e05641ca808504e603141eb8a7c818b056407581950d06396435e40b7895650046d08b471b3902ce241805b0002033c0b840af8136009c00c87b500b6000427781c3015e03140598167019e121425580b705ea397406b8683033202f44b189351cc62c8c13f88648167070c06d939b02b234a4059808481b712ac6cf84790d55031604d80af0032016c0009019018a367c34e8da2818b026c057805b000200640ac80850486188455e8df8815f016c0008abd1bf5026e01387b500b600047ee90eb212e1dfc04d80af1a5640646d240b799ea139423683d710e902be0e190970a1a15fc02d800109ca06743c0846d08d650ca04dc02700b6120c0008fdd019a026a04ec039082d026e06b882080ab01140b08080804f097406a80270102005400783df00aa026c343845b0769026e02a8027010a02041ef8017001e00543da84ef02861a8400c84ab076a4abc04d83c5086612fc306809d01f604c40c4818710d6087c3048e0505de09bc555409d804e02041ef8055001e050c3da84ef09560ed400c8015010a026c219860d255e011402d80f30c1e0e3c9f2920f068e09bc523409b82060614a0d40558032009c0408015013639341ef81430d42016c00083dd078e425c21983a909564e6c02a80fb02620624341800502da42cc84e823f0bfd0156013808107be006400a809b212e12ac9cd805b078e393423b80370f6a13bc0da81430002183c1c793e5018a01542e884d51586465404e4055804e02041ef8019002a026c84b84ab078e)) (q (ReplayFast.packedGroup 6 0x54778800f002601bc03b40098032005412a8085029e3bc401b87a30026009c0048ce10e9e33c200ac02700320024018800700e601e43be8b17115a01ac65e868300fa0e54045808f05be1c4c0c38179002a0f7a047c07900fa0e5400c8031115a2c5c72e808f02462e8459182ee811f01f403c803100320e544568b171cba39ac7318ba1164605f408f408b997a04ac0888d6280fb01e43be825d01aa01cc0188007004e1ed402d8001015e0b3c702407980e603d40184073803200c400380270012016c00092df2332283c65e80cd00e635a46d0808f1bf901ce01380310032283c72e8007233232f402d80d70002033496f800900e635ac6d187211b8901ce8588cbd2012120c34689651272054c6e9897706e20c444a1893306ae3912018c0270062006403992df0012016c0774073804e00c469080270062016c000800919c2222c69340698f66274c9cc89d48063002400c8e370062128496f847700d20fc4049403180b600040188abd1a4500c600c8e3708ee002402d80010062337c2128701205234940aa88ad19dd00c602d855d0001009e00c8027115a01e428a805b00261ed4039877d0d42097406a80311c0a0e5404584a1000201f46da8d2280fb006401388ad00f2016c03e408b8386120c4668ae101521ab494188ca80f30064013807300261ed427781c312fa34aa039c5270efa097406a87b51cba283c58b88ad006639ac7318ba1164601e4039827304de09c41ef818705de38142e685d9043e4b1a039c8ad1cba1df412e80d50f6a016c000808502f605f40bc83df024615fc1778e0500e6307203cc8ad162e283c341877d04ba03543da807901060214022817b02fa05e409182ef1c0a176c10f8a6a80f309cc1388004806302e45e0402780f2027c01880930a1e009c0a780850486028a013c019001200c403c809f011601a496f805b000202ac66f802703a102ae0188079013e024c287805b07960002049ccf3090a024a051c05b25ba000204fc7b50012095443f40938012016c0008ce3245a33ca03cc079003216cc045c0310012016c000807d19c6241c679407d8366000203cc0190b6616ec018800900d3339469593ff19e900c600c80311cba01f400a80790b6616ec293800904ba398c114827f0ee242c40a3808b0c8601a4154408b8c72115c33f808b078d01f672e825d00fa04343b8407d8a4e39ac18383df0012024c0a340318032149c01883df01ea01f400780750127114422d83c71cba02ac59d407d80b600040418243017e4d2a03bc009012601da018c57f00b601cc000401980620064079807d01ca03d405d91990086027c48f811d019600244bf82f30b621f9c497814f0c9e0dc4051409fa332010c05d857f0012016c04f81d102a203dc1bd81f6813f02ec04f9199018a010a04fd199008602ec2bf800900b616c43f38ef1029e003c01b80e7013e193c1bd85330fb6383c72393ea8177002402d8001131226ec4e480f52332010c05d80c91de200dc38c40f58012225a072c0f3006203d40728297008503d6079807d1cda00642bf800901ea25fc48e843d02320ba207bc009130616c44bc40f58336016c888800081e700240188e5d13ca290402d84eb000103c652f8a5705d2296a00cc07d1cba00c403e80190012016c0198efb243e010c0728859006201f400c80331df6487c02180e500b60004735810501e2106c329851505e61d043f287c90a624ee422440f18b222472072c00900b600044c485911391006672e800900321ddc731822902a22d22065c15111c5006600c825d01aa002402d82550fce3bc47e28069008a0b4466d8e6f05110316062877700b600040cd82f3231a1d743978bd0818b002422340bf8eba1d445a140bb8012016c0008a67131226ec39089c881470c743bd8e0f1c8e46349f5819b12fd027e497809f12f101f602d800123161e3c00489e5084a00c48848a4080d30aec85e4031803a008c003800913ca00c4212801d00b6000403e89dd07360f440f9869700d101f600e8701148501a6351863f140500c600380e4801300c47ee8009006205643f38022806302ec018825d0012035402d80c5014601f4065837311a2276c06280a3001201a484b850d008602fc5a689ba817f0024051805b00fa00d405f90ec819702ec00480f30fbd02fe02d8009014601f44a38031075212bc06b80cb23dd01f6018800900b6000405f807d137502fe05d800900b6000401080c901e2290447580391701028e05d800900d2010c02d8001003a1ddc05187df06e202fc8fe40c5801225cc03480310d06002402180f5018a27044d48651215903d60188009090d0316004803109620024018806900862154a2640bb801201a4021803100b60004003939b1cc608948758b230d0612b424380bb10aa2b2c4538b4100f902ee4e089c9135219445d14069817601a47788135045248da034c06900120314072c9e900b643d400040bb801202ec8cc8022818b01a4018800900b600049cd815913ba1f9c2f48a4280d301a42d38069018a03c4004801d0062097406a805b0002273c4dd837300f903160348009003a016c0008031203226544c583d5137501f64ca859300f901a603480bb8062002405d8139018a056407a85bd014602dc257848305aa039451440f5801203140ac80bb0062213a079c0090eee) (q (ReplayFast.packedGroup 6 0x3d7c109800b00d600045238e59006101f60048f5f0426002c035800307ae0ebc03e92af144901f600483d7042601ac3768a2480eb035c018406ba74613bc0238082806f00240038fa680070024001861900160f7c0bf803712fa30ca01bc0091ebe000c3d6861300160f7c0bf800103fe2172001c00900160f7c0018f5f0b6a4024035807501161ad401a817f000207fc42e8a3d002e00dca1c829d230e151411884710ced01d600485b502fe000410981ff10ba49c49578e590fb901ae004800b07be000c2da900900ba01ac004800300160f7c0bf81091eb606942da86b5006a3d7c03a80930e2201f40de8545008e197c1ab829c80fb002404740758012002c1ef8003011616d435a80351ebe28f400b803728720a748c385450cbd01ae1ef80030b6a002c7af806b0012017400081fb1b5a4024180406b838600247af821307be000c2da800b02fe01ac957885c80d7002410983b5001e05d415c862d1ca9006e2068a2e800700241ed8f5f0006002c1ef85bf0036003c01983ab1e2602040ba823b1e8a122437786e100d649c4044406b88e201aa00dc0090016022c00183b51d4e006c11c887080d7002411c800124e21bbc370881714ed006e004800b01160ed4753800300d60204041817503ca006c7a08075087501ae004800b00060f7c2df8f5f0002011c03e82b7071a096c042806b013e08ec04491b926e1027e0048e6b1f4e04d40ed4089a5d203a203ec00901160f7c2df810925b20b440358357014101ae0048a970c022ce2001c00900160f7c2df8109006a3d6c035807d0116022496c8093013e000c0238f8705a20cb419c80a1a68a1be41b38084813f1c441f48679012d024e00481d9215606840ba408980120ae415190ab02e901f6004806b1eb600d400583df02fe042403e808b011201d411e808f93be3e1c0ba4089811221a4789408b80120b2a044c2d1008e351c0f68f410c7501f6004806b1eb6002c7af800105760ae4753817521560b7c394406b80123d6c7af83771d4e005c3ec8f5f0e52000201bc009002e002c0ba4017808e0784041400b80123d7c000800b002e01ac1ed83df1f8a042403e81ef04261eb43ec82171eb6397c1718159032e041444f83a71f820f1c2b48083006e022a03ec00900fa3d6c1f9806b1e4a002c5608f5f0002022402e8039175a0ee2044c1ff082101f6005801703862b8c004843a80e7300c17e808480d73d7c00080cd01ae0efa00bc00b00660f7c8ef8e6b0212005c03584551972227c79782cf05920592035c0091cd6002c7608e63002e49848ef928d07be4abc2b78fc51ebe0004611865f028a002402e800100d611e40ff84110fb2209a035ca9f1b3d005e0048e6b020a477c1f9800b1d820f7c957856f000e3d7c0008fa7025e39b4a258685216227ec7e083c71e5e15a40bd80830cbe00dc0cc82f10042033412b805105321c5418b872d08f251246b3400b80123d7c0008017000e1d948ef8e6b1f8a0f5c22d806b1f4e04bc7928187158201e4276800a80d73d7c00b876523be39ac7e2845b07ae000406b8e4f09da01ac0f7803080d73d7c06b91df0002099c50a8f5f00021d941eb80d70015005e004806b020a3d7c0008073094206248c28f2502fa315c040800f002e00dc1d983b507ae4abc03e83a71c9e2fcc4fc80ad15ea052c02e808916ae07bc045c70f0469022640b800080e700240358f5f00e6116c228845d1eb60ebc71c823b07ae084c0454073801212ac2d78f5f01ae000403982131eb628547278405001501ce035814d169612ac2d78f5f00e649c43718089064e0754045c00901ae00040508529048a2402044c009029a292c93884ab0dc63d7c06b8001067e08ec01a8b57097600c2039cf5f01ae01ac25585af029a2d2c0398e4f1f8a05a2039c0091eb6070c11d824080d700247af800100d612942d7849f00e63d6c1da80d7001e084c7e280830102022411d8031106a185c2b884ed1d220d641e385e70cb60e3407c8421068501ce03584a51ebe035c03985210b5e00047e284ed01162854005408b894a035c2d78031000101ce1e3806b0b5e127c2528f5f00e5022600482f680e73f141f3800101ae393c20084ed0bf6002e066800b12da25c4279896880170504005406b80d60f5c1d983af001e020c2b483c7089a0e9c255918f1f8101ae00480731eb60ed40e1800f1e26315c035808907de08ec04585d10c4a0902045cbf327fa4a0c120406b80123c4c62b8081038612ac8c78183030201ac03c8bf30a3608ec41a876f0482030419e40798a42134a03bc5df0a462fca039c0730bae178c2ef8a7b074d01ce03e8f5f00f212ac00492af00ee224c1488293056a0afc1d28c570582085c7d7807280ef00243d6807680f3002403e89f91ebe12841ee91851f8a393c10f83ab255e315c5f980ad011601e4004918500d63f149f382bb011e08f4151837f0681023e00482bb00d6075c00b8081030600141a1805d0f16066410e874a8117002411d88350d921e2a03ece390a3611341ec4079856a085c9ac40778c2e291a039c0090c1a08ec1a08aaa80df00241c1405b801208ea026c7ef029e3bf40408085000200dc121804c8063033405940278d521a9a004c05b0002462c3c78fb700b6000477c8008803311ac58e401587ae2c3a009c41b084a25ea004c0090032) (ReplayFast.packedGroup 6 0x3cbc2df400b8012001400583db094a01cc00181c3002a3934798820d0002006401a8a2307c6003c26e8ac30e0500d60048fb514f90056004800b0006083400080190a4e04ec01a81c31445002e0048005041a000400c8003001600c4684801509a206b471c4035801200041f184db03fe3422005c00900060834000801900160f8c26e8527000a00d47268073001e164c02284a107ae2b0c3b54045806a000c72681c3075201f201ac005094a0f7c2bf8009000600147929231094a0834000801903860ea4260803100ea342a018c20d01120002007c00905e1002e1068050800b003c1068001003200c4005800500060ea40e1806b003500c6004800507be000c01884dd001e0ea410680011cc6493c7da81c3003600d407186930c3618ac15c82b703b642ec06681ff0012360423c809c806b08342d78ac123c1001600783d7000a0024018820d0002003c00184db038648c41d4806b006a01146c1858d1b41011600480350b2e16046c24035801228ec0ff80591b090016004800f03860f5c001803109b60ea4106800100320014674800b19e2165c0358a3a800b002400180311cc6073c1068fb5249e39ac0078fc51d16070c1eb84db09ba0ea41d680d7006a01dc2bd81e904b200e47e6845d115249840028b59020d00e625585a9028e2bb401c8c170dee26b479d40398012307c1ce82b51e7500d67e2820d0002185403986df0db6159c34c82ef028e01541688abd17ed00c60048003001e0ea4106800100de084c01880071cc639ac4588e730386006c1eb80350e7a08e425580d7026a0cc419b833b086a01e460b84df0baa17e437b82ef0d3215cc61f8045010500d6004800f00060ea4106800100de084c01880070386006c1eb84772462035c0008035066a036a01ac0090426000403783450b2e28ea00dce550bf2395c484801b146900c6004820d042600040378003001e0ea400c8ce7006a00c41eb85b50b5633d47268cf30c3e28cc0e6824a8063002401a820d0002006401c8ce9042601bc00183df08ee00c49188cf30b1a125a01ac009001e0834000801919d2339c109806f19e2165c426820d000200642678cf30072000c1d483d70b5e33d4726861f0a160734519400f80120834000801900060f74045800f006600d40418ce719d2002c10982430ada289c2728cf30b560494678408b80120f7408483db041a000400c8003076218140458047008a3a2c753808f0f5a04ec10981c7013e398c67880a11592024c67740a188da33ca049c00919d241dc43d8cf30c9a2d72047c0090116000c0238e8b076218141ed83dd041a000404984db013e023c731888d249e073c05082c917d22ff45fc8c1f17da11c40ff826a81430f6c1ee808b0006011c74580930762181426d809f011e223405083c7083a0f740458003008e3a2c04983db0762181426d809f011e223426a80df0a4902861ee808b0006011c745809307b60ec430284db013e023c735924f111a13540849075028d023e10680010032023a049c08b0006011c74583b10c0a0f6c1ee820d000200640378535078e11340498cef144e139467985ab0b5e027c6788cf50c9a28b2049c3db000618141ee8535078e11341f380071ce610d40048e6b1cc6001c997408b80060ec430283dd0102053c0458535078e1064106800107b611dc814408b87ba0ec40458003010615b4040860507b60834000801909b6024c04f808f9736023a04fc6e708b22b0a049ce631cd606fc357408f8006136c084820d000200640058cf1145a289c2728cf3159216bc5a78cee811700240408f1300061814084820d000200643d680170426071c0e48377042e06ec26a8e6305c60fa47a085eb026e0d1c0c2821d19d5022602481ff00a101f645d88b508162302028c1c3000601441d4885700d7002400b8fb51cf61f6412040518012214c7da886e80333e8c00c80510012000c7e28e8b03863c940398e4d174e0174035801f0982164c44a406b801237fc08b8c2f1856120c8c5803927ce187c3c98b331642105c1698b270f721a3c34584a1018e138c27381f90e0e0fd46ea40518012006401c806b1b062b8c2d5847700a101ae03580030982462c3c7880f1c4101ae00480190072000c2bf83df08ee01446c1859300ba159c5b8841b1b6a1e8428683bc80a3000c018ce390a3610641aa40198012007c0248003098200646c2806b09ca00e497e87950f2e1c2c38e80310a120144283840f0afe16041ee8d83075204ec518403180124bf43c7880f098201bc26d90bf1b05006600c80158062000c260806b0386005425283db07be0ea42bf8075a31613943ca8b1d16261c2c2058504802b00c40018e4d001201cc02e868d0906187c91f8015117100c600480490006376c26d813b16de36b40e18e4d08e6017200cc0090032149c00181c300621294726805d0b7e0a52018c00923161e3c7db801f07be00c455e8dd68063002429382331fba1f546a7811500e1006600f80030982143c00c8f3109422c141d4857f0a5a1f9478d8071020a118c20c8e1e803300240e1806b0062129434e938f116e00644484031801206cc02e400b80120362001c00300623ec41eb800b00d600d47ad80751eb64a3445e88bf09e24c6203ad271142a024a018c009000600c4252807d1ebe084c005806b00ea0002018c00900fa)))) (q (q (ReplayFast.packedGroup 6 0x114187403d8016010c1b7803d024e263a027c9dd024e0282023c6750cde2bac804805300ba117422f804f008e018400d81d51d861222023c053008e020a02ec053008e19bc575867500ba01dc041806100f501de8048077009d01ee967801b83c2006a023c047007e461c7c382dd00350176582804300f60c2c15682dd00c23e1c04140538cde2bac804854b0cea014c582804305620174185807b9cfa41bc503405d960a010c005813308ba117c9b7804f04c200540ff80c080a719bc575900900a6021c05a804f00ba068c0ff807b08be030203dc66f033201ec048830a80f719bc0cc805d1cfa41bc03d814904bd021e3378077800612ba029c015007e028a027c0b507be029a01ec04300160dbc4448a42805700ac77d40378b360c22019c35707323812014c02d00a5004e001804f006600dc48f802900260fdc00540338066013c001800b007a008c73692591452010c0e58cb903a100f6009804f000600f47368ff324b2273c5f88735008614540e88285084a0f0a01ec003002601dc027803d1316026c2b180d4807b004c001944b00861a1404386a5007a042401d408780ee3b5c42a84a7013e2cf201ec0031a0604149cd801300ee512c02180f127ce0aec3428fc5070e00f40bc818705da108a01ed3e72736512c021809d1cc600cc05d803d038e4ac41d9403d810e25ec01e82f3019a240a043c0771d51004e02780030016311c52d89bb0066512c9cd8e6d006e004c021898913520bcc046936b243a1cec533872f27ce0a04029c0bd0175013e001804b02ce017c001804b010e013c00a803d1135013e025803d0192002c02780430062014a027d259213626a40278988810f000c043804b002a002c0ff816700be226a043c0030096034c01e80770096002c0298043045e496484d88671e961c5438d880f0e5a1db413683691c423a0c260864923be021c1f983c880a70db402940d5a49e010a069c0cf00950346025816700be3e1205dc0bb017d032e01f8080810f0cfc8c38185010d03160e3805a8147005c079406f80de0bfc8e64011807e02040ac93510c5a019405f83d7002200b45aa80510552028a060c9f7081627aa03ac04b13d1018615c82b700e9012601f80828037012400d40198092006200ac04900290006030800080c7018c00040bf96f60002032c065000102f606980008177082c00040ab81a20002017c02f000100ae0158000805b00b4000403f807e0002038c04900e1028e19f8aaa804f1924013400d801a252a050cf950015027605e90b0812b41dc00540939fd6063a047c15f032101f601e922880f34c843d54063807e018a03bc0f5001501ce0ac82fa808b1a94062403d83fe002a007c04b1375002e06a8003011e011403e800b00e6003c01e80790126464c00883ed04f5003e001804500fa149c007809d01be06cc072400b8006002c00780228017000c022807d012a00f4736800b021e037c06580cd00e3008400180710e463ad432e8f4b07e601da04ac003008a01f4736800b0006003c04e850f17cd003e001804500fa023c06a8079012602540078072812b464c099842f16fa425c0088095076a119c2908136801f000c00e803d008a01f403c80931cda002c06f80cb011e03540708c530e4e1d545a18373001d01e6001804500fa037c03c8073022628aa03cc003008a01f49cd9431001501de82580c0808b000c02580210092059c07440399c7203ca018c57f01ce00ea002c1f30c7e10cc1e340038006036406d8fc51d16083473180a31cd6001c00281670002033c01880bb008a035c09a833b00f203b487281568063001400180d91cc639ac003803102ce493c0e780ab00ee1a1407683df007212ac36f8bc70c8501de002820d0002033c06d80d91cd6398c01881670ace035c5d0805d014202fc30f8940807300140b380d907be000c06d841d0752493c00384d509ba3f1474581c31cd62fcc03b857b04b200e2076c0d9000a059c06d841d1cc639ac01883d70b5e15bc5d0805d0142197a06dc1c3000a059c106800101ae03341068001000648c40028485128a036c1eb895881b303b4018820d01b103b6002820d01d9002600481da81ef002412340f5801205ba079c00902e903be00481e681d3002415240e7801229fa072c00910d9038e00482a681bf00245cb40d980121d32065c0091155031e00485848077002401d40c58012162a060c0090775015e0048056817f002477440bb80121cf205cc009182502ce0048f4e815f002471540ad80124a2a055c0090fa90176004805c8153002486240a380123ed2050c00924c100f6004803c813f0024246409d801226e2049c009136d023e00489ae811700242e040898012170a03ec009133101d6004825a80e700244a7406f80120e72035c00907450166004823c80a3002411b4045801208e201ac0090421006e00482168033002410740158012084a007c0091261002e00488d6800b08340288009001e00140058e6b020a39b49cd944b041a000400a87d5157a221c6a54015841a07fc000400f8012000c00783a9000a070c106800b1cc63ed473680070002005400d81ff00122af46ea40158012000c00783a9000a002c736944b1cd6001c1068001094a061c0c480730d060334083400f801200140058e6d273639ac00383db07ba4b5c252817d07c2) (ReplayFast.packedGroup 6 0x400289a9015a1a9400ac09f108100260008307024e21543418842800b00040078105002200144d589510e4e1fc400a80590d4a027c00440158002002c00e899d0b1e29c2002c00112e60012006c00112e500160028011020a00340058a410b362e2c790400d800a04140078ef90e4a39047904005802250c40024009866204140068008801f003c008c0070025003e3528015000200fc0058019004600747e291850102003c02d8159005e00a476f80111c090066000804b00ea005ea18898a802b0004253400f805e00fc76f800b016e166c52d800f00b600a49f3400d800217ba004c0451142236c36288c6800b00044d5864d1481000694e802f007e3b7c004802b000a000c005803100020ed41ff800d013e022c25180931f8a020404180b902ba15a41e3845508a600442ca803324a50046468804d14bd00360048001076a0ffc1fe8005000600fc76f802b00761a94454800d1fba020404182fd029e057404b8afb0aea143479d88d114be05ac81a400d8d4a00fc07188cf05b249fc03f400180020024002800300620ea40068e731162100c00a808b0022039200ac0051162002401f8fc51fba02047dc815d2021004635280e30d361a34598400180120014001803100560ec41d9806300020ff400880c51501004600480ab000600fc002809f0116024c7e28097037602ba004c0050026000c03a802500da1c9c764871f000a000c007804b0a2a00bc4e78bf10016345c26083b5049e28a45be8dc6800b000c00280090b56001c00c801f0022033400a811b00e100560778a288023001400380190012000c04f866f09464b34066816b00e100160018005001216ac071809f0126001c00c802502d64fb2002c03f001216ac002801100923c4c079801b0166505c1eb935100c9004600485ab0021001600485ab0042001455b80118016012c8338a28800b00242d5806b000a002c0258a2900ae029c25782490d1a120c55a927f15dd0016035842f007e001c00485ab0092005409e8005078e00e4789809d00c214e429b801726a2004432f80bf033200b4154806e804300fc00dc0090b5603da00cc003003200242d5809f00ea19bc25192cd00364a341f591308037290c272803f005e086c45e4019804200242d5800300fa290a00ac0270091002600180090016007400a80190036029c4cd858d0079006e00483070132007400a8019006a002c00d8a2900960dd408d80c912a21c9478b91d88037002c00480190b1e006c01e804a8037006400d83cf001100f60058249003a20dc440887700c202a41188d870d96247a01ac00b13ba290c4f480750b1e09240648881105601840548d868033005400e8009060e026400c83cf0069006600a801d0016006405390771335006600e801500324de4004813f0cf60e2c31680691fba05aa01ac00b13ba290c05888ea803300f4004813f002a00740058307013219ec01a93fd14a615241188e4d09822bd400c80a6807b005400e9008806b002400a801d0cf64abc57a80a7012a266a00cc9dd133624bc0ff802515e1005600e80090cf6005400c88c92392257c2519263085a1bec04786a2803300f400c8009060e02644f48025079e00d448f4019802a0024025801d019e017c00c8231103500f600a801d00120a0c01e80198016012c06880cf00be03f44158263103a01840f08018807b0024141801b8036247a01ac01d1452002c12485171ef21d743a884c10d2100560048393002a006c1e7891e803700745148f75001500560048393060e026402583810d4a007433d8527086e033c02f882f10561724402880d002a505c4e588150662206a00ac6f10dbe20b4418850306a22064059881c8013149c21b8009002a059c001804b006a1a9401e80cf00be20bc41580410de21b7c41688310bda18bc32a8805101a140c1a88819103a0b8c00d404182ce012c02f80dc807b0054001800b00860db40684035802a059c001800b00860db403580d0804f018431640158006001c004804120fa031c26884d7213a010c00e803d006a005402384a31c9a29a401385dd0149005683e8007001200d400a803f005e3b7c1d8914b00a2153201ac2bd059a00d45a94041800e0074005804f0082419c4ec404f807a014c021801d0012136c1d484d709a2427402e84a3004e013c30b942d13b101760058a29123e011c14f858d096613945664027803a002c251804f008a0dbc03b829f158e2b145678ad100ba062c207802680ef01144708fbd0c3e1fec579405d958a301c5694047808e002a029c00700860074005861324e2010426d8e7b1c9a128c023ca29123e16340fa8a08808300242a480c700a63d6a01ec3df0012002c00e8007008600f452189e9259a072c4f2403d849a001c00e8009007a275c02380410a92031c029c0792295010600e804709a20ea4918928d008210b458c8105014211b40718a2880830ffc4eb80412291011e4eb84612606153c21684d700830ad43158040801300243378047000e093401ec03d0085011e1ef80098cde113c22e80090332013c58283c70a7601ac29f804727d218a431e830a809f001c01ec04f014d00262278e3908ba19d4337803d160a0f1c29d806b0a7e011c309862905720adc2388bcb001100f6332866f089e38e434d845d08b219d4003804320960ac4028803d1afa)) (q (ReplayFast.packedGroup 3 0x50c4004806701950026000814f02b21fbc4bd400780060034003801313d1001e0008016800b000c00089730002001c4d480ad000a1a9404f8876800f001c00994311481001e326800b0b36030a002c0110d4a001c00280450029001e006800700160024520841b006d0026094800780020014007800b00120074003899d0b1e0064021874706de20ec000899d0d4a1a349bc88448033000400e899d001608c409640098002001435289a9015a39ac4d5800900860064044899d1082086408d898b00e61a3434d88dc803300043528005135239ac4d580090086295c4d28fc50032086408d805513160dfc25380ea8033) (q (ReplayFast.packedGroup 1 0x1c004800112e600140728011000a2904468803b0212002c9f3800d04860494475929d005100360008a41010a053c0ac821913ca145481a4009800e) (ReplayFast.packedGroup 0 0x200140b380030096017c3ac40058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33565 : (runProg 6 (evenMask 217) (s33565,get4 s33565 0) p33565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h35 h36 h38 h44 h47 h52 h71 h72 h74 h85 h98 h99 h102 h103 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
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
  have u39 := (R u47 (R u37 (R u35 Z1969 35) 37) 47)
  have u43 := (R u47 (R u44 (R u35 Z2175 35) 44) 47)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s33565 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1016,Z5337,Z1016,Z1016⟩,⟨(R (R Z2166 u74 74) u108 108),Z6344,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R Z4822 u8 8) u72 72),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1245,(R (R Z5469 u22 22) u36 36),Z1245,Z1245⟩,⟨(R u47 (R u44 Z2440 44) 47),Z6767,(R u47 (R u44 Z2440 44) 47),(R u47 (R u44 Z2440 44) 47)⟩,Z3207⟩,⟨⟨(R Z669 u69 69),(R Z4937 u22 22),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1496,(R (R Z5764 u36 36) u43 43),Z1496,Z1496⟩,⟨(R u52 Z2662 52),Z6958,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3317⟩,⟨⟨Z810,(R Z5080 u43 43),Z810,Z810⟩,⟨Z1636,Z6000,Z1636,Z1636⟩,⟨(R u52 Z2860 52),Z7428,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3604⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5372,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6461,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,(R u52 (R u44 Z3072 44) 52)⟩,⟨⟨(R u10 Z475 10),(R (R Z4855 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1329,(R Z5494 u22 22),Z1329,Z1329⟩,⟨Z2476,Z6795,Z2476,Z2476⟩,(R Z3262 u111 111)⟩,⟨⟨Z685,(R Z4963 u22 22),Z685,Z685⟩,⟨Z1529,(R Z5820 u43 43),Z1529,Z1529⟩,⟨(R u101 Z2738 101),Z7024,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3373⟩,⟨⟨(R u65 Z859 65),(R Z5119 u43 43),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1655,Z6054,Z1655,Z1655⟩,⟨(R u52 Z2877 52),Z7486,(R u52 Z2877 52),(R u52 Z2877 52)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4764 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1147,Z5400,Z1147,Z1147⟩,⟨(R Z2350 u38 38),Z6528,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4880 u8 8) u43 43) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1384 91),Z5599,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2541,Z6838,Z2541,Z2541⟩,Z3278⟩,⟨⟨Z717,Z5009,Z717,Z717⟩,⟨Z1549,Z5850,Z1549,Z1549⟩,⟨Z2790,Z7314,Z2790,Z2790⟩,Z3449⟩,⟨⟨Z918,(R Z5169 u43 43),Z918,Z918⟩,⟨(R u37 Z1885 37),Z6096,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2908 u116 116),Z7555,(R Z2908 u116 116),(R Z2908 u116 116)⟩,Z3743⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4796 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1208,(R Z5431 u22 22),Z1208,Z1208⟩,⟨(R Z2376 u102 102),Z6704,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3187⟩,⟨⟨Z618,(R (R Z4902 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1424 91),(R Z5725 u43 43),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2594,Z6929,Z2594,Z2594⟩,Z3301⟩,⟨⟨(R u71 Z761 71),(R Z5034 u43 43),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1592 91),Z5956,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2829 u39 39),Z7376,(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3524⟩,⟨⟨(R u91 Z967 91),Z5204,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u57 Z2070 57),Z6286,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2940 121),Z7709,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1027,Z5348,Z1027,Z1027⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),Z6358,(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,(R u121 Z2982 121)⟩,⟨⟨Z406,(R (R Z4834 u8 8) u72 72),Z406,Z406⟩,⟨(R Z1252 u72 72),(R Z5477 u22 22),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u47 Z2444 47),Z6776,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3211⟩,⟨⟨Z673,(R Z4944 u43 43),Z673,Z673⟩,⟨Z1501,(R Z5779 u36 36),Z1501,Z1501⟩,⟨(R u52 (R Z2671 u36 36) 52),Z6979,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,Z3325⟩,⟨⟨Z819,Z5085,Z819,Z819⟩,⟨Z1643,Z6021,Z1643,Z1643⟩,⟨(R u52 Z2864 52),Z7436,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3619⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4746 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1135,(R Z5378 u36 36),Z1135,Z1135⟩,⟨(R u37 Z2296 37),Z6470,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u10 Z482 10),(R (R (R (R Z4860 u8 8) u36 36) u43 43) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R Z1354 u74 74),(R Z5502 u22 22),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2483 u108 108) u111 111),Z6804,(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,Z3266⟩,⟨⟨(R u10 Z689 10),(R Z4983 u43 43),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1535,(R Z5830 u43 43),Z1535,Z1535⟩,⟨Z2764,Z7035,Z2764,Z2764⟩,Z3380⟩,⟨⟨Z883,Z5125,Z883,Z883⟩,⟨(R u98 Z1752 98),Z6069,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2887,Z7506,Z2887,Z2887⟩,Z3691⟩⟩,⟨⟨⟨Z141,(R (R (R Z4784 u8 8) u22 22) u72 72),Z141,Z141⟩,⟨(R u21 Z1152 21),Z5404,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2354 u38 38),Z6620,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3158⟩,⟨⟨(R u10 Z576 10),(R (R Z4886 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1389 91),(R Z5628 u43 43),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u52 Z2552 52),Z6862,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3282⟩,⟨⟨Z721,(R Z5015 u36 36),Z721,Z721⟩,⟨(R u27 Z1554 27),Z5854,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2800 u102 102),Z7335,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3472⟩,⟨⟨Z924,Z5177,Z924,Z924⟩,⟨Z2011,Z6236,Z2011,Z2011⟩,⟨(R u57 Z2915 57),Z7637,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3749⟩⟩,⟨⟨⟨Z247,(R (R (R Z4800 u8 8) u22 22) u72 72),Z247,Z247⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5441 u22 22),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2381 u102 102),Z6715,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3195⟩,⟨⟨(R Z642 u5 5),(R Z4906 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1428 91),Z5734,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2641 u99 99) u116 116),Z6934,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3305⟩,⟨⟨Z783,Z5043,Z783,Z783⟩,⟨Z1606,Z5968,Z1606,Z1606⟩,⟨Z2836,Z7395,Z2836,Z2836⟩,Z3546⟩,⟨⟨(R u91 Z980 91),(R (R Z5317 u22 22) u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2100 121),Z6304,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2944 121),Z7721,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1037 u116 116),Z5359,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u44 Z2242 44),Z6372,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4842 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5484 u22 22) u43 43),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2448 44),Z6781,(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R u47 Z3225 47)⟩,⟨⟨(R u10 Z677 10),Z4949,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1507,(R Z5789 u43 43),Z1507,Z1507⟩,⟨(R u37 Z2706 37),Z6986,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3341⟩,⟨⟨Z826,(R (R Z5094 u22 22) u43 43),Z826,Z826⟩,⟨Z1647,Z6026,Z1647,Z1647⟩,⟨Z2869,Z7443,Z2869,Z2869⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4750 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,Z5385,Z1139,Z1139⟩,⟨(R u101 Z2320 101),Z6486,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1358 u74 74),(R Z5507 u22 22),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2487 u108 108),Z6823,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3270⟩,⟨⟨Z700,Z4989,Z700,Z700⟩,⟨Z1540,(R Z5834 u43 43),Z1540,Z1540⟩,⟨(R (R Z2778 u22 22) u38 38),Z7296,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3417⟩,⟨⟨(R Z906 u22 22),Z5139,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6077,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2894,Z7514,Z2894,Z2894⟩,Z3699⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4788 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u71 Z1182 71),Z5409,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2359,Z6628,Z2359,Z2359⟩,Z3174⟩,⟨⟨Z596,(R (R Z4891 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1393 91),Z5648,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u98 Z2573 98),Z6881,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3288⟩,⟨⟨Z725,(R Z5021 u43 43),Z725,Z725⟩,⟨(R u27 Z1571 27),Z5865,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2805 u102 102),Z7342,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3491⟩,⟨⟨Z929,Z5183,Z929,Z929⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z6250,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u121 Z2932 121),Z7665,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3754⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R (R Z4805 u8 8) u22 22) u43 43) u72 72),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1229,(R Z5452 u22 22),Z1229,Z1229⟩,⟨(R u47 (R (R Z2404 u39 39) u43 43) 47),Z6720,(R u47 (R (R Z2404 u39 39) u43 43) 47),(R u47 (R (R Z2404 u39 39) u43 43) 47)⟩,Z3199⟩,⟨⟨Z648,(R Z4913 u43 43),Z648,Z648⟩,⟨Z1447,Z5744,Z1447,Z1447⟩,⟨(R u52 Z2648 52),Z6943,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3309⟩,⟨⟨Z800,Z5051,Z800,Z800⟩,⟨Z1622,Z5976,Z1622,Z1622⟩,⟨Z2845,Z7400,Z2845,Z2845⟩,Z3572⟩,⟨⟨Z992,(R Z5321 u22 22),Z992,Z992⟩,⟨(R Z2112 u97 97),Z6318,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2952 57),Z7807,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4735 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1041 u116 116),Z5367,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2276,Z6396,Z2276,Z2276⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 Z465 10),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u10 Z465 10),(R u10 Z465 10)⟩,⟨Z1307,(R Z5490 u22 22),Z1307,Z1307⟩,⟨(R u44 Z2453 44),Z6790,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3246⟩,⟨⟨Z681,(R (R Z4958 u22 22) u43 43),Z681,Z681⟩,⟨Z1519,Z5796,Z1519,Z1519⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7010,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3355⟩,⟨⟨Z830,Z5104,Z830,Z830⟩,⟨Z1651,Z6042,Z1651,Z1651⟩,⟨Z2873,Z7467,Z2873,Z2873⟩,Z3661⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R (R Z4756 u8 8) u72 72),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R Z1143 u85 85),(R Z5392 u43 43),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2341,Z6510,Z2341,Z2341⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4872 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1380 91),Z5583,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2525 121),Z6831,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3274⟩,⟨⟨Z707,Z5001,Z707,Z707⟩,⟨Z1544,Z5844,Z1544,Z1544⟩,⟨Z2783,Z7305,Z2783,Z2783⟩,Z3443⟩,⟨⟨Z911,Z5146,Z911,Z911⟩,⟨(R (R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39) u43 43),Z6090,(R (R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39) u43 43),(R (R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39) u43 43)⟩,⟨Z2901,Z7543,Z2901,Z2901⟩,Z3727⟩⟩,⟨⟨⟨Z181,(R (R Z4792 u8 8) u72 72),Z181,Z181⟩,⟨(R u71 Z1194 71),Z5414,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2367,Z6668,Z2367,Z2367⟩,Z3181⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4898 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1404 27),Z5660,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2585,Z6920,Z2585,Z2585⟩,Z3295⟩,⟨⟨(R u71 Z752 71),(R Z5029 u43 43),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1585 91),Z5870,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2813,Z7352,Z2813,Z2813⟩,Z3517⟩,⟨⟨Z933,Z5189,Z933,Z933⟩,⟨(R (R Z2058 u102 102) u103 103),Z6264,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R u121 Z2936 121),Z7677,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3799⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z4810 u8 8) u22 22) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1236,(R Z5462 u22 22),Z1236,Z1236⟩,⟨(R u47 (R u44 Z2436 44) 47),Z6729,(R u47 (R u44 Z2436 44) 47),(R u47 (R u44 Z2436 44) 47)⟩,Z3203⟩,⟨⟨Z660,Z4917,Z660,Z660⟩,⟨Z1476,Z5750,Z1476,Z1476⟩,⟨(R u52 Z2654 52),Z6951,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3313⟩,⟨⟨Z804,(R Z5073 u22 22),Z804,Z804⟩,⟨Z1629,Z5986,Z1629,Z1629⟩,⟨(R Z2856 u103 103),Z7409,(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3591⟩,⟨⟨(R u52 Z1004 52),(R Z5325 u22 22),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u44 Z2129 44),Z6328,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2974 121),Z7841,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1018,Z5340,Z1018,Z1018⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),Z6346,(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R Z4826 u8 8) u72 72),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1248 u72 72),(R (R Z5470 u22 22) u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u47 (R u44 Z2441 44) 47),Z6768,(R u47 (R u44 Z2441 44) 47),(R u47 (R u44 Z2441 44) 47)⟩,Z3208⟩,⟨⟨(R Z670 u69 69),Z4940,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1498 u85 85),(R (R Z5765 u36 36) u43 43),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u52 Z2665 52),Z6971,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3319⟩,⟨⟨Z813,Z5082,Z813,Z813⟩,⟨Z1640,Z6006,Z1640,Z1640⟩,⟨Z2861,Z7431,Z2861,Z2861⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4742 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1132,(R (R Z5374 u36 36) u43 43),Z1132,Z1132⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6462,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3091⟩,⟨⟨(R u10 Z478 10),(R (R Z4856 u8 8) u72 72),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1344,(R Z5496 u22 22),Z1344,Z1344⟩,⟨Z2477,Z6798,Z2477,Z2477⟩,(R Z3263 u111 111)⟩,⟨⟨Z686,(R Z4964 u22 22),Z686,Z686⟩,⟨Z1530,(R Z5822 u43 43),Z1530,Z1530⟩,⟨(R u101 Z2740 101),Z7025,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3375⟩,⟨⟨(R u65 Z866 65),Z5121,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1656,Z6056,Z1656,Z1656⟩,⟨(R u52 Z2878 52),Z7487,(R u52 Z2878 52),(R u52 Z2878 52)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4766 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,Z5401,Z1148,Z1148⟩,⟨(R Z2351 u38 38),Z6606,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨Z560,(R (R Z4883 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1385 91),Z5601,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u52 Z2542 52),Z6857,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3279⟩,⟨⟨(R Z718 u74 74),Z5011,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1550,Z5851,Z1550,Z1550⟩,⟨Z2792,Z7317,Z2792,Z2792⟩,Z3469⟩,⟨⟨Z920,(R Z5170 u43 43),Z920,Z920⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z6098,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩,⟨Z2909,Z7564,Z2909,Z2909⟩,Z3745⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4797 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1210,(R Z5432 u22 22),Z1210,Z1210⟩,⟨(R Z2377 u102 102),Z6706,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3188⟩,⟨⟨Z621,(R (R Z4903 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1425 91),(R Z5727 u43 43),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u52 (R u35 Z2597 35) 52),Z6930,(R u52 (R u35 Z2597 35) 52),(R u52 (R u35 Z2597 35) 52)⟩,Z3302⟩,⟨⟨(R u71 Z764 71),Z5040,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u91 Z1596 91),Z5965,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2830 u39 39),Z7385,(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3525⟩,⟨⟨(R u91 Z971 91),(R Z5313 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z2086 u33 33) u43 43),Z6290,(R (R Z2086 u33 33) u43 43),(R (R Z2086 u33 33) u43 43)⟩,⟨(R u121 Z2941 121),Z7710,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1029,Z5350,Z1029,Z1029⟩,⟨(R u44 Z2235 44),Z6369,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z2998⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4835 u8 8) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1253 u72 72),(R Z5478 u22 22),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u47 Z2445 47),Z6777,(R u47 Z2445 47),(R u47 Z2445 47)⟩,(R u47 Z3214 47)⟩,⟨⟨Z674,Z4946,Z674,Z674⟩,⟨Z1503,(R Z5780 u36 36),Z1503,Z1503⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6980,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3326⟩,⟨⟨Z822,(R Z5089 u22 22),Z822,Z822⟩,⟨Z1644,Z6022,Z1644,Z1644⟩,⟨(R u52 Z2865 52),Z7438,(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4747 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1136,(R Z5379 u36 36),Z1136,Z1136⟩,⟨(R u101 Z2307 101),Z6481,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u10 Z484 10),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1355,(R Z5503 u22 22),Z1355,Z1355⟩,⟨(R (R Z2484 u108 108) u111 111),Z6805,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,Z3267⟩,⟨⟨(R u10 Z690 10),Z4985,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1536,(R Z5831 u43 43),Z1536,Z1536⟩,⟨(R Z2774 u38 38),Z7036,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3412⟩,⟨⟨Z898,Z5127,Z898,Z898⟩,⟨(R u98 Z1753 98),Z6070,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2888,Z7509,Z2888,Z2888⟩,Z3692⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4785 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1163 21),Z5405,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2355 u38 38),Z6622,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3161⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4887 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1390 91),Z5636,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u52 Z2554 52),Z6871,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3283⟩,⟨⟨(R Z722 u74 74),(R Z5016 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1558 27),Z5857,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2802 u102 102),Z7337,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3475⟩,⟨⟨Z925,Z5179,Z925,Z925⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z6238,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,⟨(R u57 Z2929 57),Z7640,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3750⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z4801 u8 8) u22 22) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5443 u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u47 Z2385 47),Z6716,(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3196⟩,⟨⟨(R Z643 u5 5),Z4908,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1429 91),Z5735,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2642 u116 116),Z6935,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3306⟩,⟨⟨Z793,Z5044,Z793,Z793⟩,⟨Z1618,Z5970,Z1618,Z1618⟩,⟨Z2837,Z7396,Z2837,Z2837⟩,Z3547⟩,⟨⟨(R u91 Z982 91),(R Z5318 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2102 121),Z6306,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2945 121),Z7722,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3891,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1038 u116 116),Z5361,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u44 (R (R Z2244 u36 36) u43 43) 44),Z6378,(R u44 (R (R Z2244 u36 36) u43 43) 44),(R u44 (R (R Z2244 u36 36) u43 43) 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z4843 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5485 u22 22) u43 43),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2450,Z6782,Z2450,Z2450⟩,Z3233⟩,⟨⟨(R u10 Z678 10),(R Z4953 u22 22),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1510,(R Z5791 u43 43),Z1510,Z1510⟩,⟨(R u37 Z2708 37),Z6989,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3351⟩,⟨⟨(R Z827 u72 72),(R Z5095 u22 22),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1648,Z6028,Z1648,Z1648⟩,⟨(R u52 Z2870 52),Z7462,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4752 u8 8) u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1140,Z5387,Z1140,Z1140⟩,⟨(R u101 Z2322 101),Z6488,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1377 27),(R Z5508 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2516 121),Z6826,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3271⟩,⟨⟨Z701,Z4990,Z701,Z701⟩,⟨Z1541,(R Z5836 u43 43),Z1541,Z1541⟩,⟨(R (R Z2779 u22 22) u38 38),Z7299,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3418⟩,⟨⟨(R Z908 u22 22),Z5141,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6078,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2895,Z7516,Z2895,Z2895⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1183,Z5410,Z1183,Z1183⟩,⟨Z2361,Z6662,Z2361,Z2361⟩,Z3178⟩,⟨⟨Z608,(R (R Z4892 u8 8) u72 72),Z608,Z608⟩,⟨Z1394,Z5649,Z1394,Z1394⟩,⟨Z2574,Z6882,Z2574,Z2574⟩,Z3290⟩,⟨⟨Z727,Z5024,Z727,Z727⟩,⟨(R u27 Z1572 27),Z5866,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2806,Z7345,Z2806,Z2806⟩,Z3493⟩,⟨⟨Z930,Z5184,Z930,Z930⟩,⟨(R (R (R Z2036 u8 8) u36 36) u39 39),Z6261,(R (R (R Z2036 u8 8) u36 36) u39 39),(R (R (R Z2036 u8 8) u36 36) u39 39)⟩,⟨(R u121 Z2933 121),Z7666,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4807 u8 8) u22 22) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1231,(R Z5457 u22 22),Z1231,Z1231⟩,⟨(R u47 (R Z2406 u39 39) 47),Z6723,(R u47 (R Z2406 u39 39) 47),(R u47 (R Z2406 u39 39) 47)⟩,Z3200⟩,⟨⟨Z654,Z4914,Z654,Z654⟩,⟨(R u21 Z1455 21),Z5747,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u52 Z2649 52),Z6944,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3310⟩,⟨⟨(R Z801 u8 8),Z5052,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1623,Z5982,Z1623,Z1623⟩,⟨Z2847,Z7403,Z2847,Z2847⟩,Z3574⟩,⟨⟨Z1001,(R Z5322 u22 22),Z1001,Z1001⟩,⟨Z2117,Z6319,Z2117,Z2117⟩,⟨(R u57 Z2953 57),Z7815,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R Z4736 u8 8) u22 22) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5369,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u47 (R u37 Z2278 37) 47),Z6398,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,Z3052⟩,⟨⟨(R u10 Z469 10),(R (R Z4850 u8 8) u72 72),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u10 Z1319 10),(R Z5491 u22 22),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u44 Z2454 44),Z6791,(R u44 Z2454 44),(R u44 Z2454 44)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u10 Z682 10),(R Z4959 u22 22),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1521 u22 22),Z5805,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u101 Z2729 101),Z7013,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3357⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5111,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1652,Z6044,Z1652,Z1652⟩,⟨Z2874,Z7476,Z2874,Z2874⟩,Z3663⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R (R Z4757 u8 8) u72 72),(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R Z1144 u85 85),(R Z5393 u43 43),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2342,Z6512,Z2342,Z2342⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4876 u8 8) u43 43) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1381 91),Z5591,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2529 121),Z6833,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3275⟩,⟨⟨Z711,Z5003,Z711,Z711⟩,⟨Z1546,Z5847,Z1546,Z1546⟩,⟨Z2784,Z7306,Z2784,Z2784⟩,Z3445⟩,⟨⟨Z913,Z5159,Z913,Z913⟩,⟨(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39),Z6092,(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39),(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39)⟩,⟨Z2905,Z7544,Z2905,Z2905⟩,Z3729⟩⟩,⟨⟨⟨Z182,(R (R Z4793 u8 8) u72 72),Z182,Z182⟩,⟨(R Z1196 u85 85),Z5415,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2368,Z6670,Z2368,Z2368⟩,Z3182⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4899 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1421 91),Z5661,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u98 Z2586 98),Z6921,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3296⟩,⟨⟨Z753,(R Z5031 u43 43),Z753,Z753⟩,⟨(R u91 Z1586 91),Z5871,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2815,Z7371,Z2815,Z2815⟩,Z3519⟩,⟨⟨Z934,Z5190,Z934,Z934⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6270,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2937 121),Z7685,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R (R Z4811 u8 8) u22 22) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1238,(R Z5463 u22 22),Z1238,Z1238⟩,⟨(R u47 Z2437 47),Z6730,(R u47 Z2437 47),(R u47 Z2437 47)⟩,Z3204⟩,⟨⟨(R Z665 u69 69),Z4918,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1483,Z5751,Z1483,Z1483⟩,⟨(R u52 Z2656 52),Z6953,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3314⟩,⟨⟨Z806,Z5074,Z806,Z806⟩,⟨Z1631,Z5987,Z1631,Z1631⟩,⟨(R Z2857 u103 103),Z7410,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3598⟩,⟨⟨(R u52 Z1005 52),(R Z5326 u22 22),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6338,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2975 121),Z7842,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1021,Z5341,Z1021,Z1021⟩,⟨(R (R Z2219 u108 108) u111 111),Z6348,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R Z4827 u8 8) u72 72),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1250 u72 72),(R (R Z5473 u22 22) u43 43),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u47 (R u44 Z2442 44) 47),Z6771,(R u47 (R u44 Z2442 44) 47),(R u47 (R u44 Z2442 44) 47)⟩,Z3209⟩,⟨⟨Z671,(R Z4942 u36 36),Z671,Z671⟩,⟨(R Z1499 u85 85),(R Z5774 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u52 (R Z2668 u36 36) 52),Z6974,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3321⟩,⟨⟨Z815,Z5083,Z815,Z815⟩,⟨Z1641,Z6018,Z1641,Z1641⟩,⟨Z2862,Z7432,Z2862,Z2862⟩,Z3614⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R (R Z4743 u8 8) u43 43) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1133,(R Z5376 u36 36),Z1133,Z1133⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6463,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u10 Z480 10),(R (R Z4857 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1348,(R Z5498 u22 22),Z1348,Z1348⟩,⟨Z2481,Z6800,Z2481,Z2481⟩,Z3264⟩,⟨⟨Z687,Z4979,Z687,Z687⟩,⟨Z1531,(R Z5828 u43 43),Z1531,Z1531⟩,⟨(R Z2748 u85 85),Z7026,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3376⟩,⟨⟨(R u65 Z872 65),Z5123,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1657,Z6058,Z1657,Z1657⟩,⟨Z2879,Z7488,Z2879,Z2879⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4767 u8 8) u72 72),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u21 Z1149 21),Z5402,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2352,Z6608,Z2352,Z2352⟩,(R u121 Z3149 121)⟩,⟨⟨Z565,(R (R Z4884 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1387 91),Z5604,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u52 Z2545 52),Z6860,(R u52 Z2545 52),(R u52 Z2545 52)⟩,Z3280⟩,⟨⟨(R Z719 u74 74),(R (R Z5013 u36 36) u43 43),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1551,Z5852,Z1551,Z1551⟩,⟨Z2794,Z7318,Z2794,Z2794⟩,Z3470⟩,⟨⟨Z921,Z5172,Z921,Z921⟩,⟨(R u101 Z1901 101),Z6100,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2910 u116 116),Z7565,(R Z2910 u116 116),(R Z2910 u116 116)⟩,Z3746⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4798 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1219,(R Z5436 u22 22),Z1219,Z1219⟩,⟨(R Z2379 u102 102),Z6710,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3192⟩,⟨⟨(R Z639 u5 5),Z4904,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1426 91),(R Z5728 u43 43),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u52 (R u35 Z2600 35) 52),Z6931,(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,Z3303⟩,⟨⟨(R Z773 u111 111),Z5041,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u91 Z1597 91),Z5966,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2832 u39 39),Z7386,(R Z2832 u39 39),(R Z2832 u39 39)⟩,Z3539⟩,⟨⟨(R u91 Z973 91),(R Z5314 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2093 121),Z6294,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2942 121),Z7711,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3880,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1032,Z5352,Z1032,Z1032⟩,⟨(R u44 Z2236 44),Z6370,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4836 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5481 u22 22) u43 43),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2446 44),Z6778,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R u47 Z3219 47)⟩,⟨⟨Z675,Z4947,Z675,Z675⟩,⟨Z1504,(R Z5783 u36 36),Z1504,Z1504⟩,⟨Z2700,Z6981,Z2700,Z2700⟩,Z3327⟩,⟨⟨(R Z824 u72 72),(R Z5090 u22 22),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1645,Z6023,Z1645,Z1645⟩,⟨(R u52 Z2866 52),Z7441,(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4748 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,(R Z5380 u36 36),Z1137,Z1137⟩,⟨(R u101 Z2310 101),Z6482,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u10 Z485 10),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1356 u74 74),(R Z5505 u22 22),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2485 u111 111),Z6818,(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3268⟩,⟨⟨Z691,Z4986,Z691,Z691⟩,⟨Z1537,(R Z5832 u43 43),Z1537,Z1537⟩,⟨(R (R Z2776 u22 22) u38 38),Z7293,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3413⟩,⟨⟨(R Z904 u22 22),Z5132,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u98 Z1754 98),Z6071,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2889,Z7510,Z2889,Z2889⟩,Z3694⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4786 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1173 u7 7),Z5407,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2356,Z6624,Z2356,Z2356⟩,Z3172⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4888 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1391 91),Z5643,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u52 Z2556 52),Z6872,(R u52 Z2556 52),(R u52 Z2556 52)⟩,Z3284⟩,⟨⟨(R Z723 u74 74),(R Z5017 u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1560 27),Z5859,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2803 u102 102),Z7340,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3488⟩,⟨⟨Z926,Z5180,Z926,Z926⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z6246,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u121 Z2930 121),Z7661,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3752⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R Z4802 u8 8) u22 22) u72 72),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5447 u22 22),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u47 Z2392 47),Z6717,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3197⟩,⟨⟨Z645,Z4909,Z645,Z645⟩,⟨(R u91 Z1430 91),Z5736,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6938,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3307⟩,⟨⟨(R Z798 u8 8),Z5047,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1620,Z5972,Z1620,Z1620⟩,⟨Z2839,Z7397,Z2839,Z2839⟩,Z3550⟩,⟨⟨Z985,(R (R Z5319 u22 22) u43 43),Z985,Z985⟩,⟨(R u121 Z2106 121),Z6308,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2947 57),Z7805,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4733 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1039 u116 116),Z5364,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u44 (R (R Z2245 u36 36) u43 43) 44),Z6390,(R u44 (R (R Z2245 u36 36) u43 43) 44),(R u44 (R (R Z2245 u36 36) u43 43) 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4846 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5487 u22 22) u43 43),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2451,Z6785,Z2451,Z2451⟩,Z3239⟩,⟨⟨Z679,(R Z4955 u22 22),Z679,Z679⟩,⟨Z1512,(R Z5792 u43 43),Z1512,Z1512⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6990,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3352⟩,⟨⟨(R Z828 u72 72),(R Z5098 u22 22),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1649,Z6038,Z1649,Z1649⟩,⟨(R u52 Z2871 52),Z7465,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1141,(R Z5390 u43 43),Z1141,Z1141⟩,⟨(R Z2325 u111 111),Z6502,(R Z2325 u111 111),(R Z2325 u111 111)⟩,(R u57 Z3116 57)⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4868 u8 8) u43 43) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1378 91),Z5535,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2519 121),Z6827,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3272⟩,⟨⟨Z705,Z4995,Z705,Z705⟩,⟨Z1542,Z5839,Z1542,Z1542⟩,⟨Z2780,Z7301,Z2780,Z2780⟩,Z3420⟩,⟨⟨(R Z909 u22 22),Z5144,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6079,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2899,Z7520,Z2899,Z2899⟩,Z3725⟩⟩,⟨⟨⟨Z175,(R (R Z4790 u8 8) u72 72),Z175,Z175⟩,⟨(R u71 Z1184 71),Z5411,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2362,Z6664,Z2362,Z2362⟩,Z3179⟩,⟨⟨(R Z612 u74 74),(R (R Z4894 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1395 27),Z5656,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u98 Z2577 98),Z6883,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3292⟩,⟨⟨(R u47 Z728 47),Z5025,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1580 91),Z5867,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2808,Z7347,Z2808,Z2808⟩,Z3495⟩,⟨⟨Z931,Z5187,Z931,Z931⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6262,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2934 121),Z7675,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3757⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z4808 u8 8) u22 22) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1232,(R Z5460 u22 22),Z1232,Z1232⟩,⟨(R u47 (R (R Z2407 u39 39) u43 43) 47),Z6725,(R u47 (R (R Z2407 u39 39) u43 43) 47),(R u47 (R (R Z2407 u39 39) u43 43) 47)⟩,Z3201⟩,⟨⟨Z656,Z4915,Z656,Z656⟩,⟨(R u21 Z1456 21),Z5748,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u52 Z2651 52),Z6945,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3311⟩,⟨⟨(R Z802 u8 8),Z5053,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1626,Z5984,Z1626,Z1626⟩,⟨(R Z2853 u103 103),Z7405,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3575⟩,⟨⟨(R u52 Z1002 52),(R Z5323 u22 22),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u44 Z2118 44),Z6320,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2956 57),Z7816,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4737 u8 8) u72 72),Z35,Z35⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5370,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u37 Z2284 37),Z6400,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u52 (R u44 Z3066 44) 52)⟩,⟨⟨(R u10 Z471 10),(R (R Z4852 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u10 Z1321 10),(R Z5492 u22 22),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2455,Z6792,Z2455,Z2455⟩,Z3259⟩,⟨⟨(R u10 Z683 10),(R Z4960 u22 22),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1524 u22 22),(R Z5818 u43 43),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u101 Z2732 101),Z7014,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3359⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5115,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1653,Z6046,Z1653,Z1653⟩,⟨Z2875,Z7477,Z2875,Z2875⟩,Z3665⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R (R (R Z4760 u8 8) u43 43) u72 72),(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R Z1145 u85 85),(R Z5394 u43 43),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2345,Z6522,Z2345,Z2345⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4878 u8 8) u43 43) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1382 91),Z5594,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2532 121),Z6836,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3276⟩,⟨⟨Z712,(R Z5004 u43 43),Z712,Z712⟩,⟨Z1547,Z5848,Z1547,Z1547⟩,⟨Z2786,Z7309,Z2786,Z2786⟩,Z3446⟩,⟨⟨Z914,(R Z5165 u43 43),Z914,Z914⟩,⟨(R u98 Z1857 98),Z6093,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2906 u116 116),Z7545,(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3732⟩⟩,⟨⟨⟨Z187,(R (R Z4794 u8 8) u72 72),Z187,Z187⟩,⟨Z1201,Z5416,Z1201,Z1201⟩,⟨Z2371,Z6672,Z2371,Z2371⟩,Z3184⟩,⟨⟨(R Z616 u108 108),(R (R Z4900 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1422 91),Z5691,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u98 Z2587 98),Z6924,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3299⟩,⟨⟨(R u71 Z755 71),(R Z5032 u43 43),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u91 Z1590 91),Z5878,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2824,Z7374,Z2824,Z2824⟩,Z3521⟩,⟨⟨Z935,Z5191,Z935,Z935⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6272,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2938 121),Z7686,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3811⟩⟩,⟨⟨⟨(R u71 Z343 71),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1240,(R (R (R Z5465 u22 22) u36 36) u43 43),Z1240,Z1240⟩,⟨(R u47 Z2438 47),Z6764,(R u47 Z2438 47),(R u47 Z2438 47)⟩,Z3205⟩,⟨⟨(R Z666 u69 69),Z4919,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1494 u85 85),(R (R Z5761 u36 36) u43 43),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u52 Z2658 52),Z6956,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3315⟩,⟨⟨Z807,Z5075,Z807,Z807⟩,⟨Z1634,Z5988,Z1634,Z1634⟩,⟨(R Z2858 u103 103),Z7423,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3599⟩,⟨⟨(R u52 Z1007 52),Z5334,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u98 Z2148 98),Z6340,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2976 121),Z7852,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1026,(R Z5342 u36 36),Z1026,Z1026⟩,⟨(R (R Z2220 u99 99) u108 108),Z6354,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R Z4832 u8 8) u72 72),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R Z1251 u72 72),(R Z5474 u22 22),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u47 Z2443 47),Z6773,(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3210⟩,⟨⟨(R u10 Z672 10),Z4943,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1500,(R Z5776 u36 36),Z1500,Z1500⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6976,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3323⟩,⟨⟨Z816,Z5084,Z816,Z816⟩,⟨Z1642,Z6020,Z1642,Z1642⟩,⟨Z2863,Z7433,Z2863,Z2863⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4744 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,(R Z5377 u36 36),Z1134,Z1134⟩,⟨(R u37 Z2294 37),Z6464,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u10 Z481 10),(R (R Z4858 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1351,(R Z5500 u22 22),Z1351,Z1351⟩,⟨(R (R Z2482 u108 108) u111 111),Z6803,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3265⟩,⟨⟨(R u10 Z688 10),Z4980,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1534,(R Z5829 u43 43),Z1534,Z1534⟩,⟨Z2753,Z7034,Z2753,Z2753⟩,Z3378⟩,⟨⟨(R Z878 u85 85),Z5124,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1658,Z6060,Z1658,Z1658⟩,⟨Z2883,Z7504,Z2883,Z2883⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4770 u8 8) u72 72),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u21 Z1150 21),Z5403,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R Z2353 u38 38),Z6618,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u44 Z574 44),(R (R Z4885 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1388 91),Z5621,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2548,Z6861,Z2548,Z2548⟩,Z3281⟩,⟨⟨(R Z720 u74 74),(R Z5014 u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1552,Z5853,Z1552,Z1552⟩,⟨Z2797,Z7332,Z2797,Z2797⟩,Z3471⟩,⟨⟨Z922,Z5175,Z922,Z922⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6234,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R Z2911 u116 116),Z7635,(R Z2911 u116 116),(R Z2911 u116 116)⟩,Z3747⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z4799 u8 8) u22 22) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5439 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2380 u102 102),Z6712,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3194⟩,⟨⟨(R Z640 u5 5),Z4905,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1427 91),(R Z5729 u43 43),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u52 (R u35 Z2604 35) 52),Z6932,(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,Z3304⟩,⟨⟨Z777,Z5042,Z777,Z777⟩,⟨(R u91 Z1598 91),Z5967,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2834,Z7387,Z2834,Z2834⟩,Z3545⟩,⟨⟨(R u91 Z977 91),(R Z5316 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2096 121),Z6302,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2943 121),Z7720,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1036,(R Z5353 u36 36),Z1036,Z1036⟩,⟨(R u44 Z2239 44),Z6371,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4838 u8 8) u72 72),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5483 u22 22) u43 43),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2447 44),Z6779,(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R u47 Z3221 47)⟩,⟨⟨(R u10 Z676 10),Z4948,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1506,(R Z5787 u36 36),Z1506,Z1506⟩,⟨(R u37 Z2703 37),Z6984,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3339⟩,⟨⟨(R Z825 u72 72),(R Z5091 u22 22),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1646,Z6024,Z1646,Z1646⟩,⟨Z2868,Z7442,Z2868,Z2868⟩,Z3644⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4749 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1138,(R Z5382 u43 43),Z1138,Z1138⟩,⟨(R u101 Z2311 101),Z6484,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1357 u74 74),(R Z5506 u22 22),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R Z2486 u108 108) u111 111),Z6821,(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩,Z3269⟩,⟨⟨Z699,Z4987,Z699,Z699⟩,⟨Z1539,(R Z5833 u43 43),Z1539,Z1539⟩,⟨(R (R Z2777 u22 22) u38 38),Z7295,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3415⟩,⟨⟨(R Z905 u22 22),Z5136,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6072,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2893,Z7511,Z2893,Z2893⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4787 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u71 Z1180 71),Z5408,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2358,Z6626,Z2358,Z2358⟩,Z3173⟩,⟨⟨(R u44 Z583 44),(R (R Z4890 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1392 91),Z5647,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2559,Z6873,Z2559,Z2559⟩,Z3285⟩,⟨⟨Z724,(R Z5018 u36 36),Z724,Z724⟩,⟨(R u27 Z1564 27),Z5863,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2804 u102 102),Z7341,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3489⟩,⟨⟨Z927,Z5181,Z927,Z927⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z6248,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u121 Z2931 121),Z7664,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3753⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1228,(R Z5450 u22 22),Z1228,Z1228⟩,⟨(R u47 (R (R Z2403 u39 39) u43 43) 47),Z6719,(R u47 (R (R Z2403 u39 39) u43 43) 47),(R u47 (R (R Z2403 u39 39) u43 43) 47)⟩,Z3198⟩,⟨⟨Z647,Z4910,Z647,Z647⟩,⟨Z1446,Z5737,Z1446,Z1446⟩,⟨(R (R Z2645 u99 99) u116 116),Z6940,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3308⟩,⟨⟨(R Z799 u8 8),Z5048,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1621,Z5974,Z1621,Z1621⟩,⟨Z2841,Z7399,Z2841,Z2841⟩,Z3570⟩,⟨⟨Z989,(R Z5320 u22 22),Z989,Z989⟩,⟨(R u121 Z2109 121),Z6317,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2950 57),Z7806,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4734 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1040 u116 116),Z5366,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u44 (R (R Z2248 u36 36) u43 43) 44),Z6394,(R u44 (R (R Z2248 u36 36) u43 43) 44),(R u44 (R (R Z2248 u36 36) u43 43) 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z455 u74 74),(R (R Z4847 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5489 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2452 44),Z6787,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3241⟩,⟨⟨Z680,(R Z4957 u22 22),Z680,Z680⟩,⟨Z1513,(R Z5793 u43 43),Z1513,Z1513⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6991,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3353⟩,⟨⟨(R Z829 u72 72),(R Z5100 u22 22),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1650,Z6040,Z1650,Z1650⟩,⟨(R u52 Z2872 52),Z7466,(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3651⟩⟩,⟨⟨⟨Z88,(R (R Z4755 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1142 u85 85),(R Z5391 u43 43),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2329,Z6504,Z2329,Z2329⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4869 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1379 91),Z5538,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2523 121),Z6828,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3273⟩,⟨⟨Z706,Z4998,Z706,Z706⟩,⟨Z1543,Z5841,Z1543,Z1543⟩,⟨Z2781,Z7304,Z2781,Z2781⟩,Z3441⟩,⟨⟨Z910,Z5145,Z910,Z910⟩,⟨(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u43 43),Z6080,(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u43 43),(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u43 43)⟩,⟨Z2900,Z7540,Z2900,Z2900⟩,Z3726⟩⟩,⟨⟨⟨Z177,(R (R (R Z4791 u8 8) u43 43) u72 72),Z177,Z177⟩,⟨(R u71 Z1193 71),Z5412,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2365,Z6666,Z2365,Z2365⟩,Z3180⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4895 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1399 27),Z5659,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u98 Z2584 98),Z6917,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3293⟩,⟨⟨Z751,Z5026,Z751,Z751⟩,⟨(R u91 Z1584 91),Z5869,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2811,Z7351,Z2811,Z2811⟩,Z3496⟩,⟨⟨Z932,Z5188,Z932,Z932⟩,⟨Z2054,Z6263,Z2054,Z2054⟩,⟨(R u121 Z2935 121),Z7676,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3795⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z4809 u8 8) u22 22) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1234,(R Z5461 u22 22),Z1234,Z1234⟩,⟨Z2435,Z6728,Z2435,Z2435⟩,Z3202⟩,⟨⟨Z657,Z4916,Z657,Z657⟩,⟨Z1470,Z5749,Z1470,Z1470⟩,⟨(R u52 Z2652 52),Z6947,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3312⟩,⟨⟨(R Z803 u8 8),Z5056,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1628,Z5985,Z1628,Z1628⟩,⟨(R Z2855 u103 103),Z7408,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3589⟩,⟨⟨Z1003,(R Z5324 u22 22),Z1003,Z1003⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6326,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u121 Z2973 121),Z7817,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4740 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5371,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u37 Z2285 37),Z6450,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u52 (R u44 Z3069 44) 52)⟩,⟨⟨(R u10 Z472 10),(R (R Z4853 u8 8) u72 72),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u10 Z1324 10),(R Z5493 u22 22),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2475,Z6794,Z2475,Z2475⟩,(R Z3260 u111 111)⟩,⟨⟨(R u10 Z684 10),(R Z4962 u22 22),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1526 u22 22),(R Z5819 u43 43),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u101 Z2734 101),Z7015,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3372⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5116,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1654,Z6048,Z1654,Z1654⟩,⟨(R u52 Z2876 52),Z7478,(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4761 u8 8) u72 72),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1146 u85 85),Z5399,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2348,Z6526,Z2348,Z2348⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4879 u8 8) u43 43) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1383 91),Z5596,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2537 u97 97),Z6837,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3277⟩,⟨⟨Z713,Z5008,Z713,Z713⟩,⟨Z1548,Z5849,Z1548,Z1548⟩,⟨Z2788,Z7312,Z2788,Z2788⟩,Z3447⟩,⟨⟨Z916,(R Z5167 u43 43),Z916,Z916⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),Z6094,(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨(R Z2907 u116 116),Z7554,(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3742⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4795 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1206,Z5417,Z1206,Z1206⟩,⟨Z2374,Z6702,Z2374,Z2374⟩,Z3186⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4901 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1423 91),Z5721,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2589 u116 116),Z6926,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3300⟩,⟨⟨(R u71 Z758 71),(R Z5033 u43 43),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u91 Z1591 91),Z5954,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2827 u39 39),Z7375,(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3522⟩,⟨⟨(R u27 Z941 27),Z5192,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6282,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2939 121),Z7706,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3813⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R Z4821 u8 8) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1242,(R (R Z5468 u22 22) u36 36),Z1242,Z1242⟩,⟨(R u47 Z2439 47),Z6765,(R u47 Z2439 47),(R u47 Z2439 47)⟩,Z3206⟩,⟨⟨(R Z668 u69 69),Z4920,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1495 u85 85),(R (R Z5763 u36 36) u43 43),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u52 Z2660 52),Z6957,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3316⟩,⟨⟨Z809,Z5077,Z809,Z809⟩,⟨Z1635,Z5998,Z1635,Z1635⟩,⟨Z2859,Z7426,Z2859,Z2859⟩,Z3602⟩,⟨⟨(R u52 Z1008 52),Z5335,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u98 Z2160 98),Z6342,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2977 121),Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33565 ok33565)
