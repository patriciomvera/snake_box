import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s20959 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035937872303685684) (lf 90117) (lf 90117)) (node (lf 9224218816401005428890) (lf 9150612001129799385178) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563847118798886) (lf 8560262117887677497380) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408241)) (node (node (lf 14161191059) (lf 1026930672914726966) (lf 14161191059) (lf 14161191059)) (node (lf 44535120453701) (lf 134701986906148) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007267) (lf 7969930296323065118788) (lf 2007267) (lf 2007267)) (lf 136347495350283)) (node (node (lf 8117414157133615939724) (lf 8412724206189379584058) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 663631) (lf 107763951239176) (lf 663631) (lf 663631)) (lf 9445858999802391134396) (lf 85767678771228)) (node (node (lf 1417261) (lf 9150566955237920948296) (lf 1417261) (lf 1417261)) (node (lf 1126020867820175514) (lf 8560172032700990390284) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3424567) (lf 9150449846254446313516))) (node (node (node (lf 4630585349) (lf 136347495596084) (lf 4630585349) (lf 4630585349)) (node (lf 1581121) (lf 137999446966280) (lf 1581121) (lf 1581121)) (node (lf 860261) (lf 104465954111550) (lf 860261) (lf 860261)) (lf 3187075)) (node (node (lf 10537312389) (lf 136347495596086) (lf 10537312389) (lf 10537312389)) (node (lf 57730333810761) (lf 138001461411902) (lf 57730333810761) (lf 57730333810761)) (lf 958517) (lf 1008916274136809483)) (node (node (lf 12953329821) (lf 8265060184905422045248) (lf 12953329821) (lf 12953329821)) (node (lf 123159329734856) (lf 107756837699592) (lf 123159329734856) (lf 123159329734856)) (lf 3449251) (lf 8486367050803601473564)) (node (node (lf 8707709976289488486564) (lf 8265123241897275113548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510288977) (lf 1071957876316946452) (lf 6510288977) (lf 6510288977)) (lf 3195205) (lf 1035922479141011500))) (node (node (node (lf 221195) (lf 1035953265466703924) (lf 221195) (lf 221195)) (node (lf 4765294659) (lf 1130491476795719692) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098538) (lf 972891880533196880) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 837755296490422283)) (node (node (lf 118757994446996) (lf 1035953265466703926) (lf 118757994446996) (lf 118757994446996)) (node (lf 99740291179273090748661770) (lf 16443179078) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13872496543863466164312) (lf 119852807929867)) (node (node (lf 1351717) (lf 8265123235300205346880) (lf 1351717) (lf 1351717)) (node (lf 12544308436063486623812) (lf 792714907673067532) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3227927) (lf 8412724189696705167388)) (node (node (lf 12886352044) (lf 1008926169741606996) (lf 12886352044) (lf 12886352044)) (node (lf 7181475939) (lf 7969930271034297679894) (lf 7181475939) (lf 7181475939)) (lf 3424597) (lf 105557411676212))) (node (node (node (lf 918828892453707908) (lf 1116994970222805046) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 125907840311491) (lf 1130514567211335702) (lf 125907840311491) (lf 125907840311491)) (node (lf 202317522337872) (lf 130854232637510) (lf 202317522337872) (lf 202317522337872)) (lf 94565113888779)) (node (node (lf 1286173) (lf 8265042167208377647162) (lf 1286173) (lf 1286173)) (node (lf 114912724082829) (lf 134705744511046) (lf 114912724082829) (lf 114912724082829)) (lf 2056379) (lf 136347495776267)) (node (node (lf 15436406946) (lf 918844282260521032) (lf 15436406946) (lf 15436406946)) (node (lf 53332287332425) (lf 7674539165976971395084) (lf 53332287332425) (lf 53332287332425)) (lf 3457321) (lf 918828887084285996)) (node (node (lf 11437512784544503578662) (lf 1035947767908483158) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 128108474425541) (lf 8560145022098342395936) (lf 128108474425541) (lf 128108474425541)) (lf 3391845) (lf 900825483422728244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981896874993221684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12685107357) (lf 1026943867457142880) (lf 12685107357) (lf 12685107357)) (node (lf 1108016365787996386) (lf 1044931881714122790) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3506545)) (node (node (lf 12013756563) (lf 981896874993221686) (lf 12013756563) (lf 12013756563)) (node (lf 48933703852103) (lf 138000521805862) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023651) (lf 1044953867785797702) (lf 2023651) (lf 2023651)) (lf 102260353220619)) (node (node (lf 2080595991) (lf 9150611983537613340730) (lf 2080595991) (lf 2080595991)) (node (lf 647239) (lf 127555160834056) (lf 647239) (lf 647239)) (lf 210014640652350) (lf 85769020948508)) (node (node (lf 164929764409356) (lf 9150593976835685220424) (lf 164929764409356) (lf 164929764409356)) (node (lf 14832853149) (lf 7231799298206673846292) (lf 14832853149) (lf 14832853149)) (lf 3473723) (lf 9150485875051465343020))) (node (node (node (lf 10000375941) (lf 126450683002932) (lf 10000375941) (lf 10000375941)) (node (lf 106115691389105) (lf 16845832200) (lf 106115691389105) (lf 106115691389105)) (node (lf 860233) (lf 118759605272664) (lf 860233) (lf 860233)) (lf 3416479)) (node (node (lf 10256777031044682629126) (lf 126450683002934) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 99135754527527676485877768) (lf 16845766726) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 991351) (lf 1008918473160097803)) (node (node (lf 123158188531868) (lf 981890277923520576) (lf 123158188531868) (lf 123158188531868)) (node (lf 1728595) (lf 114354578571272) (lf 1728595) (lf 1728595)) (lf 3211529) (lf 9150485866255372320796)) (node (node (lf 8707709976289488437388) (lf 8486511192379956658252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1585320401054597152) (lf 7969930269934786052116) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211591) (lf 8486484153190006341676))) (node (node (node (lf 42334217707533) (lf 1117019159478976564) (lf 42334217707533) (lf 42334217707533)) (node (lf 14161584323) (lf 1130507969470382092) (lf 14161584323) (lf 14161584323)) (node (lf 15906676909) (lf 1071975470382039128) (lf 15906676909) (lf 15906676909)) (lf 981870486713761803)) (node (node (lf 118759605141652) (lf 1117019159478976566) (lf 118759605141652) (lf 118759605141652)) (node (lf 119860459299010) (lf 138004682702958) (lf 119860459299010) (lf 119860459299010)) (lf 141303956300009) (lf 136347495612427)) (node (node (lf 6778429477) (lf 8412724209487914467392) (lf 6778429477) (lf 6778429477)) (node (lf 12544308436063486509076) (lf 666609715362562060) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3277083) (lf 1026906484061798428)) (node (node (lf 3557187619) (lf 1026943867054456916) (lf 3557187619) (lf 3557187619)) (node (lf 15504023779) (lf 7674611231267590848538) (lf 15504023779) (lf 15504023779)) (lf 3359067) (lf 5771804724))) (node (node (node (lf 2214731789) (lf 105558888153142) (lf 2214731789) (lf 2214731789)) (node (lf 125907840311429) (lf 1130493676758532122) (lf 125907840311429) (lf 125907840311429)) (node (lf 974965) (lf 1071975470918910040) (lf 974965) (lf 974965)) (lf 105557411659787)) (node (node (lf 18143888187405) (lf 1008908577555513402) (lf 18143888187405) (lf 18143888187405)) (node (lf 121510062301381) (lf 1071984262515638376) (lf 121510062301381) (lf 121510062301381)) (lf 2056413) (lf 8412490002516081475612)) (node (node (lf 7046733833) (lf 1008916274136907848) (lf 7046733833) (lf 7046733833)) (node (lf 136904298930377) (lf 7674566187574735667212) (lf 136904298930377) (lf 136904298930377)) (lf 3375405) (lf 1035922479140749356)) (node (node (lf 16644571321) (lf 1035951066443415638) (lf 16644571321) (lf 16644571321)) (node (lf 9003074085041039229124) (lf 828753601907441700) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3539301) (lf 981890277923356724)))) (node (node (node (node (lf 1335443) (lf 112157300195380) (lf 1335443) (lf 1335443)) (node (lf 1564735) (lf 1117015860944126048) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 1044936279760633894) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 29139004465171) (lf 112157300195382) (lf 29139004465171) (lf 29139004465171)) (node (lf 48933166964745) (lf 138000521838634) (lf 48933166964745) (lf 48933166964745)) (lf 1859795) (lf 1116994970222805003)) (node (node (lf 253975) (lf 900825484362317888) (lf 253975) (lf 253975)) (node (lf 5436465229) (lf 114361557975048) (lf 5436465229) (lf 5436465229)) (lf 141303889002688) (lf 8264979100320919928860)) (node (node (lf 97318390292621) (lf 1117002666804592712) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510305367) (lf 7674566191972782178324) (lf 6510305367) (lf 6510305367)) (lf 3375425) (lf 981879282807242796))) (node (node (node (lf 13221666949) (lf 1026940568519524404) (lf 13221666949) (lf 13221666949)) (node (lf 141300197695665) (lf 16844898312) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835899593) (lf 936853187909517374) (lf 136904835899593) (lf 136904835899593)) (lf 3539325)) (node (node (lf 12416376981) (lf 1026940568519524406) (lf 12416376981) (lf 12416376981)) (node (lf 118761216090308) (lf 138002669371472) (lf 118761216090308) (lf 118761216090308)) (lf 974951) (lf 5772050443)) (node (node (lf 2886000675) (lf 105560230494272) (lf 2886000675) (lf 2886000675)) (node (lf 5704933395) (lf 1044949469739221000) (lf 5704933395) (lf 5704933395)) (lf 3244301) (lf 1008892084881113116)) (node (node (lf 1958065) (lf 1035940071595622476) (lf 1958065) (lf 1958065)) (node (lf 1153045214430691536) (lf 96767090147350) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3424585) (lf 8486511174787770613804))) (node (node (node (lf 95118293049477) (lf 918836583665713206) (lf 95118293049477) (lf 95118293049477)) (node (lf 1613893) (lf 1130491477332590612) (lf 1613893) (lf 1613893)) (node (lf 7449960551) (lf 972881985465417790) (lf 7449960551) (lf 7449960551)) (lf 1116978477548142599)) (node (node (lf 102814874558611) (lf 864793388674187322) (lf 102814874558611) (lf 102814874558611)) (node (lf 44535388921869) (lf 1130517868430622782) (lf 44535388921869) (lf 44535388921869)) (lf 141303956185273) (lf 1117012562409111559)) (node (node (lf 125905692565637) (lf 1026926275271098432) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839052823) (lf 8559955859918876213260) (lf 5839052823) (lf 5839052823)) (lf 3522845) (lf 864785690750517292)) (node (node (lf 12550824083) (lf 1035953265466703956) (lf 12550824083) (lf 12550824083)) (node (lf 15504007331) (lf 8560027928508030550048) (lf 15504007331) (lf 15504007331)) (lf 3490139) (lf 126450682740788))) (node (node (node (lf 1204243) (lf 1035933474257109046) (lf 1204243) (lf 1204243)) (node (lf 1026932878448541828) (lf 138001058578458) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 974931) (lf 972881979022819390) (lf 974931) (lf 974931)) (lf 7113965579)) (node (node (lf 88521223397517) (lf 1008908577555529786) (lf 88521223397517) (lf 88521223397517)) (node (lf 130305886822541) (lf 101165136265224) (lf 130305886822541) (lf 130305886822541)) (lf 2105565) (lf 85765531271196)) (node (node (lf 58827831877675) (lf 1117002666804412488) (lf 58827831877675) (lf 58827831877675)) (node (lf 136354476007624) (lf 7453250294686092181516) (lf 136354476007624) (lf 136354476007624)) (lf 3375413) (lf 9150422824656682041388)) (node (node (lf 1414164371814629402) (lf 1117018059967332438) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9003074085041038983332) (lf 855785095276511268) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359083) (lf 105560230330420)))) (node (node (node (node (lf 1089541) (lf 123151745450036) (lf 1089541) (lf 1089541)) (node (lf 4362592287) (lf 1117019159479009382) (lf 4362592287) (lf 4362592287)) (node (lf 7047274569) (lf 8781587019075087368230) (lf 7047274569) (lf 7047274569)) (lf 3449251)) (node (node (lf 46732801122309) (lf 123151745450038) (lf 46732801122309) (lf 46732801122309)) (node (lf 44535120437257) (lf 1130534359763107882) (lf 44535120437257) (lf 44535120437257)) (lf 2007157) (lf 981890277923356683)) (node (node (lf 53330676293661) (lf 9150485886046581620800) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436448785) (lf 882809985133166600) (lf 5436448785) (lf 5436448785)) (lf 3252619) (lf 864776896133988380)) (node (node (lf 97318390243469) (lf 981896874993303628) (lf 97318390243469) (lf 97318390243469)) (node (lf 745559) (lf 855785094202769428) (lf 745559) (lf 745559)) (lf 3506497) (lf 1116987273641623596))) (node (node (node (lf 319495) (lf 1026943867054456884) (lf 319495) (lf 319495)) (node (lf 9445602264933595480224) (lf 138004682096648) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136355080077512) (lf 972885283463430212) (lf 136355080077512) (lf 136355080077512)) (lf 3441023)) (node (node (lf 14563942549) (lf 1026943867054456886) (lf 14563942549) (lf 14563942549)) (node (lf 1044953874766045380) (lf 130853695823982) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 7986667575) (lf 125351037141003)) (node (node (lf 12013838499) (lf 1026926274868330560) (lf 12013838499) (lf 12013838499)) (node (lf 14698569923) (lf 5903624713299868942348) (lf 14698569923) (lf 14698569923)) (lf 3260687) (lf 1116978477548617756)) (node (node (lf 1564839) (lf 125351037157460) (lf 1564839) (lf 1564839)) (node (lf 1153045214162190496) (lf 936849887629803542) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3490125) (lf 9150611975841031946284))) (node (node (node (lf 94568470126724) (lf 1008908577555300406) (lf 94568470126724) (lf 94568470126724)) (node (lf 55531042086981) (lf 1130496975025029142) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958118) (lf 972885284000301124) (lf 1958118) (lf 1958118)) (lf 864785690750451723)) (node (node (lf 102265051635858) (lf 8486367067296275890234) (lf 102265051635858) (lf 102265051635858)) (node (lf 1495237412451287052) (lf 1103509465208782916) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 9445854497302812229816) (lf 1117015860944044043)) (node (node (lf 125355869642884) (lf 1116998268758081600) (lf 125355869642884) (lf 125355869642884)) (node (lf 66526426882133) (lf 6051225687487578062860) (lf 66526426882133) (lf 66526426882133)) (lf 3227943) (lf 1116987273641361452)) (node (node (lf 1387172460461703188) (lf 1117019159478976596) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 13134604255219359170596) (lf 936845490254381088) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3408225) (lf 900822184887795764))) (node (node (node (lf 5570256915) (lf 109956800512054) (lf 5570256915) (lf 5570256915)) (node (lf 98531217785703672605851654) (lf 1130534358689366042) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 679987) (lf 8781695118660283990078) (lf 679987) (lf 679987)) (lf 112155286749191)) (node (node (lf 103914386137229) (lf 1116994970223034426) (lf 103914386137229) (lf 103914386137229)) (node (lf 8707854107422429315212) (lf 96768163627016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007229) (lf 1116978477548339228)) (node (node (lf 12550774955) (lf 109958277021768) (lf 12550774955) (lf 12550774955)) (node (lf 1558295504352788506) (lf 936849886958714892) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506485) (lf 8043645201829859950636)) (node (node (lf 102816351084699) (lf 8486511200076538052698) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731273252903) (lf 1044936279626416164) (lf 57731273252903) (lf 57731273252903)) (lf 3506539) (lf 109956934729780))))) (node (node (node (node (node (lf 155653) (lf 109958276907060) (lf 155653) (lf 155653)) (node (lf 9224227823600260169882) (lf 1035947768177016922) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118569510) (lf 101166882275366) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3441009)) (node (node (lf 10403111059) (lf 1035937872303685686) (lf 10403111059) (lf 10403111059)) (node (lf 48933166964805) (lf 1130534359360454692) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007251) (lf 8560226106682844512324) (lf 2007251) (lf 2007251)) (lf 864793387331960843)) (node (node (lf 8117414155484147122316) (lf 8486511182484352008250) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5302214727) (lf 11811733512) (lf 5302214727) (lf 5302214727)) (lf 974959) (lf 981870486713974812)) (node (node (lf 24741897609229) (lf 8412724213885960978504) (lf 24741897609229) (lf 24741897609229)) (node (lf 9224362949183415074970) (lf 909804095509413900) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359035) (lf 900814489246040108))) (node (node (node (lf 1409392645) (lf 119852807929908) (lf 1409392645) (lf 1409392645)) (node (lf 21475369022) (lf 16443113480) (lf 21475369022) (lf 21475369022)) (node (lf 8121032805) (lf 107764488994884) (lf 8121032805) (lf 8121032805)) (lf 3219847)) (node (node (lf 85771907383428) (lf 119852807929910) (lf 85771907383428) (lf 85771907383428)) (node (lf 48933703852041) (lf 134703329181764) (lf 48933703852041) (lf 48933703852041)) (lf 2040053) (lf 1026930672914726923)) (node (node (lf 15100813469) (lf 8412634137495366893632) (lf 15100813469) (lf 15100813469)) (node (lf 14027423944) (lf 936856480001851400) (lf 14027423944) (lf 14027423944)) (lf 3482023) (lf 9150449837458353291292)) (node (node (lf 8707655931444491223180) (lf 981896876067078220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510288929) (lf 7674701299961603538964) (lf 6510288929) (lf 6510288929)) (lf 3227973) (lf 94565114232876))) (node (node (node (lf 352267) (lf 125351439925300) (lf 352267) (lf 352267)) (node (lf 5033730115) (lf 1130496974353940492) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545428901930) (lf 1044949474571255888) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 918820090991050763)) (node (node (lf 972878685320429716) (lf 125351439925302) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 120410282221763) (lf 134704134553680) (lf 120410282221763) (lf 120410282221763)) (lf 1693419988264583272) (lf 123151745466379)) (node (node (lf 29140078338083) (lf 8486484164185122619456) (lf 29140078338083) (lf 29140078338083)) (node (lf 12544308436063486623764) (lf 828743704692031500) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3277079) (lf 8486511165991677591580)) (node (node (lf 1466419) (lf 1035947767908483156) (lf 1466419) (lf 1466419)) (node (lf 7181492323) (lf 6051252716781923729434) (lf 7181492323) (lf 7181492323)) (lf 3473749) (lf 109955995058228))) (node (node (node (lf 253969) (lf 900825483422728246) (lf 253969) (lf 253969)) (node (lf 125907840344261) (lf 1103500666028621846) (lf 125907840344261) (lf 125907840344261)) (node (lf 24696963152) (lf 972891881070067792) (lf 24696963152) (lf 24696963152)) (lf 1116987273641295883)) (node (node (lf 18143888236565) (lf 8486403096093294919738) (lf 18143888236565) (lf 18143888236565)) (node (lf 121509793849541) (lf 138004682096710) (lf 121509793849541) (lf 121509793849541)) (lf 3113076) (lf 774704901304713244)) (node (node (lf 2617548809) (lf 9150503904843137646664) (lf 2617548809) (lf 2617548809)) (node (lf 66526963769429) (lf 8781343810401557757964) (lf 66526963769429) (lf 66526963769429)) (lf 3195179) (lf 94563637575724)) (node (node (lf 11437512784544503578646) (lf 119853881704534) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 128108474425509) (lf 8560172043696106668064) (lf 128108474425509) (lf 128108474425509)) (lf 3424613) (lf 918839882200645684)))) (node (node (node (node (lf 1204357) (lf 1008918473160097844) (lf 1204357) (lf 1204357)) (node (lf 12953559213) (lf 9150612004428334268512) (lf 12953559213) (lf 12953559213)) (node (lf 9076870068535266394278) (lf 855785095410728998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539313)) (node (node (lf 14161240211) (lf 1008918473160097846) (lf 14161240211) (lf 14161240211)) (node (lf 57729796874311) (lf 1130507971215212582) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023635) (lf 8560262142076933308496) (lf 2023635) (lf 2023635)) (lf 981886979388424203)) (node (node (lf 4228112411) (lf 9150620990736868098106) (lf 4228112411) (lf 4228112411)) (node (lf 7449731143) (lf 104465953177608) (lf 7449731143) (lf 7449731143)) (lf 17249018081) (lf 1116978477548355612)) (node (node (lf 1351104630041640972) (lf 9150611991234194735176) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15101305037) (lf 6051225691885624573972) (lf 15101305037) (lf 15101305037)) (lf 3506491) (lf 8265060173910305767468))) (node (node (node (lf 11074117765) (lf 7114244148) (lf 11074117765) (lf 11074117765)) (node (lf 141300197744825) (lf 138001460477960) (lf 141300197744825) (lf 141300197744825)) (node (lf 136904835916005) (lf 127555698294888) (lf 136904835916005) (lf 136904835916005)) (lf 3441021)) (node (node (lf 10256777044239291965446) (lf 7114244150) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 128107132035269) (lf 134703731834954) (lf 128107132035269) (lf 128107132035269)) (lf 8121147495) (lf 112157300195339)) (node (node (lf 1335331) (lf 1008911876090396736) (lf 1335331) (lf 1335331)) (node (lf 5839167571) (lf 118753161953288) (lf 5839167571) (lf 5839167571)) (lf 3227913) (lf 9150503880653881835548)) (node (node (lf 1450155) (lf 1008918473831350348) (lf 1450155) (lf 1450155)) (node (lf 123709890896033) (lf 7674566193072293806102) (lf 123709890896033) (lf 123709890896033)) (lf 3227975) (lf 981879283881033772))) (node (node (node (lf 42334217805837) (lf 136347495776308) (lf 42334217805837) (lf 42334217805837)) (node (lf 15235326147) (lf 1044912087216488460) (lf 15235326147) (lf 15235326147)) (node (lf 15906480301) (lf 1071984266475061352) (lf 15906480301) (lf 15906480301)) (lf 1008892084880637963)) (node (node (lf 1269787) (lf 136347495776310) (lf 1269787) (lf 1269787)) (node (lf 14631395522) (lf 1130511271360757822) (lf 14631395522) (lf 14631395522)) (lf 141303956299993) (lf 1008926169741606923)) (node (node (lf 29140078338053) (lf 8486511185782886891584) (lf 29140078338053) (lf 29140078338053)) (node (lf 5973401671) (lf 7453151215494289850380) (lf 5973401671) (lf 5973401671)) (lf 3440925) (lf 9150611967044938924060)) (node (node (lf 3557187603) (lf 1035951066443415636) (lf 3557187603) (lf 3557187603)) (node (lf 15369789635) (lf 936845489851727898) (lf 15369789635) (lf 15369789635)) (lf 3391835) (lf 119852807667764))) (node (node (node (lf 5435957261) (lf 981890277923356726) (lf 5435957261) (lf 5435957261)) (node (lf 1026932878649893058) (lf 1130494776270176282) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 958563) (lf 1071984267011932264) (lf 958563) (lf 958563)) (lf 5771788299)) (node (node (lf 1279039888305635340) (lf 102261695610938) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 130306155323589) (lf 1103512766159634536) (lf 130306155323589) (lf 130306155323589)) (lf 2056381) (lf 8486276978811053899804)) (node (node (lf 162734700544036) (lf 1026930672914825288) (lf 162734700544036) (lf 162734700544036)) (node (lf 15101272265) (lf 7969714092754625363980) (lf 15101272265) (lf 15101272265)) (lf 3391789) (lf 1116987273641377836)) (node (node (lf 1531963) (lf 123152416637014) (lf 1531963) (lf 1531963)) (node (lf 9003074085041039229092) (lf 101166882258980) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359079) (lf 1008911876090232884)))) (node (node (node (node (lf 1597587) (lf 1117004865827602484) (lf 1597587) (lf 1597587)) (node (lf 35738356244535) (lf 1035953265735155812) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047274597) (lf 1071957877524906022) (lf 7047274597) (lf 7047274597)) (lf 3375481)) (node (node (lf 46732801122323) (lf 1117004865827602486) (lf 46732801122323) (lf 46732801122323)) (node (lf 57729259986953) (lf 1130507971483648042) (lf 57729259986953) (lf 57729259986953)) (lf 1859763) (lf 918839882200645643)) (node (node (lf 516127) (lf 8265042170506912530496) (lf 516127) (lf 516127)) (node (lf 53331750395977) (lf 118759604551688) (lf 53331750395977) (lf 53331750395977)) (lf 3162371) (lf 837755299711893532)) (node (node (lf 95119232770189) (lf 1008918473160163404) (lf 95119232770189) (lf 95119232770189)) (node (lf 794715) (lf 792724803814735892) (lf 794715) (lf 794715)) (lf 3408193) (lf 1008900880974118956))) (node (node (node (lf 13221798021) (lf 1035947767908483124) (lf 13221798021) (lf 13221798021)) (node (lf 7121298999747529801888) (lf 138003205521416) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136355080093924) (lf 972881984928546878) (lf 136355080093924) (lf 136355080093924)) (lf 3359103)) (node (node (lf 14563860629) (lf 1035947767908483126) (lf 14563860629) (lf 14563860629)) (node (lf 127557309112516) (lf 138003206242392) (lf 127557309112516) (lf 127557309112516)) (lf 974935) (lf 119852807913483)) (node (node (lf 3422871587) (lf 1116998268757901376) (lf 3422871587) (lf 3422871587)) (node (lf 6107619411) (lf 1044953867785797640) (lf 6107619411) (lf 6107619411)) (lf 3162383) (lf 1026906483659030556)) (node (node (lf 1400999) (lf 1117004865827848268) (lf 1400999) (lf 1400999)) (node (lf 1013430876934635680) (lf 972874286602321942) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195211) (lf 1008900881645305900))) (node (node (node (lf 112710479093893) (lf 102260219002934) (lf 112710479093893) (lf 112710479093893)) (node (lf 46734412161093) (lf 134701986775060) (lf 46734412161093) (lf 46734412161093)) (node (lf 909419) (lf 1071961177267748926) (lf 909419) (lf 909419)) (lf 1116978477548142603)) (node (node (lf 120407060603027) (lf 864793388808405050) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535388872717) (lf 1044939575007182910) (lf 44535388872717) (lf 44535388872717)) (lf 136904835801273) (lf 1117012562409111563)) (node (node (lf 94569074278532) (lf 9150611986836148224064) (lf 94569074278532) (lf 94569074278532)) (node (lf 1777753) (lf 8781316788803793485836) (lf 1777753) (lf 1777753)) (lf 3178785) (lf 900814488306352172)) (node (node (lf 102266595197074) (lf 125351439925332) (lf 102266595197074) (lf 102266595197074)) (node (lf 1876069) (lf 792724804620042272) (lf 1876069) (lf 1876069)) (lf 3539291) (lf 7113982004))) (node (node (node (lf 1812111379) (lf 105560230330422) (lf 1812111379) (lf 1812111379)) (node (lf 1026932878649892996) (lf 1130507970409906202) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 974899) (lf 7969930293024530235454) (lf 974899) (lf 974899)) (lf 136347495333899)) (node (node (lf 86322065875085) (lf 1026922976333447226) (lf 86322065875085) (lf 86322065875085)) (node (lf 8707854109071898132676) (lf 96767760924680) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2105533) (lf 900805692213329948)) (node (node (lf 10994520700901422022666) (lf 1008916274136924232) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1794139) (lf 8781415867995595816972) (lf 1794139) (lf 1794139)) (lf 3391797) (lf 7379562415175108132908)) (node (node (lf 1414164371814563866) (lf 126450951569494) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1892455) (lf 101166076182564) (lf 1892455) (lf 1892455)) (lf 3391851) (lf 1116998268757737524)))) (node (node (node (node (lf 872488965) (lf 125351037141044) (lf 872488965) (lf 872488965)) (node (lf 4228341815) (lf 138001460928574) (lf 4228341815) (lf 4228341815)) (node (lf 860263) (lf 8781695105466144456742) (lf 860263) (lf 860263)) (lf 3473785)) (node (node (lf 10182981046450943836164) (lf 125351037141046) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 57730333745221) (lf 12349472885) (lf 57730333745221) (lf 57730333745221)) (lf 991349) (lf 1008911876090232843)) (node (node (lf 10625756950164884652048) (lf 918839882737614912) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6510223433) (lf 104458302767112) (lf 6510223433) (lf 6510223433)) (lf 3260675) (lf 8043645193033766928412)) (node (node (lf 130304007577765) (lf 1008918473160179788) (lf 130304007577765) (lf 130304007577765)) (node (lf 712783) (lf 101165002440724) (lf 712783) (lf 712783)) (lf 3522881) (lf 981879282807259180))) (node (node (node (lf 581639) (lf 1035951066443415604) (lf 581639) (lf 581639)) (node (lf 9445602264933327044768) (lf 1103463281961631756) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61030076801099) (lf 1044942877501489220) (lf 61030076801099) (lf 61030076801099)) (lf 3473791)) (node (node (lf 14564139157) (lf 1035951066443415606) (lf 14564139157) (lf 14564139157)) (node (lf 1663051) (lf 138004682637422) (lf 1663051) (lf 1663051)) (lf 16712130791) (lf 126450682986507)) (node (node (lf 11476983971) (lf 1035933474257289280) (lf 11476983971) (lf 11476983971)) (node (lf 14698569875) (lf 6051198665889813790732) (lf 14698569875) (lf 14698569875)) (lf 3293455) (lf 8265123215508996046876)) (node (node (lf 1958055) (lf 126450683002964) (lf 1958055) (lf 1958055)) (node (lf 9445746396616225063072) (lf 1071957876451164182) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3178833) (lf 9150620983040286703660))) (node (node (node (lf 112160656171140) (lf 1026922976333217846) (lf 112160656171140) (lf 112160656171140)) (node (lf 97926681079912863791333380) (lf 134701986791446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944145) (lf 114361557975110) (lf 7449944145) (lf 7449944145)) (lf 94563771711499)) (node (node (lf 119857237680274) (lf 9150449853951027707962) (lf 119857237680274) (lf 119857237680274)) (node (lf 1495239061920055308) (lf 1130531062973005892) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 9187586568371679461560) (lf 125351439925259)) (node (node (lf 1368103) (lf 8043699260418551283784) (lf 1368103) (lf 1368103)) (node (lf 53332287348809) (lf 6272586616372495335436) (lf 53332287348809) (lf 53332287348809)) (lf 3260711) (lf 837764092583657516)) (node (node (lf 11363716796102272647188) (lf 136347495776340) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 107598678058756990325784612) (lf 1044931881311469600) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490145) (lf 1008908577555300404))) (node (node (node (lf 10134659219) (lf 109956934729782) (lf 10134659219) (lf 10134659219)) (node (lf 98531217821735768226848774) (lf 1130496975696117792) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13651122103079349665842) (lf 936856480001867844) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 112155286749195)) (node (node (lf 6936696433977169445004) (lf 8486484160886587736122) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8707854109071898083468) (lf 101166210138120) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941725) (lf 837755296490635292)) (node (node (lf 102815948431523) (lf 1117002666804428872) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410684874907) (lf 1071957875780075532) (lf 120410684874907) (lf 120410684874907)) (lf 3522869) (lf 8265006130714777223212)) (node (node (lf 9224227824150620029098) (lf 1008926170412744794) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 56631493189671) (lf 1071957877390688292) (lf 56631493189671) (lf 56631493189671)) (lf 3539307) (lf 981894675969933364))))) (node (node (node (node (node (lf 155659) (lf 1117002666804314164) (lf 155659) (lf 155659)) (node (lf 12953559227) (lf 9150621008329054142554) (lf 12953559227) (lf 12953559227)) (node (lf 128108608643239) (lf 882802295128490022) (lf 128108608643239) (lf 128108608643239)) (lf 3457393)) (node (node (lf 12013723795) (lf 109958276907062) (lf 12013723795) (lf 12013723795)) (node (lf 57729259987013) (lf 1130496976098770982) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007219) (lf 8560262135479863541828) (lf 2007219) (lf 2007219)) (lf 918836583665713163)) (node (node (lf 8117414157133615890572) (lf 1008908578226700346) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 647243) (lf 114361021104136) (lf 647243) (lf 647243)) (lf 974911) (lf 1008892084880850972)) (node (node (lf 1351104630041640972) (lf 8486511190180933402696) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15101305051) (lf 8781559983183671934988) (lf 15101305051) (lf 15101305051)) (lf 3391803) (lf 8486403088396713525292))) (node (node (node (lf 4630618117) (lf 123151745466420) (lf 4630618117) (lf 4630618117)) (node (lf 175926223028256) (lf 16845766664) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121032777) (lf 12349472838) (lf 8121032777) (lf 8121032777)) (lf 3375485)) (node (node (lf 1237015) (lf 123151745466422) (lf 1237015) (lf 1237015)) (node (lf 57729796874249) (lf 138001864065092) (lf 57729796874249) (lf 57729796874249)) (lf 2007269) (lf 112155958018059)) (node (node (lf 123708011454621) (lf 8486421113790339317824) (lf 123708011454621) (lf 123708011454621)) (node (lf 15034097868) (lf 972885277557686280) (lf 15034097868) (lf 15034097868)) (lf 3383707) (lf 8412616103305648078876)) (node (node (lf 8707709976289488486540) (lf 9150566957436944203852) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223393) (lf 882786895523250196) (lf 6510223393) (lf 6510223393)) (lf 3342661) (lf 1116987273641639980))) (node (node (node (lf 614411) (lf 1117018059967332404) (lf 614411) (lf 614411)) (node (lf 5033746499) (lf 134701986709516) (lf 5033746499) (lf 5033746499)) (node (lf 1630361895557480490) (lf 1071971072335528016) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85767544340491)) (node (node (lf 118759605059732) (lf 1117018059967332406) (lf 118759605059732) (lf 118759605059732)) (node (lf 13691871426) (lf 134705745166440) (lf 13691871426) (lf 13691871426)) (lf 1693419988264583256) (lf 126450683002891)) (node (node (lf 3557138469) (lf 981890278997311552) (lf 3557138469) (lf 3557138469)) (node (lf 102762974708232082422267924) (lf 7010429357724455305228) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3195163) (lf 1008892085552283676)) (node (node (lf 3691421747) (lf 119853881704532) (lf 3691421747) (lf 3691421747)) (node (lf 7181459523) (lf 7674566195271317061658) (lf 7181459523) (lf 7181459523)) (lf 3490133) (lf 112155286749236))) (node (node (node (lf 9961593097067841011718) (lf 918839882200645686) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 112713432342661) (lf 1130534358420930582) (lf 112713432342661) (lf 112713432342661)) (node (lf 202317522337872) (lf 1044949475108126800) (lf 202317522337872) (lf 202317522337872)) (lf 3624304651)) (node (node (lf 18143888236557) (lf 9150485882748046737466) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713566560397) (lf 1130534361910591562) (lf 112713566560397) (lf 112713566560397)) (lf 2105595) (lf 774704901438930972)) (node (node (lf 7046750245) (lf 109956934828104) (lf 7046750245) (lf 7046750245)) (node (lf 66526426865737) (lf 6051252709085342334988) (lf 66526426865737) (lf 66526426865737)) (lf 3244331) (lf 981879282806997036)) (node (node (lf 11437512780695877238806) (lf 1117012562409111638) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 125909316706469) (lf 7969930276531855818784) (lf 125909316706469) (lf 125909316706469)) (lf 3457381) (lf 105558753935412)))) (node (node (node (node (lf 1335429) (lf 1026932871938015284) (lf 1335429) (lf 1335429)) (node (lf 12953559197) (lf 1035951066711900256) (lf 12953559197) (lf 12953559197)) (node (lf 1108013067185963174) (lf 101166210400294) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3359091)) (node (node (lf 7748434236364146507923) (lf 1026932871938015286) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 44535120453641) (lf 1130514568285077542) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023603) (lf 8781623070961850581072) (lf 2023603) (lf 2023603)) (lf 102261695397899)) (node (node (lf 253979) (lf 1116994970223198266) (lf 253979) (lf 253979)) (node (lf 909391) (lf 107764488110088) (lf 909391) (lf 909391)) (lf 17249018049) (lf 7084387479601361141788)) (node (node (lf 164929764360204) (lf 1035937872572366920) (lf 164929764360204) (lf 164929764360204)) (node (lf 15101304989) (lf 7674539170375017906196) (lf 15101304989) (lf 15101304989)) (lf 3522875) (lf 9150503889449974857772))) (node (node (node (lf 13221601413) (lf 136347495612468) (lf 13221601413) (lf 13221601413)) (node (lf 106115557171377) (lf 134703328296968) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608659657) (lf 130854233178222) (lf 128108608659657) (lf 128108608659657)) (lf 3473789)) (node (node (lf 84023517546408279781031942) (lf 136347495612470) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 128107668971721) (lf 138002266718282) (lf 128107668971721) (lf 128107668971721)) (lf 8121147479) (lf 1117004865827602439)) (node (node (lf 2617548835) (lf 1026926274868314176) (lf 2617548835) (lf 2617548835)) (node (lf 6107603027) (lf 127550328717320) (lf 6107603027) (lf 6107603027)) (lf 3326217) (lf 85769021194268)) (node (node (lf 1450151) (lf 9150593979034708475980) (lf 1450151) (lf 1450151)) (node (lf 123709622460577) (lf 7969714098252183502870) (lf 123709622460577) (lf 123709622460577)) (lf 3260743) (lf 9150566939844758159404))) (node (node (node (lf 80999653353768227677749252) (lf 864793387331960886) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 14161633475) (lf 1130534357749841932) (lf 14161633475) (lf 14161633475)) (node (lf 130307430383788) (lf 104465953243198) (lf 130307430383788) (lf 130307430383788)) (lf 1026906483658555403)) (node (node (lf 85231410240267290920763402) (lf 7379562422871689527354) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1679437) (lf 138001460543550) (lf 1679437) (lf 1679437)) (lf 136905775456473) (lf 1026940568519524363)) (node (node (lf 55528894341157) (lf 1008911876761583680) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973401623) (lf 7674512144379207122956) (lf 5973401623) (lf 5973401623)) (lf 3473693) (lf 9150620974244193681436)) (node (node (lf 3959873587) (lf 123152416637012) (lf 3959873587) (lf 3959873587)) (node (lf 15369789603) (lf 936849887898239002) (lf 15369789603) (lf 15369789603)) (lf 3440987) (lf 123151745204276))) (node (node (node (lf 2214731785) (lf 1008911876090232886) (lf 2214731785) (lf 2214731785)) (node (lf 918844288368394372) (lf 1130496975293464602) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 958547) (lf 882809985267433534) (lf 958547) (lf 958547)) (lf 119852807651339)) (node (node (lf 1279038238836817932) (lf 1116994970223018042) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 114912724033677) (lf 666609712007053320) (lf 114912724033677) (lf 114912724033677)) (lf 2105589) (lf 774704904928591900)) (node (node (lf 162734700527624) (lf 1035937872303784008) (lf 162734700527624) (lf 162734700527624)) (node (lf 16711950553) (lf 7010528436916257636364) (lf 16711950553) (lf 16711950553)) (lf 3457325) (lf 7084387488397454164012)) (node (node (lf 34638576050203) (lf 1117015860944044118) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003056068993060733092) (lf 855780697230000164) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408231) (lf 1026926274868150324)))) (node (node (node (node (lf 1597603) (lf 5772050484) (lf 1597603) (lf 1597603)) (node (lf 4362592315) (lf 9150621013826612281444) (lf 4362592315) (lf 4362592315)) (node (lf 7047274597) (lf 7674701309857208188966) (lf 7047274597) (lf 7047274597)) (lf 3408249)) (node (node (lf 46731190509573) (lf 5772050486) (lf 46731190509573) (lf 46731190509573)) (node (lf 48933703852101) (lf 138000118366250) (lf 48933703852101) (lf 48933703852101)) (lf 1728691) (lf 105558888153095)) (node (node (lf 1318945) (lf 8486403099391829803072) (lf 1318945) (lf 1318945)) (node (lf 5436448841) (lf 127555697704968) (lf 5436448841) (lf 5436448841)) (lf 3187075) (lf 9150422815860589019164)) (node (node (lf 130303739125925) (lf 112157300260940) (lf 130303739125925) (lf 130303739125925)) (node (lf 794711) (lf 101166882127892) (lf 794711) (lf 794711)) (lf 3440961) (lf 1026915279752036396))) (node (node (node (lf 73735) (lf 119853881704500) (lf 73735) (lf 73735)) (node (lf 9445602264933595545776) (lf 134705744510984) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108541542600) (lf 1044939578966605886) (lf 128108541542600) (lf 128108541542600)) (lf 3383707)) (node (node (lf 12416458903) (lf 119853881704502) (lf 12416458903) (lf 12416458903)) (node (lf 127557845983428) (lf 127555160940648) (lf 127557845983428) (lf 127557845983428)) (lf 974903) (lf 123151745449991)) (node (node (lf 11208532131) (lf 981890277923536960) (lf 11208532131) (lf 11208532131)) (node (lf 6107586627) (lf 5534689831825006821388) (lf 6107586627) (lf 6107586627)) (lf 3211535) (lf 1035913683047989276)) (node (node (lf 1564843) (lf 119852807929940) (lf 1564843) (lf 1564843)) (node (lf 1153045214430691488) (lf 855785094336987158) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3375437) (lf 9150593961442522431532))) (node (node (node (lf 112711552835717) (lf 102260353220662) (lf 112711552835717) (lf 112711552835717)) (node (lf 55530505183301) (lf 138000521658388) (lf 55530505183301) (lf 55530505183301)) (node (lf 909415) (lf 107764488126532) (lf 909415) (lf 909415)) (lf 94561490010123)) (node (node (lf 120409073885339) (lf 8265006138411358617658) (lf 120409073885339) (lf 120409073885339)) (node (lf 1495239061920104516) (lf 1130534361105285182) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 9445854497302812360920) (lf 123152416636939)) (node (node (lf 125355869642914) (lf 1035933474525855808) (lf 125355869642914) (lf 125355869642914)) (node (lf 53332287348821) (lf 6272568601973985820684) (lf 53332287348821) (lf 53332287348821)) (lf 3211553) (lf 94563771777068)) (node (node (lf 29140480991253) (lf 1117018059967332436) (lf 29140480991253) (lf 29140480991253)) (node (lf 57731139018789) (lf 7674593220167616217120) (lf 57731139018789) (lf 57731139018789)) (lf 3277151) (lf 136347495350324))) (node (node (node (lf 1812127763) (lf 1116998268757737526) (lf 1812127763) (lf 1812127763)) (node (lf 56630687899719) (lf 137999044624410) (lf 56630687899719) (lf 56630687899719)) (node (lf 811091) (lf 8560226103384309628990) (lf 811091) (lf 811091)) (lf 102258474139659)) (node (node (lf 103914654638221) (lf 1035930175722405946) (lf 103914654638221) (lf 103914654638221)) (node (lf 8117504253868195217548) (lf 96768029392904) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007277) (lf 85767678754844)) (node (node (lf 10994736873683535806474) (lf 1026930672914841672) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6107586635) (lf 101166882062348) (lf 6107586635) (lf 6107586635)) (lf 3424565) (lf 864785692092792876)) (node (node (lf 1414162721943142426) (lf 136347495776342) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029942616135) (lf 936849888569327652) (lf 61029942616135) (lf 61029942616135)) (lf 3441003) (lf 918844280247222324)))) (node (node (node (node (lf 1409359877) (lf 126450682986548) (lf 1409359877) (lf 1409359877)) (node (lf 12953575611) (lf 138004682154094) (lf 12953575611) (lf 12953575611)) (node (lf 8121032805) (lf 101166882308138) (lf 8121032805) (lf 8121032805)) (lf 3506553)) (node (node (lf 10182981059645083369476) (lf 126450682986550) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 48933166948361) (lf 16443179184) (lf 48933166948361) (lf 48933166948361)) (lf 958565) (lf 105560230330379)) (node (node (lf 10625756967207516225564) (lf 918839882871832640) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 101553310987325458780586000) (lf 936853181466918920) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293443) (lf 8265006121918684200988)) (node (node (lf 130304007577741) (lf 1035940071327055948) (lf 130304007577741) (lf 130304007577741)) (node (lf 12913153246644708950046) (lf 936849887495585812) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3547567) (lf 1008900880974135340))) (node (node (node (lf 9740205138888510980100) (lf 123152416636980) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9445602263833815416992) (lf 1130484879725854732) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61030076604459) (lf 118759067680838) (lf 61030076604459) (lf 61030076604459)) (lf 3539327)) (node (node (lf 14564139169) (lf 123152416636982) (lf 14564139169) (lf 14564139169)) (node (lf 58829174317131) (lf 138001461477438) (lf 58829174317131) (lf 58829174317131)) (lf 16645021926) (lf 7114227723)) (node (node (lf 15235113123) (lf 105560230510656) (lf 15235113123) (lf 15235113123)) (node (lf 119860928987282) (lf 6124985642184786214924) (lf 119860928987282) (lf 119860928987282)) (lf 3195157) (lf 981870487788011548)) (node (node (lf 1958079) (lf 7114244180) (lf 1958079) (lf 1958079)) (node (lf 1859683) (lf 855766397270605846) (lf 1859683) (lf 1859683)) (lf 3375445) (lf 1116987273641803820))) (node (node (node (lf 112161729912964) (lf 1035930175722176566) (lf 112161729912964) (lf 112161729912964)) (node (lf 97926681115941660810297348) (lf 138000521674774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 202317522337872) (lf 118759604551750) (lf 202317522337872) (lf 202317522337872)) (lf 1008900880973791243)) (node (node (lf 119859250954395) (lf 900822185693216826) (lf 119859250954395) (lf 119859250954395)) (node (lf 114912724082885) (lf 1130534361507938372) (lf 114912724082885) (lf 114912724082885)) (lf 9445854496202495295672) (lf 1117018059967332363)) (node (node (lf 6912663591) (lf 8265060189303468556360) (lf 6912663591) (lf 6912663591)) (node (lf 66526963769431) (lf 7010456379322219577356) (lf 66526963769431) (lf 66526963769431)) (lf 3408169) (lf 864785690750533676)) (node (node (lf 1387172460461588500) (lf 1008926169741606998) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 13134604253569890156580) (lf 1071953479075741728) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3514795) (lf 1035930175722176564))) (node (node (node (lf 10403094675) (lf 981894675969933366) (lf 10403094675) (lf 10403094675)) (node (lf 98531217821735768159698950) (lf 138000521756704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023669) (lf 972885277557702724) (lf 2023669) (lf 2023669)) (lf 119852807667723)) (node (node (lf 8117288054694580748428) (lf 981886980462428218) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5436465227) (lf 12349472776) (lf 5436465227) (lf 5436465227)) (lf 1941693) (lf 864776894657511452)) (node (node (lf 12550758563) (lf 8265123239698251857992) (lf 12550758563) (lf 12550758563)) (node (lf 1126020867820241098) (lf 7453340366678639755276) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3359031) (lf 8412580083304722071596)) (node (node (lf 9224227824150620029082) (lf 9150593986731289870426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 61029808136231) (lf 7674701308757696561188) (lf 61029808136231) (lf 61029808136231)) (lf 3285391) (lf 1008916274136809524))))) (node (node (node (node (node (lf 548875) (lf 112155823800372) (lf 548875) (lf 548875)) (node (lf 12685107373) (lf 1117012562409242714) (lf 12685107373) (lf 12685107373)) (node (lf 131407277777063) (lf 972874287676063782) (lf 131407277777063) (lf 131407277777063)) (lf 3482023)) (node (node (lf 14161207443) (lf 1117002666804314166) (lf 14161207443) (lf 14161207443)) (node (lf 40136939708425) (lf 134701986922534) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056439) (lf 972891874627551302) (lf 2056439) (lf 2056439)) (lf 102260219002891)) (node (node (lf 4228128799) (lf 9150593969139103825978) (lf 4228128799) (lf 4228128799)) (node (lf 7449731147) (lf 118759067680776) (lf 7449731147) (lf 7449731147)) (lf 909375) (lf 1035913683047727132)) (node (node (lf 164929764409380) (lf 1008916274808094792) (lf 164929764409380) (lf 164929764409380)) (node (lf 14832853197) (lf 8560262104693537964044) (lf 14832853197) (lf 14832853197)) (lf 3440955) (lf 900814490588217388))) (node (node (node (lf 4630814725) (lf 125351037157428) (lf 4630814725) (lf 4630814725)) (node (lf 21475368992) (lf 16443179016) (lf 21475368992) (lf 21475368992)) (node (lf 991337) (lf 114361558761552) (lf 991337) (lf 991337)) (lf 3391869)) (node (node (lf 10256632915856606773254) (lf 125351037157430) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 57730333745161) (lf 16443113542) (lf 57730333745161) (lf 57730333745161)) (lf 2023543) (lf 981896874993221643)) (node (node (lf 15101075617) (lf 105558888316992) (lf 15101075617) (lf 15101075617)) (node (lf 15034097864) (lf 1044942872669356040) (lf 15034097864) (lf 15034097864)) (lf 3178761) (lf 8486403079600620503068)) (node (node (lf 8707709974640019669132) (lf 8412724216084984234060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287299617) (lf 972858889278636052) (lf 53332287299617) (lf 53332287299617)) (lf 3162439) (lf 8265123224305089069100))) (node (node (node (lf 1155085) (lf 126450951569460) (lf 1155085) (lf 1155085)) (node (lf 13624713411) (lf 138000521592844) (lf 13624713411) (lf 13624713411)) (node (lf 15906676941) (lf 1044953872617767000) (lf 15906676941) (lf 15906676941)) (lf 85767678558219)) (node (node (lf 118759605141654) (lf 126450951569462) (lf 118759605141654) (lf 118759605141654)) (node (lf 14631403723) (lf 130854232694894) (lf 14631403723) (lf 14631403723)) (lf 1693419988130267224) (lf 7114244107)) (node (node (lf 6778363941) (lf 9150566950839874437184) (lf 6778363941) (lf 6778363941)) (node (lf 12544308434414017740820) (lf 7231790286609372577804) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3244315) (lf 9150593952646429409308)) (node (node (lf 3959857203) (lf 1117012562409111636) (lf 3959857203) (lf 3959857203)) (node (lf 7181459491) (lf 8560027925209495666714) (lf 7181459491) (lf 7181459491)) (lf 3539285) (lf 5637586996))) (node (node (node (lf 1140957193) (lf 105558753935414) (lf 1140957193) (lf 1140957193)) (node (lf 125907571875973) (lf 1130491477735243802) (lf 125907571875973) (lf 125907571875973)) (node (lf 24696914000) (lf 1071971072872398928) (lf 24696914000) (lf 24696914000)) (lf 102258474123275)) (node (node (lf 15944730714125) (lf 8265060181606887161914) (lf 15944730714125) (lf 15944730714125)) (node (lf 130305886871693) (lf 1130534362313244752) (lf 130305886871693) (lf 130305886871693)) (lf 2056429) (lf 7084324429206577840156)) (node (node (lf 7046750217) (lf 981894675970031688) (lf 7046750217) (lf 7046750217)) (node (lf 66526963769417) (lf 828750301761896460) (lf 66526963769417) (lf 66526963769417)) (lf 3309867) (lf 1008900880973873196)) (node (node (lf 16711688377) (lf 1026943867054456918) (lf 16711688377) (lf 16711688377)) (node (lf 128108474179749) (lf 792724804888477732) (lf 128108474179749) (lf 128108474179749)) (lf 3506533) (lf 105558888153140)))) (node (node (node (node (lf 1597573) (lf 1035940071326974004) (lf 1597573) (lf 1597573)) (node (lf 12684992669) (lf 9150621011627589025888) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365720846502) (lf 972878685722574886) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424627)) (node (node (lf 1220629) (lf 1035940071326974006) (lf 1220629) (lf 1220629)) (node (lf 57730333745223) (lf 1130534359494672422) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056419) (lf 8781695132953935151192) (lf 2056419) (lf 2056419)) (lf 1116994970222804999)) (node (node (lf 4228112407) (lf 900825484228100160) (lf 4228112407) (lf 4228112407)) (node (lf 1712209) (lf 12348604424) (lf 1712209) (lf 1712209)) (lf 17248821441) (lf 837755298369716252)) (node (node (lf 97318390292645) (lf 9150620998433449492552) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738461) (lf 6051252713483388846100) (lf 14832738461) (lf 14832738461)) (lf 3350935) (lf 94563772039212))) (node (node (node (lf 11074183301) (lf 1008926169741606964) (lf 11074183301) (lf 11074183301)) (node (lf 106115288670369) (lf 16442245128) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835915977) (lf 104465416372286) (lf 136904835915977) (lf 136904835915977)) (lf 3506557)) (node (node (lf 1237138) (lf 1008926169741606966) (lf 1237138) (lf 1237138)) (node (lf 1044953874766045380) (lf 134704134488144) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 8121147447) (lf 1117004865827602443)) (node (node (lf 2885984291) (lf 1035933474257272896) (lf 2885984291) (lf 2885984291)) (node (lf 5704933443) (lf 972891874627551240) (lf 5704933443) (lf 5704933443)) (lf 3195149) (lf 1116978477548601372)) (node (node (lf 1564849) (lf 9150611993433217990732) (lf 1564849) (lf 1564849)) (node (lf 141302345375905) (lf 101166882144278) (lf 141302345375905) (lf 141302345375905)) (lf 3342663) (lf 8412724198492798189612))) (node (node (node (lf 81000834017446539126980612) (lf 900822184887795766) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15235375299) (lf 1130488178797658132) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 936853188446388286) (lf 1957999) (lf 1957999)) (lf 85769020735499)) (node (node (lf 85232590957989897410068490) (lf 7527136375461634375738) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535388921925) (lf 1130514569895690302) (lf 44535388921925) (lf 44535388921925)) (lf 141303956185305) (lf 119853881704459)) (node (node (lf 125905692565667) (lf 8486529200181396406336) (lf 125905692565667) (lf 125905692565667)) (node (lf 48934106488855) (lf 7969660049559096819724) (lf 48934106488855) (lf 48934106488855)) (lf 3490077) (lf 1116978477548781596)) (node (node (lf 12550824099) (lf 1117015860944044116) (lf 12550824099) (lf 12550824099)) (node (lf 15504007363) (lf 7674701303260138422298) (lf 15504007363) (lf 15504007363)) (lf 3473755) (lf 125351036895284))) (node (node (node (lf 5435957257) (lf 1026926274868150326) (lf 5435957257) (lf 5435957257)) (node (lf 1026930679425286276) (lf 138000521707546) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974947) (lf 7969876249829001691198) (lf 974947) (lf 974947)) (lf 125351036878859)) (node (node (lf 1279039888305586188) (lf 981886979388653626) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 130306155323533) (lf 96766955520008) (lf 130306155323533) (lf 130306155323533)) (lf 2105581) (lf 9150359765465805717532)) (node (node (lf 1400875) (lf 109958277005384) (lf 1400875) (lf 1400875)) (node (lf 16711885001) (lf 765688907164893196) (lf 16711885001) (lf 16711885001)) (lf 3522861) (lf 8264979109117012951084)) (node (node (lf 1414164371814629418) (lf 125351439925334) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9003074083391570215076) (lf 1044931881579905060) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424615) (lf 1035933474257109044)))) (node (node (node (node (lf 106663500726404) (lf 119852807913524) (lf 106663500726404) (lf 106663500726404)) (node (lf 4362592311) (lf 1117018059967381604) (lf 4362592311) (lf 4362592311)) (node (lf 8121032807) (lf 7969930279830390702118) (lf 8121032807) (lf 8121032807)) (lf 3424633)) (node (node (lf 46732801187861) (lf 119852807913526) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729796874309) (lf 1130514568553513002) (lf 57729796874309) (lf 57729796874309)) (lf 9224480056518695862450) (lf 105558888153099)) (node (node (lf 35736342732817) (lf 900825485704495168) (lf 35736342732817) (lf 35736342732817)) (node (lf 6510223437) (lf 130854232637448) (lf 6510223437) (lf 6510223437)) (lf 3195139) (lf 7379562406379015110684)) (node (node (lf 103915728511141) (lf 1117004865827668044) (lf 103915728511141) (lf 103915728511141)) (node (lf 794655) (lf 1044931880506163220) (lf 794655) (lf 794655)) (lf 3473729) (lf 94565114216492))) (node (node (node (lf 188423) (lf 1117012562409111604) (lf 188423) (lf 188423)) (node (lf 9445602264933595545760) (lf 138004279394312) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136355080093896) (lf 107763951255620) (lf 136355080093896) (lf 136355080093896)) (lf 3408255)) (node (node (lf 12416458901) (lf 1117012562409111606) (lf 12416458901) (lf 12416458901)) (node (lf 127557846040777) (lf 134705745100904) (lf 127557846040777) (lf 127557846040777)) (lf 7986798647) (lf 123151745449995)) (node (node (lf 11476967587) (lf 1008911876090413120) (lf 11476967587) (lf 11476967587)) (node (lf 6107586579) (lf 5682263784414951669772) (lf 6107586579) (lf 6107586579)) (lf 3244303) (lf 85769021210652)) (node (node (lf 1958059) (lf 123151745466452) (lf 1958059) (lf 1958059)) (node (lf 1153045214430625952) (lf 101165136658454) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3457357) (lf 8486529189186280128556))) (node (node (node (lf 112711552966797) (lf 981886979388424246) (lf 112711552966797) (lf 112711552966797)) (node (lf 55531042054213) (lf 1130494776001740822) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960551) (lf 936856486981271620) (lf 7449960551) (lf 7449960551)) (lf 94561624227851)) (node (node (lf 120409073868947) (lf 8412580091001303466042) (lf 120409073868947) (lf 120409073868947)) (node (lf 1495239061920104460) (lf 134703328313412) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 9445854497302812360888) (lf 1117015860944044039)) (node (node (lf 125355399856260) (lf 9150620994035402981440) (lf 125355399856260) (lf 125355399856260)) (node (lf 48934106603593) (lf 7453160222693544607756) (lf 48934106603593) (lf 48934106603593)) (lf 3162407) (lf 1008900880973856812)) (node (node (lf 1387172460461703204) (lf 126450951569492) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 13134604255219359170628) (lf 101166882226208) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3318163) (lf 864793387331960884))) (node (node (node (lf 3422773267) (lf 918844280247222326) (lf 3422773267) (lf 3422773267)) (node (lf 98530627489893313900199942) (lf 1130514567479771162) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811059) (lf 8560262132181328658494) (lf 811059) (lf 811059)) (lf 105557411676171)) (node (node (lf 121506840682637) (lf 102261695627322) (lf 121506840682637) (lf 121506840682637)) (node (lf 8707854109071898132620) (lf 101166075904008) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007261) (lf 1026906483658752028)) (node (node (lf 10994736881380117200906) (lf 1035937872303800392) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6107521051) (lf 882806691430170636) (lf 6107521051) (lf 6107521051)) (lf 3473717) (lf 864785692227010604)) (node (node (lf 105015911211163) (lf 8412724223781565628506) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029942616103) (lf 972878685588357156) (lf 61029942616103) (lf 61029942616103)) (lf 3457387) (lf 109956800512052)))) (node (node (node (node (lf 2483101701) (lf 7114227764) (lf 2483101701) (lf 2483101701)) (node (lf 12886466746) (lf 137999044263944) (lf 12886466746) (lf 12886466746)) (node (lf 7047258185) (lf 936849888971980842) (lf 7047258185) (lf 7047258185)) (lf 3539321)) (node (node (lf 10537312403) (lf 7114227766) (lf 10537312403) (lf 10537312403)) (node (lf 57729259970569) (lf 16845832368) (lf 57729259970569) (lf 57729259970569)) (lf 958549) (lf 109956800512011)) (node (node (lf 10625756967207516209168) (lf 8043699256020504772672) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 123709085556937) (lf 972881979022753800) (lf 123709085556937) (lf 123709085556937)) (lf 3416479) (lf 8412580074508629049372)) (node (node (lf 6936768500368374268044) (lf 1117004865827684428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1843297) (lf 1044936278552674324) (lf 1843297) (lf 1843297)) (lf 3178821) (lf 1026915279752052780))) (node (node (node (lf 106507) (lf 1117015860944044084) (lf 106507) (lf 106507)) (node (lf 1597507) (lf 1130488178260787212) (lf 1597507) (lf 1597507)) (node (lf 1630363545429098570) (lf 127555160834118) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 774704900767711243)) (node (node (lf 101165808402580) (lf 1117015860944044086) (lf 101165808402580) (lf 101165808402580)) (node (lf 58829979623499) (lf 134703329247300) (lf 58829979623499) (lf 58829979623499)) (lf 2039929) (lf 136347495596043)) (node (node (lf 8338730055520019054755) (lf 1116998268757917760) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933972254741) (lf 6272559594774731063308) (lf 48933972254741) (lf 48933972254741)) (lf 3326229) (lf 9150566931048665137180)) (node (node (lf 12953460909) (lf 136347495612500) (lf 12953460909) (lf 12953460909)) (node (lf 6913040483) (lf 7969849206241004863510) (lf 6913040483) (lf 6913040483)) (lf 3391829) (lf 102258474139700))) (node (node (node (lf 112161730035853) (lf 102261695397942) (lf 112161730035853) (lf 112161730035853)) (node (lf 125907571876035) (lf 134700241305622) (lf 125907571876035) (lf 125907571876035)) (node (lf 24696963176) (lf 127555697705030) (lf 24696963176) (lf 24696963176)) (lf 1026915279751708683)) (node (node (lf 119859250946194) (lf 900822185827434554) (lf 119859250946194) (lf 119859250946194)) (node (lf 130306155323595) (lf 138002265882694) (lf 130306155323595) (lf 130306155323595)) (lf 2056411) (lf 126450951569419)) (node (node (lf 10847144912192639614982) (lf 8486421118188385828936) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 66526426882121) (lf 7453178237092054122508) (lf 66526426882121) (lf 66526426882121)) (lf 3424553) (lf 900814488306368556)) (node (node (lf 34638307581975) (lf 1026940568519524438) (lf 34638307581975) (lf 34638307581975)) (node (lf 13134604255219358924836) (lf 7674701306558673305632) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3375461) (lf 1116994970222805044))) (node (node (node (lf 12013707411) (lf 1008916274136809526) (lf 12013707411) (lf 12013707411)) (node (lf 1646665) (lf 1130534359092019232) (lf 1646665) (lf 1646665)) (node (lf 2056437) (lf 1044942872669372484) (lf 2056437) (lf 2056437)) (lf 123151745204235)) (node (node (lf 8117414157133615939732) (lf 9150566947541339553850) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5436465223) (lf 104465416306696) (lf 5436465223) (lf 5436465223)) (lf 1810621) (lf 900805692213346332)) (node (node (lf 102266125508770) (lf 981894677043822664) (lf 102266125508770) (lf 102266125508770)) (node (lf 1126020867820241050) (lf 7674728317161321299980) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3408183) (lf 8486367059599694495788)) (node (node (lf 9224227824150619963546) (lf 1026940568922259546) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563847118798918) (lf 8560145024297365651492) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375473) (lf 1026930672914726964))))))
set_option maxRecDepth 524288 in
private def p20959 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9dc26f848f090e14cc66981b91592103c56e8a8899a701dc28c8533837a04341468cd30007010401a807700ca14d431185450a661884293816f04ee338c0014cd380ee2b8e0db8a90943b0d4452e45199a1e2a8203bc1ad00ed0fee4fd8079872a278a03bc1af00ee09dc0d88acd15aa2a2c26f848f090e2b8a03bc07703620c3203bc1b119a6042c02080350362019413b84df091e121c2078d1515ba14d43118545021609dc02084df09c2287428c81ed019e23ec282807900ee0fec6544ae78a0e2b9a2d9c5a90c4616ca001c003019d334e2838a8e95c7103c56ec3fd08a6280a549c1ab15252b2e0de8ad49507019467580a88b57137c165456583562a6228cca9903662a3c0b18a828a2b12e465442778a2a09dc28c856503722a822b2c1ad04ed14660d68d0e84ef159428a82770a32019c0378cd3035e345a28cc5150aca09dc56a84df0596091c11f830d021a010401a80650a6e18442d58acb035e2aa428c83fd15112b2e28a8ad5006a2b345458cd9159509de26f82cb048e08fc186810d008200d413b806500ce01bc68c42778a0e14dc30885ab061a00d45718add050e0e6413b4ad595922b5268bca4719ba2ac2552c01b009d159628a83771a2e2b3c0d78aac8a5714ac2b242fd85fa00d4122828d04f1145628a81b106ee043402084df1a3a0b1c66e82dd059608fc523845907e62aa428cc035061214645524a4780ce291a552c0350b5609e41438aa49a3b06c4556451583620ddc26f8aad058e0b2c166823f156214545544003800600f228ac04100de0a3428a4d1b86a2299268bc3771a2d34662838a4d19ba2b9a68bc50715c9334e5688a4906ee334a68ac50715c5344e1a88035015134462118a4114f1343e2838aba99eb33d4571830315c93436299806499a733745674a6999a6058c5344cd987fa3362685c21710a92a0e54c8cd3150533661438278861b0c3466c4ced8a0e2a622ebcaa103be29722a3cced0a8d159e2eb856699a704dc66945a38c22168a683c137034916be2c785ae832700ac0c98d05826e054a67cc53500c9338e54881ed1541334e270818f02fd2af601a8067009a00f453bc52b0a6105ce0f6817294e3010c0b9451f8936147a50dc1af034123de2bf807d020923ae10a82228b0b18a42c24713833233e22d3c4c30b0f138c30a86290c4d15862bb86070ac1108e21185a70436161a211c4230b4f137c27085a711f9172e389809711d5169e1cc88f68847108c2c3c4df1a0e22d228fc4a90985108e53b84e1039a108c0a0851f043e286c66987f08a3f108c28f8abd19c629c40d7857f19ce004400585a702a5160e215840a8a3f12d426f81e71a16147c527447f8c52172a211c4b5039a108c68284a103e2160c2c386350c3215c42c081d703c205240ae8d0b08fe123c2738d0f1a1a137c501839913e5343e26f89ff073227ba686c42b07d5341626f8a4f906a0e644154423896a126c28f8423098618543148585149d108e23f848f09ce104421183eb1085147e24d81cd0a3d29de68281cd14ed342e26f8d09940e0e644fa4d07873222aa682c7d3038e29de0f885830c6a164411146178c32185a29dc53b00c916fe31485be94cf12840e381d894a3071c0eb4a4f839a086c0f8453d8a7a188c2944a4194da10f453b4a3f9482293c51e80e3147d293e07480e5149d29065288a6701ce2902681c4a1038e334a680c13107fa057a2acc6110ab114ae308852a99ff00dc0328ceb0159334e0eb8cd303e133f631a858295bf2a341fe8ade8a5f188c2974ca988f6138c654860c99f732642ef4cdf88f6337c2ef4cf9805601622b1c6230ac533de092823c99eb0c1c1858ade8a331464679c53700c933c630885aa99bb137c66e4cef99ce29f2676c6110a8133ae2a086110a6d15262fe854899d31384114821e99cf03c406e45578c42155a672c6230a89169e27584e7036a06922a9c6210b4d145617f803b021a019429985370a2a14642dd85ab063a0e4413b411b8aa6046a06ec4e109be0372671c4eb09ca138410f81af047933862a185fd0ab5337e31a860c99bb0b8416345f38c5217ca0acc4e109be336a0aac155001a056266dc08301bd33661848ae29593138410f8ac904522aea302c45f0a47148c3024cd7801e00540a946338962189628485258c661494309c62509c515fe27084df01bd147e0f885830b0a149428f85710c2615fc0eb84c302ca0782669ccd30b0515ce314857299ab1664112457d8b2215d631a857c8a4315d411285210b29334e31a857099a3076465cc4e3197215d2262c49b0989183e307847a999f152c2e0c6190b8116f62de85c98c6a1722666c6190ae9332e10685009993127c1ab832b0681331e005801304d9331609c81371981330e0fe81b51981137628584dc840313841038200998313841004cbf841614022d6c5ad0bfa150a65ec49d07be32ee27185e3197318643154cb78a1a137265ac4bb09b532ce00980a299630e2c17d43af894613721d5c3af07561402657c4e30446189c3148592995b0e3c107850099570e3c2804ca98c6a1892653c2bf0885329624d84c307b2328e30a85e18c521782650c187193f138c2b686070c5932761c5850099370afc1bc4c998c6a18ca64bc49b095e131264ac49b098a11cc0eb4c9382ba05aa260c49b0981324618a831b1359) (ReplayFast.packedGroup 6 0x28ae0228043143d28a62c384c4944b0c5c16b4a21808200fc08c80ea943f0f042224a1d865a0de2501c5b70a9923f6016805a91f700bc0ab48ef894a055a42bc38d020901de010828704f201dc01e43b9810603621d9c44b05f101ae1b5804f877213c41d9402580d60094169804e8c53141c23143dd805e18a41ee422d845a140203dc07b015d1ea6019826c8e1b00540ab46c583ae18d62b98593044518c667e8612806f0d4401b411b8b3a046a317ccc502a518b623d85708347090413c419f834613f40cf46298022028a313c56702e9188e271859b0449092e1258249092d18861968253068118660078cb282e7010c0b9403b80763402307c03f1579181e2708cc28bfb00fc55243dd805e054a01ec03500790f6e24e83da858312741ee40cd80820332027c03f009d05d60218174819f01040674279807609e2026c03f009909f602282c084f700ec13e415f807609ea056c03902bd00de01b80ac815300dc05440ab806e02aa0edc4a103b5076625081d883bb12840ee4345893e0d121a4c49f06910d1e24f83468687127c1a141d78942075a0bbc04302ed130e24d84c2898f126c2634341893e0d021efc49d07bd0f5e24e83d687b312741ec45f78c32183a2f7c6190bdd16c630c85b08b0318642c0455f8c32157a2f1c6190bc5177631486268ad718a42b5459d8c423432289c6210a25166e2ce859a8b1b16742c6457b8b3a15ea2b7c59d0add15462ce85508bb717742ed45d18bba17422e2c5dd0b8916e62ee85b88a9f17742a745f18c0e17da2dbc6070b6d179630385e488f718d423d45eb8c6a17c22d2c6350bd5163e2c785a48bab17f42ea45178c46145a2d0c6230b41138e31884e28c5718bc27146278c4e138a306c62d09c5147631584e288f7183423d40098a3a002228dc51b0011145e28b80088a27144c00446118942294226ec4a309b9182e2518cb48baf128c65b43eb894a0faa0fec4e103f9135625184d486ff137c1bf438189be0e021c1c4df07050df626f837c87d312941f443f1894a0fc21f6c4a507d90fbe25283ee89af128c26b44db8946136a26cc4a309b1080e270820283ff13840ff41fb89c207ea001c003146516ae0018a308adb000c5104565800628da2adc4470a01150e2bb80fd8c0e15b207dc0fd09fe03ea11dc44b034108ce11d84f3046515060ac8ce90a6514e61ca879a82b305642114537802215fa29ac01304e114ce0018a2882b30c1c00181b102b1146609a8156889f12d465440658a720192211c00314490c360018a1e86130dac1dd4307800628aa13bc003147105662838a388167004405740a78df6085c38640038006137c270830302b1000e00184230166029c0da81bd060d056613b80b3835e029e0538aa1014e0564059430381be004c1654159800616ac009857f14dd02ce0538aa90606029c0018423016606cc3d48159061215943d484df09c2037c038815919ea000c2118035061a011403285370c221504689853314c90c3601a8a9714c2010c1a88a82860f2ab4548843d157502ce0898303014e09dc0ac830909be138406f807119ea00d418680650a6e18442a080b30606029c13b815909be138406f8071061233d4183430d890e123c207804515ca298456f83510d890c1e55685d714ba28740228cfe8607029c55481bb060e044c0538309036e0c0c556430980da33bc5234303848a0c0c02284df09c2037c0388159006a019429a85370c46184428b854115220c24059c0b314ad0c2626f84e101be01f403880350262002400e8a54860f029c13bc00314dd029e001842309be13840d880a714e62b5406f801304ee10f41658ace84ef2a4c053c1ad0006137c2708277014e0b2c53a801301bd029e13b81b10c1606ac26f84e101be01c40ac8003084600d40898309060e2a545468a610262077c05385430bfa156c228815e860f137c27080df00e205640018423006a0114183843d150a29640ef80a70a8617f429c806500da019c53d8ce714850c2608984df09c2037c0388159006a2a6428c8043061a150c2fe8539089e019213bc1b10006137c18482cb002615fc13b4309836233d418481ab19da010c28384df09c2037c03881590226299468d8a8f03be33fc227c06d00ce113a3d4c0031a21182e001842314f229ac5348a408a3300d45328519151d15960878a6514c214ce21e8a588a33077c053444f94fe339c5264309800609de2838a7881670d4405440778aa6149a001c277000601bc03b80b3156206f422740b3835e01de03b8519035a0c2413b800300ce01bc03b80b30a66292456a8cdd159e10f45458ad509be123c243840f159a0ff450145458c1616742cd82268a67138426f8277061207b403b848f090e103c47d807709be09dc27088fd08ae2a3c0ae8856861301dc28c8a9300ee141c2b240b395ce2b4203bc1b1155206c45718aa103da000c0368a7d04ee137c2708a9f016a2874477400380ee2aa4184853300ee09dc55880030166113e55481b915122aec27584df091e121c27384e107fa103c50188fb089e05bc21e8171155a1ea466e81a4889f06d454840b3800608442278aca800701dc28c80771542042c020803500ca14d43118545155201dc550810b04ee01040db8a9119c6000c067829100e601d45598a5501662972299c3010a6601dc554453380ee)) (q (ReplayFast.packedGroup 6 0x375618f83690761374e1b0835512f1374653784531b9f17c431d8508974309a40a883ee97332e642838ba09b9b025c19587369b97126c24f88209b9311546514dc784d20bea6e2c41d1b87177430a851e9b830d841b189909b7f0e544154dbd869233fc0ee4dbb893a35a26a8c41f1aa136e61ad89bc9b6f0d841aa87f89b6b103c2194db386c20d8c1aa897a9b5f04dc0ab4d858be235226bac34308f207626b4c3c114e52a5624f8097152935862c384c69a630d8c1aa882c98ff0d841b18804972f0cac6984aa9882635a21ffc4b107fd29e65cb8bda94eb361463f4a71821a3582536c123155129ae03a8a708c1f006c3074a5d871236ba351c38f1ae9123e0208a75008629b40d98a6b036e29e424784870d4505fe16382c5002a093452e817e9b6311d41bc4daf81aa0e0236dc0d506fe125466046bd8082010c51946a387fa103c35d418b831615a2330c0ed012e1af20c5c6a303161284022803f0cc21b6c30685b705b2096435e46618d4612843308dad993e29226a7c6c707221b3a36dc4490db528e60928d4e8d4701140218a6f094228e234fc3690d46096434f4dab8c1a16dc16b418b89420114021818b088e1aac69fca3914dd28ae64f81888317062c25086db0beb28e4022804314dd062e0c58a2b089617d4355418b808600fc0a6818b0ade343e25084e2945719842faca2b078217d42f186718292343a304c5b90c1115a633884531a7e1954022803f008606242b485eb14dd34fe224866f0ce228ac21085f31a7d36a620a81471561369e008800b02ad369609a81609b4701ec0644da1826202b26cfc02f0145367612c82c09b371154229898c931f109c20d898e8dd310a4213898a87a30f4400b46e39b361b8c0a486e89b3705140a386f69b33115428486390b0217bc0f084770801151e2a380ce9b2f07146544d95871e04126c9c32d068117662ec83a88a7b14f41d44d9182a60fba6c7c227075236362ed859885bb0b7419140f581ea140256bc29f15ad2b761e483e884632b74232422d846208b21ffc45507fd362e2bd81dc9b133624587829d18a9362614882831619361e08c83a899130a3c14d8b2098ff322463e82a718fd322614e829f191136161438293052232126c1c14d03ba360668e83de965b2cb41418b269aff058c5fa4d7d87920faa6bdc439086e0f241f74d798ae607726bbc28718ad35d6225805705f535ce2b981d69ae335bc5874bd3828a33d22d0c20917a514a6010803d04b616842944d6f851a0a6462a4d6d889214026b5c5c506560d02362c1c50d8901de12080769ad32ac46b3cd1d03ad18f6111859b0c792b261078ac897a70e2406a80fe972f059c5e94b9387121402577cb9715de059c5c94d6582c62faa6b1c3c9081932ae1048caa9ac30ddc0674d5f849e125a6aec03104e1021e04380ae9ab718342f8843e9ab317c42e74d57824e03026aac4e1040a140265fc50f197d354e23b81da9aa3095c686c3c107ad11c623884731a19353e1c683b680bb13f427d8101005303fc014805c9a670f246994d4d8c1a16dc16d4d4b88a62a4e1e08a93087d352622883c3087d351e107844b00ae06926a2c25f04ce005a29ac00b0a69350e10b82249a83178469fc60108bd34f62508cec9a2f128468b4d3b8bc6180a69cc4a119e934de25d8d358a1a135a230c60108c134ce21683e89a6312dc1e18ca89a5f0c5422e4d2d86da136228bc51719f134ae10d81ee9a5332642844d27811e0d1a692c5c50681348e1c782f694a3177430a8a509a4307642bd861f0989347e2548d109a3b17942bb4d1b838a076268ccb8f01ca2cea54aca9509c5345e65c86109a2b12bc6884d1387820f62688c49b0b0e109c2614d0f88420f62686c3431a03076467fc57b0b8d33d665c81d699df1834291845c99db18143064ceb8c1a17941eb4ce994721102673c60d0a46118a65ac57b1969338e30e8c9694ef071c66845fd803600f453b85fc99bb048411b4cd9824604025b0c0e901c62d82669c5f70c71330e291860c94ab295428e4cb795120d0265ac61f098532ce25085dc8c67115c31941ef82e2184c67e81ee994712c42844ae7845e0702572c41d07be328c26142c187820b02571c587192d2b7e22f8add8a46186a29ec5db0c55026e14e833f007a14f404d4ad58112037a538c109019a151c054412f825e060c5384ad1810602ba567c441159b08440b781fa959733342ca4ac9871e015c0824abd876a0edc1b583229577109c21088449567115420d845e95630efc1ec4aad86560d541a14aa986da0e341da4aa58a1a1402550c4530a111b7e2f88a6e8d77011402186df14de17c435d8a9f893e183254cc50d152f079c26c4a958aa203b2549c3d70bc617d2139c4a10c1909ae135800f04e52a463068a8f8a46119a546c5fb0ade061a545c1c50af6075a544c5c50c552a1608a83b495070cac2df834094ff08540f94a7d8c2617ac2214a7b838a085c0f14a738c1a17c4222424989220fac1f48033049209b2537c453088529a6092823694cb0e2452e4a618bd616d252ec0d506fd29661e6801694af171430e84c494ab17041a14a5189521312526c3cd0796005a524c03f00860622523c2070a01290e04b80ec94830d645144a398be2183251bc0bb01fd07d630981c719fa07d2519c1c703e928c6022803f1449) (q (ReplayFast.packedGroup 6 0x33462508cd09c6b0c6c2334e2d85960be2714ccaf1299388e25684af1149382e457888b1bf3184c2e48c9a9b9b128457188bc9b83129427081cf079a125a567c3c308ae2b3c6514aa58856136a504c395126927be31e850893af114c15f8ca708de10fc0b7821108ea07fc0658c9a93a72484701888a937b38fc1f44709828a075a171c2a105a908c674382e30e1208c41c984530f4624a42868749058d1e8e44b8e191c8908c6171870909420e4c4e384530f460f241188967085a147c4eb8015001e091c0a983ec8a3f111c6fc423186361094118851e8f47270c20b8dc28e9312942238caa8e13082427082bb08a60b1c223838f0e122a9425f8e0b11321d1670182170c791c264e784530942111c6c289cb1bf225a42128adf0a3d1bb6208845e8c5305bc73a446f88a610fc237850885c718a417187a30e8a1c2425086ed012e14742e08e348e130b8c31487a30e8a12843a4814d0e1214724d1c5770bca19c2384cccd0b821c2404b81db155a071445547099ad21c223a4c4a10e92025c28e85c113dd1d1625087b30e8a282404b8e2c8f4712843cb89d3029a14746668e488c533a444de87a313ae093453282e30c52397412c89a28f470e3c1048e410f4525fe24a86068f470b8c7488e530942397428e814d199a0e4c6b488b48e6f0dbc305462985c6394c72e814d084232f2171c97f0e6e094425082bb05c61e8c3d987451c5226aa171c97f0e6e094422382e304c637043148dd3094214742e08251196e37341a4462989421384396896f063617743008e0113b63a4c25081190c52188a700c3671bbb10946b04dc18942273471187449ae705146b44995895e38724bfc737048e275c7218995094a111c6558263094227146b9850d1b8237741c98d61084a25fa6b9c2631ae636ae1c989449ae70b9412884a11ae6023c28e85c106920e4c1b0897e9ae708246ca811509422b762ee8593044d265639b824713ae12844ca49d785920e240bf86da932b2734104825105760b8c1728e4313f60cb428e86130b82172470083468e6f3a2425082bb1d221cdc3d1c99509420aec28e862b199a17042dc8d73012e2ab456e89d70f452b7668d889093af0c5c02582d6932b1e5c4ca872d062e012c6d547379d123a147488387088e275c4de84a109c214742e08737040a2a943a780971c6d1cde7488e891d0a0e1c4eb89bd09421774300862b0a9e14742e084471c722b7474a8aad0e6e24f408c80ef008e0bec4f9830f08aa118a74ac0971ae538e63a780971c713a4e71789309d233a244e687450942147466680971a3622f2747c211195d3a360a083c91d1710441f64e899d0a3a1e1c486db1c8605fa742cdf113ff0e4c03c49c5872627124ebc4a1088e370c528841713fe0d8c6fc89d69be337c44fd4d73872a1cda652c4a9194927fe2088425082e0fa41e4898c8f5725143d589ff116a1b160a686c4994b147c652861508ee35ca741c14d15153a061c989de9cff1eb46ce88b69aa733346a94e7d916e085c4a34e7b829a39c273cc399072627b273bc48d03f939d610881fe851f0a8414d828f18f533562a78cd49ce704646a14e7189422a2a737c217195d39b6199878e9cd70e444df4e69829a399e10b86c49ccb0ccc4df4e6387222052730c4ab095a27ca692c1490d89179e6868d250bcd397e24f85dc997732ec68649a393560e4c4d14e5d93fe0e4c5044e5b84b232da655c4e11955393e2f58e4e9cb30cb465b4e578732279a72acccd08e6075a729c7ab07261eca728c507195d393e6a48833072620ea726c399104d392e0b78a1e9a0334041a44e2d8a3a33347164df586ae0cac6fa49bd872a26f252cc3f107d609a452c4e499ad2227a723c4a91c39391631e8e029c8708241c38e4181aa1b6c1bf8495036a07f271fc4930c0d38f61958e3b9bea346a4b9c35906ca25ca65bc49f196d38e624f8a110a3a170471bcaad13e938d655687a29c6704541134e3188ae20ea030c02b00c136760a68d69838a075a2f1c259093e18ac28e8d690b72178c16c81831b391b6e1c482090db5357e1268d5e9b17362c2714d859b0a1832717c205154938b60a681dc9c57012c16c4a8b9516138a714c04b0c5616e416c4e27842e188a712cd1d03b5388e04b8e218c5632e40ec85c508f20d1a70fc33b01ae0dfa4f7caad13dd38762508a289c372a241a44e19842e225a70bccbb07b1356e1e08d5a9c2b09341654a4789c2291a4efc39513bd384e1058aa49c23126c24e88449c1f35ec1f84e0d811e299a519c0cb1465382e49989291c0a0e4c4954e09863610a422e4e0784c61a8a702c4a30a161402701c4b5042e1422700ca1d011e032c0814a77894229da6d8c5c50bcd35666d8846b08da11146ac83789b63184c53985c91b61093e127824707d104f609e813707d537fe1b18365130d37f61ac89ea9bf710942604df984c634ca6fbc2170fa535d630a85730b7e35d26faccff068537ce68d88ca881310ac1e484089be30e644f54add88562b726f7c5f308c137b61e08670881312ec2044deb88aa25526f4c45513ad379e66681dc9bcb1f8410b87c2936b0e544da435d86ba0d9c4b245bd865a28742de83409bc70e644f44de19bba28426efc1191a362b2c1134ddd8726281a6edc00f02ad37661b183489b47368c0634aa589462a926ebc2571991) (ReplayFast.packedGroup 6 0x10ac2ee8a0d0c020c1622a845e8537111c10489bd04d23642118c13d0412032c06a82310a1a1d246f8829b0a1a032c25085dd0c6e0bcc45784b503ce114c284821119b90bce250862b0ba20c1214dc4a10c56174414d423181aa032c25082310c5617446f882f305350c161968c9b0732266a179c4a105e6250473788ae85e7128431585d10bba18dc1968a1d1936382c4e9850306090a6e4e0899319360ccc4db423181aa128409e874904620bcc2ee863708a60b4414d83319282380c457429b88a6128406a8209088e18ac2e884e30ade177431b860112e6032c50e82bb053621b425a8d990a120fac10885be85370e3c701829b0ecd0cbe229838f0537366414d43058876365a179c38f01aa25cc06584a113f61ecc4a6832d1b321774271862b0c0215bc2e883790576394414dc44708c6117c187841105ee0fac0238141031908c625089cd0462114c661829a85a310ac26881c108b230b214dc38f088e118c22f830f05e6098c21489688287094c664413d8046033606a83891d0e0e02011c0231b96033441b881705a2208a066c023019a3a4441f40cd8046372c0668e6306c62b8c74a40cd90320b44412407b907a202c024c62b0c26174464c85eb13ad008e03d8023009212843d6851d199a35cc45b4093838a3342024c4a10c56184c2f58c990ba208246f0839313ae26b2011c0230092024c1b189951c3a12b4451409989de0fc2049c4a10f2214746668d73112d01264e084a105a22772011c07b004603340248363065a128413f82090c5614744ca8e590b8a1744666861704a20d0c049809902860a6c0658e3f021a070c263813d03ad0a6e1b1832d193613142638c951d1a39820a5c3c907d9050e128836304120f4c3b08143019638fc64a813d098d050e33c867b06c62874121825b0b3e144c0a18c94821b082430340498536128408682d11c461e7425082d10c5617441968c9b0082147466686130aea03840f58a6b114a071465481d719a207941e3814b00720122168c4ad14810436250810c853737f46e6413f85a2118a086c51d199a1e2c6b9888a819b0e4c06640f3838a2f4a066c4a104fe03841e981eb0d6e1ad43c989cd13260afc315851d0b7217446668899038a12bc0ec81d70296050c0248475066a0cdc53985130306167c12e82d8809317dc64d810d078a01cc066402380f6008c07980490536204c4028821106e212c19682bf027d0a6e011807b009203cc6e5829b060a2b8c3e543059b960c141978ae30f850cbe1968253027e364c15f85c519c61f4a182cae30f890b8e0d582388537008c0798dcb0b0e325c3e3404981e6202c3fe87cd107e2064024882e804701ec011413f84a60c4c1a082d50b6e170a09ec1411d15012612984af0279008e14d8023094204fc31584e30b7217142bd8393130222dc36886d30f5a26941b082530626071465b83491a9a0b54197833101320124182839703ae050c28b413f86c6391a011c20905360384011413d94ae364a011c4a103d618ac2dc85c50ba20b8c45f89ad13121b6436b813f13fa28446e081c504a612d465482bf05b204f408683c7078a008c04980cd819a152428d42e38942184c2f58c990c56174417183651bfe25744eb897c85c7128431585c5132a222c43f8621115d0a6e250829b0726259c70089c6853712844c989cf113225a44e089cd057e12bc514862b1b8616e414d82e29b8326b409f89fd19362842136c00d002a09b26d9c4e30af6075c2398a289b330f341e58e489b23082471f844707d20fac1308cc51c91348613083ee98ff0e3c22380531b8d271625a850892e70e3c223800f00a609a471645bf9a0a054c0e781fa845712d46cc413f93fa0cb44e7413d868e273a079c0f3100a3a5c41f40f381e631fc1b387f681e71ff41b2881880f7390c03d40c7865632da03dcd9104c60dc43a4807b1d3a03cc11580c681e709a41308447041204f40be40c7824209a41308447041204f471b80c7198101ee03d80c39d12397203dc4111b22098c1ae837104d209843a482091d3a030c090807b0456370424684a703fa03cc09f435d92e636cc1ae8e9e827f030c04784a11b22094409f85bf1c3639ac4e345bf871e111c26286150c3616fc2918dd904620bdc18789c5068b114c22e413f8186023c6c88251027e39e44fe413f898a18542df813f068a11e4690413f936e0e644e040c795a2031a03dc07b018d030e2238d9104c209a4104813f027a3a743a480c3045607ec24981cf02a60faa061c38f0412030a09ec13d1c9104fe1048e9d1b2209a4130874907c20f9c750822b1c723704246813f1c913a866c88209071e3a74061c26306e2030a6e0ce4900220cf46e04e39836605f671b81fa827f05f409f49739d4225cc71c40c3824203fc56880c29d4326dc4e7835f12d13a7628887489c7326241ab89ec9b233a742238d910a3e12f41c784471c5a38e40298dc11c913a7e4df835b12e138e610484951c720cf274ec4471d3a364600a800f0796364274ec38f088e0b2c19382f29d370c5c18d87f49d330e4c41a4e9786b620b274ac7cb07221f22749c8350ff620cc18d845118893a461c8882c9d130e541c988229d0b10944014d618936358272ec82f07322092729ce3703f939261048e371c83005c71cc0d10c0d2f7e1d183a117bd38de0e781d1002d)))) (q (q (ReplayFast.packedGroup 6 0x3541c182e719b10bd62f0846084631de4200877282ff127465b82570625043612b880a818f0434444820905ea05fc06383d107aa08c448f43d58732267a0bfc20901aa05fa17ac9bf132a276c4df84b3041203540fe8cc1042205bc35a410d93260bd44fa8399021a281a17ac023071a26644d183d507a2114c1cc82f50f490f56011838d04121eb44f284b308a620dc0a6856b0a1208440fd816f151a110217ac2f5196e0f543c849a3841203540fe8cc1042205bc52e82bb143e17c431d8aa1134312cc25a88ac933326fc08689958732271a4b0c4bb12c1264e011897d8a1629b24b3c50b071a37524b0c50b06d2257621784d492b7142c1b68a9692870f04316c49d0c5924d612b89628c43127445b86211cfd247e4ed8e5b1365031e4f280c71349225e6b5857891130824011838d09c2113470242c1893a18342f28cb70582276a184c31f061120be1968e6c87a30cb473243cf879e0f4240bc49d14a1202e6b382c08c5b05340e2862c9013282c1ca89f08ffb125453247b388a610843c847a3893a36740e284b50ae211ec1948a648f23127467645f79caa14722eac5f7070504f667f834680f304f416040238baa01e401188b91392175403c80230f221eba3cecd290bfd1e4624f851d199a35cc41c45e7842e114c72245d580f2179c41e88bd1cf61eca1cec49d19e9019603285d507390bd624e82f51ab51d866a08d128bcf179c03c87910ec201e41e0879d114a20940e2814d1346075a3cec0790bce0e643c8c3c1105e277445784b3038a1274654832b13811d861cc879c8ad70f0431b863b0bc215ac2f985230582063421f876108c51e2e10b88ae8c5b12e43168d688c4312e40e2862c80a7014c6ca45f78712035410482c30c4238da2f1c1c5097217da29cc0cb01fd01e62f3802300f23a02289c2bf0bc501e61c985e70a721274289845300f1144e67383170a251d9e210845e85eb0aec24e84e30ade063402381870c1a1794160843d04a20bd467345398a72179c0118e808a73179c29c8393071e127430680fd0bca0e5474489e3029a114c0c682c11ab6339c3b0c04704a20aec17a46d788a622aa368c4b3096a229a29cc3930a711ade25984b50f911ad62298dcf08830f04220467988a61102319c1490bad05fe660838901aa05fc1c046218142014c08145e7841203544bf8a64821b035408645d79ad2347468945c9829a15166b38d128a07151423342f5861e0bd2200c257083e0cb42f343c5878612dc228833782ba1002198c0b1016a03fa16ac2bf05a90c4e44287871d06200a14dc2571cb108c615f82591b2616f42e180cb0be2392c66040c784b2031a09ec5c90bbd03366d883de80f709642f3404987d200cc0a94023819a04f4011882f027a3a22011c04900f625cc011844704c610c4281407b872604f41048819093e01ea024c023027a0124208842b046214343a483210536202c41e882f0ffa0afc71883151c9e17fc22e429b9d3211641c988090ff620cc3e5831308a6057462281ad183108c6024842b082204f41188749099e0a6c41e88191c620cbe24f8cec8537070422c829b103e1fdc229831b15722a4214dc1c108b20e4c3fd883506c2114c6244231809210ac09e8231107a206424f83c484630c840e0845907263a4a024c13d009225cc118883d10321d5c417849f0536184c2ee84e301961724300856f143a0aec1974231827a08c41c98816846304f424f8393106a1fec18d845319cd0126024813d1016012409e8230809304f41048e89107a2064417849f009108c61c98808827b082409e8337066208c406a8607091a10ea118c2310942138c2bd8393072a228c6b9879a8b7f0dbc0f385d68a270e544cc44c5897610ee0f38d34866304f419b8231019a14343a484310856104425085dd0c020cc4250831715210cc6198843b06360d1221dc39312b50cc64b0833113610f1e0168102866f033419b8231087613141e384a10bba18dc300839308a616fc289891e8b7f380c28988888b3f24a422987a2898b10ec26282308b0f35141f4451788a6380a289c31708c5140e6cc83e8898b12842ee86370726131426381c50a06250c5cb89348a07380c1ca845713c1131e1ca88a2898b270c4948e190c6510ee4ff8230878f04f425d83c90412111c4b983eb07d2098472485bf026a06f42054337866e10441a0c4a1072d0cde066813d086210ac2088231094217741a08337042e36aa1a0c6370c020cdc25a85091c6a366a19bc39311690cc622a8e0885e7128407942d1817a28da118c209027a08c41688331066e12842ee862b0c2618dc2e885eb08a60bcc4eb80cd0942177431b88af096a079c2848d35042239da179c209027a08c4168850d0e920cdc22984a10bba18dc4c9888b096a142410880cd03fe26840b782f306ee34fa19bc4a10f6603cc45e43358b4a17fa198c13d08220b442868749094217743008341066a26aa168c2d109420cdc2ee862b0c2618dc2e885eb019a082422989d313ae0cc21e2c411072f1774300834188a6117a19bc2d10462128409e89ab09c614742b785c1066a03343d989cd041238fc25089fb065a0cdc0b78ca10312050402383eb07da13ec1288d2702050cde25081ff042238a219ac41108622a4418a898685a308c414d813d0462128419a874908a60b4219ac29b0822) (q (ReplayFast.packedGroup 6 0x12bc19f8a8d14a112be04a83310246297452084ae8c2b26e45358ca4895f185444a4365895e32d46b440958662049c1a9808f094602540f480c4812b0cc40918a41094a128c24c80b5102a209c41686f5067e0d9404a8abf0ff22b1451382ab15822b0c17f806f007a149c2a989e502bd20e669888248eaf21140a387588e6320e40a3875686630d4c27b84ed076a0cc2386c0330e1a09ba198c08f06a603044fa833114e61cc42518d3086630d4c04780c1066227d656889f48f5f05240a287ae86630cc4539833f14ba2944257814915c92a360a48cbc866329cc04b8353011e030406484f709f22b44198870094f711dc0eb4a73948229ac5394615895e130c30a857314d635a2539c815094a26e42518ca5137d29b625284a3087129ae25289b9029220524f6ccdf07ad0b96172827091fb0bb447e49e7812e204a4f2c3bf19d526de25284a3093226dc4f689e7067e27944f54a5d89462972528c4a514a2209a52ec82d094626fc04b873894af1d1c04b89ce94a3025c3994a41894a128c213842113e11cc63988825012e26da51ccaa119f6344a19bc4b7066d18e62b086388b4b16942b8499988a226646a4437586ea320251bc17b040128a622483ea943f0c542334a15961230240b18bee839307240ec4a0d89f613f408049ff802a0034104817c81b70e141c680da87e3111c1f849f589f213dc07f48d991b2086c438446f93ea17c421f846f08d614924fac63b0c1a11a428449e5883a32ea4ebc42713ad278e0a281471089275e210841b142902a603a80a893a70dcc06d49c3808601045ad424b802a004c12549c18a160eea4dec70502ba1d0a4d8c3c908560faa31ec63d1b9126b6248837e935711546a08ab093470c5412a89a188ba34ec1eb4999859e11724cac49b1b85264e6f7843e92cf00cc3d142e185c20c9228dc3d1185504461fe83f718bd03de0bc802281eb03dc07a409b8486009c28d401d803a026a01bc111006d24d649a859292cb052455442d18712035410482d0928b314c1fe8c4c928708240fe49358b0a07c248fc0971a3507c60e381f091ef2bec1fe8b0e91d30e2c6ea43b380ae0eca46ec50f147122d62258ba086670e24199487d889221f244fc4a11c21222604b8a668c3b094c2568cc90b8a18746fd476594ea2c943b28b3290af0834092885690fb0f340a783ea90bf034c04f8102905f302c0b18b0a9047005c0688e52830f05c40c34817950a08923fec1c70ff91de60a287789017141c5f8475b842e08543ad47fd842a07c2199c0d306651f5e3d58500827300cc1f44049892604e402447ab91ee04023d1c247002d0d9e1b388e106ca23a21b3c36306cd178e2f1875882eb10f40ba479b9cf21e5e4f2839513f9148629081d68f2312846e5478f896a29ea3bcc223159618423b2c2851655175e628850718d10e7619d82c50739118623085d68ec7085442746c5842a217a35ac01d007918e60a2816a86cf0d9c46e462d828a1842310c933042a23b22f1c7df02e2212a2ebc8db043621d22eacc0f17ee058c589459f9b6e20541ad87f68ad7037c081451580ae348a0fac4a103e9144e10a8d0a8973300c6b28afc8497074c12544a991a2086c4334461842e0854430444f8b0218e2040c38d1c0901fe03f8081092d10061b784d487ab12a44d043d19806059c57e43b3871e0eca1cec38906f90e0e0e381c510b10dd62698c5686670cec1bf43139af21802173c7c104361f5a0bfc5611925031e063835302fe008c160c38d0a1e04941da417f82fe08c624e8dc482ff264c173831307820ccc0bf82c1046207141cc88ac866720b41cc883685cf008c1c6820901aa0b9c303407980f2326a189c8cb12b2085c3de884b11961b144ac40c7902e031a14dc2170445043612c8934818f031c086848503861274011838d0412138414d844d0a02143c3fe831306660b041968e5904b226cc44983c1089d0cce409884b0eb2144c41b4313893a276c45089c70782113c229849d06ea356a160c9470f5a22dc73e86c48537070c011838d05360494287831306661ecc3de89f5029a0cac160825706122642199c023071a26fc4ca82e7892a0b9a189c50f024a12741c68821109620b43ea83c1065612e423d85df1aa20c24402429b83860a6c0bf87fd04620f046844231893a08c41e889a1195105fe3cc89db114205fc1e087a2853712743f98821109620b43ea83c108a60cac25983d484632794195862082ff26fc3cc89db1142271c1998942821b2224011848d12b604340118967053608c4189817f128a22d410b87aa85cf03542ea429b92621e5c40f8e69113d05fe196817e846320ac195817e821b008c246895b0046070c1c182e7021a259c14d8515029a070c1ce410d878212742008967021a1e6c3b2823106561182086c14d021a0534738887c8803259c2004515865a0f0424e8e590a3a095c3c185e30ebd0a6e19683c1093a0a6c3fc85150f8510061e0849d10461f2c3fd832b0972337c6a843838782008c24681c3093a0c4c2cf8401070620bc3ba878f0ec611862f184530c72380a1c1c49d0782167c200850b08c2104426a8369083e0e0a230c14d078212742eb8d13112a177c259833308f5100640a87e50f8e1adc229833307ab334c70143838782259443c83330c590c4e01182e784120e342708e05092a) (ReplayFast.packedGroup 6 0x119a4d0c42d1af924d649a822491d313fc27983b091b318f440e485b88a633ba3dfc0b50769161e43e85868df71efc37d809710a5029e053821510b5235e66382e490b7086c37e43cf842e08543df408d811a0f3a425cbd908b62f72423c49f09421f92421c1c70a8b05242a245cb8b9605da41ec085015d031e1e980c6906b143441a482b807e270a411c2091045207e2508db28f5713ac3d5430987160c221bdc37b1c29204624d84a1106d02a608480a88347068c42d829105120a0c59141a38346204414e82951651204663d82a31641068e0d18c7c900735c462d47f18232363a3e9c023089632aa3cec3d30865187e22a8cee82ef05dc6df883c881312ec204861d8376358a30dc0fd031914e62178d36884b048c1c6836d1381107656f84c286bf023c29c417782ee142c68f884a82ef20ac21287f102ee211c3ce835f10960db41da81150a0505de30e88110c36212c7428177083a147c421461b8c3a2044474842910050d7e21287f10fa60d7c30f859b05351096259861d1022211c3ce8127076a0c241a9836d1006212c2128dfb151e186a1afc4b30c3a2044423881f07620c7c401835f1bf5207e1a9836b1bf6200a30ec81f11ae1fc4423849f0c3a0ed408a84e30b3637dc11248d7908e049c1da861d103d211e1c28a4e906b12ec54b479d906a0e2c408879d105520d618783b106a60dac1b6880310961e446ee479d861e0c54401836b07620e141cc88348e6f112c5234337877e0cda313c4a51ad918761a9836b06da200c425861d1055068e0d18c868b6710bc39b45ad88a6115450c42f9870e111c161826105f116a60258c9f03190bd622982f51a19169e3ce845c8b3b11540cb43c588360f122bec49f14a9158e2be81e08ab3085c31e453b8936169a28ac14907b110f62f7833687b3128430684e30bca15ec53d83d88807098c1f8426d80220054136861504dd0f6e3ff83ad8fea09643fb40738a1e355200ec07300390eae017802b02050c06289886884fb052413e81dc85bf108422a8d411b510b7618b845c8597128465742ab841e03fa13ecd1d07b509ee01780c484f30c3c027424593c20e544fc422f84ea100a0f1c50f041a29a20d1c85b05322caa0cbc413077e26820bbc417108d05d60c2854303ad04c622483ee821f0d340f1410784a20aec1d940cf813e2b22038c44b004501be225851480730c04089859c806f083411c4035968208bc0d18b51169200dc0678b53006a00e4191807100de0b341858aed03562cfc16582df05d62d2c5a3843d050e09f42d9827880df09141208b4b01562d1a01cc2ab168e090457682ab168e008413f830b04f216bc296803880770c8c0388327089632fa01ac17703462d4401b8b4915da00ec5a580ab168e0a1c5a481a316a200dc01d8b4b01562d1c12080cf16a60c2c1178aed006a09e467881af00de2d1459c81ab00da041a055c2ab05b901be5a481a3006e033c5a9830b16a208bc5768a3d1476058c0d781c116762d0c5a2819b032e0eac19382ad055602d45a78b47166a0d3c12081df021e09ec2d680aa80772d2401b80cf16a60c2c1178aed048a00ec0368b3900de09e42d48563038206ac0c08b3f026205d2037caed04fe0a4419383ad169d00ee02280cf16a62d241858aed006a06bc0e08b43035606045608b3f0a7610f40988626806f2d245a682ff15da01bc01a8037035a2cf40d58b3f03622d0c0d78b53168a2b0446c85590076077c46b42cb947a28ec1168b4280732ae401c422f835a2cf41f98b4907fa11645a941a395da059c0bbc1ad1679042e17f82810345041e59f810711b101c6191838b064d00e61178b38806f00dc59e81b9168a00dc5588b3c806f2d045a480cf16a60ff45a48039166a01c40d581af167e2d140ef803719c2368201cc03916a6033e0d88b408073033c5a081ad167a00e40418b37021601045618cf916862bb40368abe819f020c59b8b41035e2d140d58b3f03da06b459e8131021601c4009856319ca05dc067843d06e60b2c5a5410b81062cdc0858b45035e2d02561c30b16912b065a2810f166a041c55fc0b516712ae6036803c80df01bc5764ab18376141c5a948d9808633ca46bc0af166908be1178b4290bb088c565870890b7216c592828d1901216e1408287165d1db63b6886f0436235a3b6c217042a216a3aec8d9042e085442e475b8eb61d7410d876c95530e845d54a8d90da086c46a4a7992661c8c04b87f28a33129428c45fd806609c2123c0670bf900b601684a5048d0b9601880a2848f091c1724a7394e62fe46088163162929ce539816702ca2bda539cbe902d22bea535c36d09a9297653c8af2809301240aa4a15842a085c42c49a3942a29744d18af48ec7085c3b14a5d942a05a40b28af894b3003400a826e94a308546574a41812e3342513c49d1ab527d62258cac85b7012c16d49e59a322e2a4dbcb651786039c5c749a382ce05a45f3483982822a2a30ac44714b112be00a801303a5102e22383e885ef0bec17b82510576352a06bc20701ae05ec0be40d7802e035c72941cb883e268a048c1cb0122076204ac0950946102c41c881488172904205833f094a128c25789f1029212942518cbd13e112be04a8363136d102e25284a30c2a26fa198c06f155d04ce0d6840a825b04b409981d6812b0cc404a81231482))) (q (ReplayFast.packedGroup 6 0x345a50fc429143d2fe62878b8d894a2e325f8c09711412fb62508d8a8b4b0f142d28d1a9763223410b89228ec70d341a58bb08b5730d457f816917d90c1e270821f060e1d8c2d54bef836606b40cf426f801609ba5edc1af15bd2e362238c9c96c306d40d781a489af10ac26b484b90962f6a067c40b019e21f201ac035178a00d45b08b8c90fb21f400b81510c292fa626f838714c92f9e2288cee96770d5c59d431f863e098c1594a9788322a5a5eec3c319d12f0e20d845519d92efe24f84a10fed1f5e1c784470fad156e1c7855a977b127c250881a976f11642d68c4a97671d3c04b89da8ddf1e6404b86ee932705240a38752820f0bd408389928883114c22040cd829203325d7ccb708ea177a5d6c0f10349201e12b8806974b083409080528ecb12743b24ba188a605da5cbc17b13fd2e4e6d38d9e882b17b420a45858ae616140f847658a3a354c3b240538142014a1afc0151bb507c6533835f03e12e466b48176971f127428e4b89893a17722bac0971371043e2ba810e882b0d2c1ff4337882a0cda132c00f04c92b1624f8ac48593137c1644a9788aa34ba4d1c1b9134508e60de82388a27083428944c1841e2e22238c07f152d10b604b84711aea130209ec097027a247a0a5c42d0295186e30d85768ec70c043b182750eb92ce605780c494eb143c53a4b33932e012c3cc482f905e2fc2598c167180d11062208d12965f241c476835511f12bde20d8a0e951b0afc50c408d8926023250ccd4915ee0f1250ac7a50096267a4b1c1611345214e1c78a18847b107c11e410d90a6043203cc25900f1233e50a8a8c8f171e2c4a048659322258c15f89808acb233c4328564919f31b458c829118dd219614e828316352146428821b042e233a428c851042a21924d7c4531bd1144e26f8b9286030c0410d851311a5214e59789af13a912a62548215042e214a4d7c25304ae26ba597c25504ae265a596cc91171d2c961c28e1e94eb137c59c4765893a385a2b2cb1f050e31c214bc4390dd2159214ac04b03190a3e14a828f052d0a7e3b28a7519122cb214ac297053e0a7414a8b30853f2c9c1518c8284df004c1374297964a0a7c14b829916650a7e597829f19152e3e4b1831713112b0e2868ac287af36241eb4b6796ce0fdc1fc8c6096cf30341fa8c12964b321464082a5164901b6033806d16cd2cb653a8b2c930f27c41cc8a008b4f114c2d348039006261c6bb8b1088b7116c62343d787ae31625c5c883082622024f5c42b1a6d261e6b78281161925be4f5897912de0d544c349eb9716374c1ab89ea971736e44e643d796260a1c62e40cd84ae03346eb423d893e18342f2825707ae11d465b4237846e08f25c4c4df0712189a5b7c0d3002d2da618f8e0696cb09446a649ad871203544d649ed878227b25afc4471af60fc25acc1491ad12d4e1f386a296a32bd40d589aa969f069c0d581a88f4705743f7406f8d461e8c03747518292051c3a84b4d863626da30ac40b0c290e76009839c8f5713a43d5440b8796102a237c04108dd043e259810e94d7142c535440988561022136c00d04d9026e022809a8063003c02a80311c59116e22d8c40889f113c5504b4b89de13cc0d04b498a1e049c18440c9824e032259bce81166d091612283931bc526560e28a40897f12fc4ca4b478176215a5a2c12500452d0e1078626881709842054b41871a143c6654b3f889232fa2c3c4490b0d2cf615f8d849677025c2be4b39870a140259bce5713ed15062a0842285930df427b849684cb0b2413280551c592cd60d08a8f03492b2e1c283b491d7184456588ea9657114c16e49958dd22652542ca850c452ca61c583ba9647083c080c057071e0402155c115055500de2878125006d2c8631b8aa08ec71d8c4318763043623322efc49d19d511062ef85eb0881084e47289190426221a11bc1af046d17260e385c895f7346c0478e33159126ae10789aa95f32e941a88b8895ef17cc2f64ae58232089a13cc11504f12afe0a68a6894cb112c70945e98bd2344a4d5c44b00ae069a2f4cae50bd1065e12c8196821b25c4086898a8db71b6c532817b157d12ae2238cb0883b104c4d542ff865615f2115cc5d181e0ff4634411f8a1e083467b407785fe01da08ec15d083608aa031c11f00c6047220bc417083909f604b827c883b12ac20e4a7b88a205da338c5e10ae629ec338441d88a2107257ac20f00ae112c0d44af3841e11240404aed86a22eca4f2c9e517e52b0e25d84d893cb0ff45fd49b788a21172406cac3177d0f1e01883c68f5f106c6254731878a0cd422f40998862026421884d509120fb2074c7af0e61039607489e4806b00d407380e5172100d601a80e316d1116e22d8c4887b70f6c40d8253101903a64db80e901c62d62572c56f030d1ba621086e895c7141c639446f807e01145af430b88a611ba0afc30b02bd2b7e10381fa958b09646a64ac386a20d346384aa986962eda1d2c3a507462aa21d2cbc1074a2eb255fc33b157d2b06091838d05552afe19c8016811b12440464ab1984a0d3c5d74a979b3e0b941f74a8f8056055a534c4a1012e362a52ac2cf087d293e10281fa822331ac0888c10947b010c01f8b6e8ac315840b64a3b86960d345de4a1980ae112c7164935819624d228ac4210a2908962b182249387127465d4467862e) (q (ReplayFast.packedGroup 6 0x1f6c42c813b03ce240c0ae80cf037606b411981211732025c38844c983ce20d442c890302ba1f6c06781bb035a06e411981210e222e64261c097027512f650a8738895f28d4570828715b10bd617a817688bb13841048e05004501be215806e887b138c548859b061e089c08a89c0886f0e2c39b442388ba33bc301846b0879101e19a83c487cb2ccc02589e687c71bec0ee43b3812e1eea1bdc25302b50dc62c18980827304e41f543638f061f5206dc4ff03f607fc0e880da82232d9c088435982c6279217cc6f90e9e1d2c319870a843b087452740c588a60e3c22580c485ef127c25087c684c3129459f423f82ba033a0fcc0970e81022e1c7820f00ae022c4d5415f871638120a7c8f7162d04ee44c8819038a053c4e5813b12ca272209dc13b1131053e4e681f912d210a40af814f103212ec44c8633139210ac21d814e83f3057c3ce814e82bf22640af89c9027704ec3c98449029e273440c84a10bba14742f68ccd078a35a44e581411361057e4958899042e24ac44c8d251031053e4e78d15113104ee44c82f3103104ce2288730820f051c3aa401f820e08c408381330276007c0f4815503822fac5eb8751044e164c2ca85730c2e130c23984ad029e023c0ec8826829f05545f58b95029e03a41b18794829f048c3718795012e209a00fc14f087209fc219813b020e07040f483f302aa2fac57e801f1572058c29380cf0aa6101c6168c2503f2057a0a7c1330382053a0fcc3590f29053e0f48c2a8277041c6b08133884e041e0e081550bee07a45f54101836204ca06fc58f0a7d033e60181b1035e304c2838c0a8043008455c40c58782015c17b830f020d027e0a384210bd1022e081816f146502262698c3c81070524733406f89761352036c215181900ee389842280271294107805700261f5c0098ac9041e040403e803b00ae0384166818107a6020c04489ab1a8e05440a7825b149a01bc11f840b04c206b40d8840f1a3e022c193827f086207a4079851111ee01b4294860f16ed022e27280891a8e26ac107801302020544564807d035a020c526825b0362103c2058b6915e610da044c08309ca004c564820f020201f402b84a50112096c13082f90766357c0fc8ad4811306ac57a408380262b24107810100fa00ec24488b50106022430a81310992098400b817b027606d468f846103d220ba044c0131592083c080807d00ae096c17c80df02f2020e24680131592083c080807d00ae26ac6a3825b05f22f6c06f401380ae0e3c1078449002631fc3518d2304c2020c0818b51029e096c06880ce8107004c3518261013e0dea009c01307c6004c43e801306e2015c1c7820f0892129404f81030106022c0698089169e2d84429815907ca156c24b84af099603121b8c01306e212be091838f00ae083c05b810316a2096c069885304c60c9a1b8c013095e048c1c78057041e21f404f810301a6020c42980c504c60dc2257c01307c72d4402b838f041e0f9c12d885f10a5004e091803b00ae0e3c10784a50026102c17c84af0ab60f8c25e4511962e183c5bd44bd82461442257c4e10ad602dc29943e388620c9c5a98b5086f7096c5a8403b824200ea067c30305f22dba01dc7ab019e0f9c35184a5007610c4406403b8f562b24107810100fa096c06783e707660dec1f184a50076147c0df8ac9041e040403e8d470afe12f424b81f9095d00ee1078101159201f4351857f007520362a0803a8f570e3c2528057041e112457a81211592040403e8ba5149a0fbc13187ab1682299411683711b45033e09080ce81e7212440680f312ae085c464487b857e0c2a406c0f30596255a3a6c4a10c26188c2718cfd022a1d3231ac80d011e18d4533480d871e015c1078ac90206045449a42ab811e0aaa3ddc49f1c411d362bd81f081e72124079874d1192071440640f390f603cc0df8037141e1eec4858179041607fc06a88de90f708442d6887a91bf0e4c502487b919212d442484a10c491eee42484a10f76232230dcd73028a186a3ddc4b5043616b431240f38f76212425080f31191203652089d88ff31284674847719a11e760f385b28f072fc4385477d947620323abc813028a1e32377c4130fd918e624e8bbc8c5b1bbc3ac45a392e6168a2fbc5f713c61ee22fbc1490ead126e24d85f71a2118762858d2c8bc312ec55245a3888e293469088228b070e640ad455f87160ed2298c39502b5135e25d84d682b7056c3fc444f8836057431c8d7282b725e40ad897708a20d96250841b19d9056e0ad89750a2a1fe20b5ccaf159a32820adc15b0f0621ec17987f882b7056c2158d1f12f5056e43d83c902b628a40a087f902d625ec25d861c82d7109c1b2415b889e25e43fc815b08a6347c22f897b0c0212ec2f08ded12ea0f242c1415b90f6113c29889110ff2056c0d981c512f2114c68f81e108be25ec108821b0c02180c46f85e10ae6157c5278ded1ae605ac24989750f06050459b444f8a6224442088427098a25ea0f0c4b5089e0782298c7f9094239bc43d4187828a061c2a1862c84b705440a7801684831d8c61e410b85a60a0429885a319e20904085825b07e61e723a8c7510fda05143be4c0f8842114c63c41a789e613bc0e081ab034d2cde2158a288f2b1e540a2881a8f371e6c1188b36981b1284185861319fa0ddc3fe4c07828a) (ReplayFast.packedGroup 6 0x10401f85e9094614340bf86150a960e0c1b786c30d4204ec0c585290a260e1c32586a91486333c0a1454b8c2a1434251854b0316144c1ca86468a97062c29483870c1e152c1ca86b08a9705fc1a98041007e025c521854b0b820d24556836f06f70dec35246158a1a128c30a86870cce010401f8a950316144c32046158c2a183c1c146158082010c0fa460f872a19aa2f4c045008619cc37085e90d221af436f85888bd31b8429a8653041a1b640118681096a03540208045007e010c22985cb1ba21abc108805703fe06dc5b145cb808a00fc0218a2514c229ba29ac6730d7e010401f8a94898712d42d3449b864e1a8a22bcd0703510f5e00b8e37146d0d661ac814e8627138c668857b038e07740a2877082172e5c0114025821600920bfc1e702fd091609a8a8e8463086c08e41078462041c4134231829217a20bfc23102fe1f24118839509860e0a0bfc17f08aa057406781bb035a30b211ac31308bd08c6286817f08aa1284371417f8a1a0ebc561861502fe172c218823107ae2612118c2310a1a0ebc2e584310a6108c628683af1586104426c84a7091a0c6c1ca88a90462169c4f942318422086c47a8205149e06ac11a417f848a126c22b850d075e104456182310862094429a87b70ed207140bf453584a2024c6c188c08463091430a849b0a1a0ebc2088ac3086a0f9c29a88bb130a08c43d845358a1a0ebc561843507a6126c22b853501260c1229ac50d075e0f9c122849b08222b0c1ca88a90f4208c60e2814504622fcc1488bf6848b185456186fb0a6a183c1228d5c8c1f183c30c45358df61c4429a8b388e23185456182448df714341d78ac30c2a10c437d8711048b2fa41224711998e2ce237dc2450a1a13045f488d68c2b0b0424d84570a1a0ebc56185cb0862185437d88a9132a1cd237dc32b01261c1c59d88828c2b024c44e45cb8936115c28683af0822172c0a487648b97126c22b8ac30126230224dcac31052185c2868ac3024e126a261c1271b45126e1cc83b5070a20ca22bc08f08ae185424d44578b96126c22b8ac30c1e0e5426145cb811e0322261c4c30e85126e22b8ac313762b0c22b8829012e183c39a44578df6143426c848d0936038411f81bb036606e40d68a4f08ae172c10d8c208df71bec3888725037606b4396845788ae30b2392c23f09351c4624d850d041a1c2611f8705837206b411a46fb8a1a115424f86e3875e10446764617872a0e0a24dc6170c1e1b8c04b870109360e54382449b8c1e185c37180970e02049c24d838507321c0a371c08f112a03242f64617811e1f2430ac39501920e0a307c1211b4517b61ca813a8bd305143cf45df9afe2c422dfc15d11151696229851502ed163e25d895c8267106c0994565860215940ad4583871a2d0a2bfc4ef169d15ae24e89ec8ac336945f7455b88322d32010c29d004114ee1e48b368a531384717449b8a160db41da445d86da0b02205c2091c810fc610481fa860b12fc1f884110942347c2ee88870c0210ac182888287e314a443c840b07e2004c3af814508ba126c443445d8a1a14ea205c52910f2102c1f8c6ff012e29a43dd814104a20fc2205c52910c6111c009838f0ebe07040a288eb109e102c1e48d1f08ba263c5db440b8412004c43184470816128409c83eb1c6e341474781fa8a5321dc29486ff094217743008d1f110e156c20d8883097629ac43f831708c6114c442455b8bba18042ad8425061e2a422adc87708ce21fa294c529012e21e2294c4a10c1a17c428e8ccd0bba18dc53381dd19a2154c427814103861d7c68f8449040e221c29488848aa7128428e81451bcd14ee00987490ebe213c0c388848a532b3c4d8888289ff073c59a44bf910225ac25f898b0ffe071452087250a6225f44c144ad9176085c4a5446982ba116460d443b83ce135a216c46913dd0f7e2f38176870710b441f83df0fd612b425d8383082210ea1c1cba1070512b641d841b174205dc39887cc87bf2e841ef442d884e10b429d42cf944e33bc16785de885b12b441243df8276397c31b8e030f990e0e22f86011cbe04ea1b3c40b10f908c60a285610e11033606684cb0462240468f8907086216fa118c23109fe241a0bfc421029238941ef40cd870603344838367103e1f6a066c0cd120610b41c187db10b205fc6b4442d885223821c1c8e108521f6c0a085290706240c1e481450ede2cdc68f890687071f6c1c1813b093e14a447081450ede004c47383150c3d0e0e3ed813b11c20e0c1ab88f0870704ec388809702820e0c0a08711085a241c294813b012e154c2ad89b10ad6134c48188e111e209d45d3456b920623844788275173515765ce84d31751156e2948449028a1dba2a9c1410e2210b448385290aa60f242158d7d07da111c46b455382761c4404b8903120a169442c4383827614a4470838304a2094c1f888e6870704ec1c18d00885b04ec1b38427085a1f6a29fcafd09a62c22294c9010a5208c4483416d829205b4338855c8a5313fc48045119b022d6227fc0cd12061f6c1c18964819b12ec26580cd1531132e46a88cf0276132624f8cae819b23c409d832b0fb60d4c42c80cd011e38ea066c1e70992132c478836f11c204ec3ed80cd120621640dc823e899723c4264836f11c2079c09d87db0996033628684d71a6e240420880cc8997))))) (q (q (q (ReplayFast.packedGroup 6 0x10a40ad41f5837206b411941f388a618920c8c3ad04aa201a0c5c14505290616203855a8307247c04b8df48113022461f4175828226820a3ca01084222dc3198a068217042c411414386de05fa09fc53f160d0206104808081db046456e40df983a060c5f540d79662311a04ec421097d022e0df820b0a1a1c1428d407188a61d3a02accb30c02118a022c05710ad010e0e183f08083023c045403f893e138a003ca2b153e29f4291813e800b204c37c804b0eb1000668f8005028619a433b80010cb200fc30d40058002001c32a80050002001c020865d1442153c2cc8ae4808305d4285800700020db432b8007000205d4733855902921aec037865e800f05d40038141028a19940a380450ad219bc4d886bb143205da003c007007e010c0c280fd0b2e0a6c3324007894236b2002c00100e218fc29a86448003001c0008055000a04ec3658041008a00fc50e85d30aa2290c1c14001800a01040228043013a00046ac8005008a010c6dd86cc8003001402a81750a16035c2fc809d0b7217ec2c685510be201c422081430082010c06f869914fe000434586a7040e2e3206fc0d70bf217442f58041008a0de4236861281af0014022804314de027636783990d8d015600280710c920e643234007800a01c400383930c91001e0028007072619b435980971bbe19f2003c00502860e4c34c4005800a001c022804314de17ec2c680550286144a02ac045008629bc2f8863b0bf616340208a7f0a2e19d2003c143000a01c4020803f0086193c346869d14fe162c2a7866102ed00160ba80710882081c02a80d70322001436a838503163812002c20702ea01c42208045008629bc22985fb0bf217c42f985510b7218ec30085170cf60004325850b070a189c3b3864c8003001c00280010082011401f804305b22a7c16b82731b7603b418a825d01be02720c8c1f30b96064432141f38c9e1aac5108a03146106460228043144215342a885f10321035e02a820702861a74349814300e205d42208045007e010c53785cb0bf21a6c2dc850b070a0b5c16c8627061e0c5434f83b080ab050c022804300aa1a7453785f104e619a202ac175070e01c422082070896381402a8491067207cc022804314de17ac1858dbb0c26084424f80d7116a1ae202ac38700e2110410381750896381402280550a0a0c2c32786d5023233545104055870e0df40ba80710882081c2258e0500aa07ce36a83950d8d01561618387008a010c5378dd108a617cc2f582110c02035c225805503e60bec13486390c2507ce187846282eb1b8402280431a7e1284339407182ea03f40388a9f0d7d05d603881751492198a0bac071008200fc02181f302ea035437081f516b606dc2298b6283eb07cc0ba80510db505d603886d302ea0e442e741f380e21a4403885290a9505d60388041008a0dea038c14312fa01c4011807102ea19741ca865a82eb05d406683950d1105d60ba8041008607cc2c480fd14910646222846b09c505d603885e9072a010401f80430d36132c32e817514fd01c60c881f7007e01140218b7100e206d45be4071808a07dc01f81910b9a064401f804503ee01c423781bd16fa07d466d8b570bd20d445c141f780e207d40c881f704ca00fc02181bd16da010c01f882b19b62d5451e83510bd10996038821f007e06440218b730a0e2db20fbc07103ea06dc0da83030322010401f85bc80e30644020803f008616d4163807103ee06bc6a34071972e03440c881f5058e17d4009838f00e203dc4d5896702ae099424d45f5808a00fc021817916e117362838b84858f0b1c022803f0322010c5b881b516fa07d42e6869b042e19fa163c2c703eb0644020803f008607d406a85b582f22d6a0fac5b5002618e42fa804100861a340fa81768b6b0644020803f0086186430a860f16b606d45ae85b50ca5183e30c860f0c2b010402184cb027629fc24f86308bd31a5c10a86888a271a0c35e86688323064402b85130b9b18541c986a6832317341c485e90c82014402b804100861b6c30c81910cce2f240da8bce8ccf0c5c1ca86a48323015c0c883170ca7085434241918082010c5e481911795190617083808c330104021868303ea19a22e6c0570bd2173430786158b96353a307c5cd01aa16d22f4c04500861a6c36a8a6f0be218ec28b867e8b6b0104022803f008628942da8cfd0b961a3453f869c8b9b010402280430d261aac53783930bf61a9c2c680d514fe1a122decb5d0a0e2d8a29ac49f1b5905d62c480fd0311050e0a18175091f0db40bf444181ba123a0bac1750a6a194a0bac6e102ea084402280430d0212d46e841758ce6050c1c680430b7a1a44270817504c21b74210814908821b820bac5bd0d22050c01b803f0086198c0a28175038606ac52745bd8d7a14a62c483918be2010c0228a6f0dc10dee50e86be82870104022803f028614a41bd86d30d7e28742e685d3199a17042a886730d02290c3298d730cc60e440478aad0d910e460a1852906f6048402280410da61afc50e85cf0b6e00fc56483908a971af43394391944a1aba1bdc37b072a1b021bdc17f03160dbc1a9850d09460104022803f0a96174c2a8858d07221af42f483990d6216f4521837b1956191a1c8c3910cd517a61c886888a9701040228a1d07221ac2294c1430a271b2c1cc86c28287) (ReplayFast.packedGroup 6 0x103c0f48d57036e0694170815a850b12946d38155029a13dc27688fb1b3e02dc09b8d47157a0c9204ac259029a02540588a5a812b05345298231055a0a14531809514bd0a1625282739b4e02ba04ac34b012908c60258a6d046109c6019814d094a13e427a815506be23bc13882ed08ad09660a68a9c846312bc1188ad7145d08c61428293145908be18784991521056e164815a84270e54505414d835a06c423e8481029a12942518db4839b347c23041cb835a033a0a6cd1f029906361ca89b8829b1294240847d094604044eb814c82b71294251879a829b128c22c85ad15d503f62298a1281430854311404b81420534247814d009602840ad821301fa1c5c04588cc81fb084c0ad80a101fa06340a6804b039a022c0e58e670dfd056e0ad821381fa028425d818d029a142c0e5836d14d601bc20884bf11d6210c48b415b82b607360c680fd03962334733884e82b7056c0c680fd039607346b48862839b33340c684a10a39072e02580a1028205244d884be82b7056c0c684a11cde21e20adc0fd031a1284050814d0a16012c251815b097e2afc73783b30ebe0964523838b10ed056e0a683030141022e1c6808a81fb03f444180fd122a25b40c681cd0e4e025c0e5815a839b05344be80a08397085c0e2832b03b215c42bc810f0b8a0d0a0c6c15b0fee05340c68385039506360c687e11bca127c050814d0a160db4542418d81fa200405084bb12b60536050814d031a079c4f584bf0a2a185c0ad41cb87321fea0c6c18d0a62244a08dc11b044d06360c6814d042e028402582230bce164c2b98b89097e26c40a08b90831b08bc28a87c2829b03f4298898482372e242c9408189c2020401140fd977e2f0a04ec4a11785022e27081ca8097022c0bb808b0f86012c2f387e08117012c0458515097e13f427784e709f6189c43182f30ee5022e28a80d1045d01ee1e082ce8097012c224808b097d012e02584ef014201ec04584bf110a1e1c227843b1319022e28a807b82ee012e22980a103ce012c27e84fb09de139c050808b097e08bc31384d708b22b1c03d82310095022e02583d301fa1f0c045809d0ebe2e2c2e4408b8f86012c050808b0822210a07ec04b03d602840bf80fd0896022c20884cd1086046c25a85a7031a053207ec04b093a0f4c04e845900f6104c21a8c6a813b028469b8411013e210c3a9407b839a34ac3c2404b809601ec20d88e3042603f4224809c8427111c04e40fd8f0a220c4008d730aee03f4050817f12be062c393836d004501ee02580a108221312025c07b045e12fc22384fd09de139c27d862708a602841a087530fb21fd422f86030bde0f14400842b04261bcc676804b00be292a109c44709fa13bc27384fb0c4e2d140118323076d01ee03d87c31bda1794139407b80f6114c22589930ec101ee050817f06a6084c23c81c50fea01ec3fb4213896a13ec319821308a6064454942138fea0aec15f87fb06fa0ca40c8856a831b1874050418990162fea0a6ce9b0705028668f80a1100903462508e6e81430b7c48c80a104260b2a050c37105b21ca40a684a10c56176c068838901aa02844c48b2d110e0d7404982ab0751028616c8729029a035436d80a1158105363c4814505b21ca416f89190942138c68b8caf194215ec472821102de010c0eb40d185b21ca416f891909420c1447284e30b3615bc0a680130f1232bc1138211022a0344047855281a308241c7810501fe168402380d1031206340b7814113fe168a0a6c2df0942246416c872909c615bc2cd830511ca082425f837b0f1205341138bed031a045404780471b290dee25082d90e520b7c48c84e30af6166c57d8886860b0b6439482df1232085431a87790f110b664b8809705b10b7e40284a109c615ec443880505be1ca448f897085bf0b7c298898885bf201416f88e50a1e26440c38789060a130412e886506f60844185437b8a1e05642c14305838e12fc374854485f712d410d858516410b7e44382df096a0844270850f100a0bec3c48583097e1ba40a48a3913210bee44382f310090b7e0f181250a1e0e341da82d106e10b66049888685af1bf404b87c0858f29a438040df81be2dd211cc1b1047108be18287c283ef07dc49d88a9042e0b2c41441f781e608bc0a181f6845f0b1c16b822f105212845e987a085af27a407982d717d20e4c4f042d7937627cc4ce8a9f0a462caa163c48f01e508be41481c5115103ce68f80f283970824702415f85b2243c16b892f058e24cc251815f125a0efc17d850b06f611540e5891b07161cdc16f877482bf0b5c497886702ba057c48d82d7125e0b644878a970c0617bc43384b708aa1064117892682bf0b5c497815f0eea219c22787e482bf111c163893310ce0b5c49782d9121e15041bd820702be24c40c2813a86f70b5c497886704622342163c2d7058e24ba16bc2d71a3e24ca1bcc14d07b10b5e16b82fb060710ac25d8a6a85b3347c499892705b2142c2f642d99a3e24cc433892705b20bec4b08369125e106c1cc8929070a0ec4187842285f717b449342d988a624c216bc92d0a2a1f92163c41712610b0e10881f084d3334423c857c84cb1e8c3e040d781ae2c1a12ec38b04ab15041304233894a11c208dc21b0fb10006000811a8073000401c406580020192004c0010011015618b805483ef)) (q (ReplayFast.packedGroup 6 0xa7e68f817711962ecc04940559a3e09640bb8055094214746668df280ab347c0098bb28083347c0208177176629dc48640419a3e276c24f890d00aa09640bb851d0c26333467e804080ab347c12c803114220e244ed849f121a26cc18b812102ee1474666829f008e35345628251006e038468f844902ee34cc2d68054853f09641058e0d02090a1628a8036818f347c0638749006d09660bb8d1f1196347c17987bc84ab347c22987bc84a70ccc03b40fd88aa03f2114c1b302c206e44ff42218aea1cca109cd690c220f8a039c38b00e5078e14f804a83c3114c15f8c9b08ea10fa0d1c209075618ba0cec37d00ed064e0a486f8821b10a402540e184a6012a034c8ed14ee2082026c36902fd00c622e81a303c200c402680639a3e0432026c1e1034600c4135845d024a0e341cf818101c20884374843917c62b6c03181930aaa14bc0ce8b8100d2013400d8b26833b067461d41e1871a09520d1c36b0581066e1ab804a806f27c44c382130346254c28780370e96137c093819b0f72061c0f0836b159507864ea810d076621120cdc8c5113e0a1428e4037806e068c4a9411f8b3600fa01bc25910120e3428782ab045e285c2298037118a21140e2821103c212d4550863b0a46066c08f82c105a2261a0cdc229033606c422f816517f500de2878125071a00dc0f1819d168e0ed2155c909142e08340928845071a0bec4624285999a35cc42242718942184a12cc8450f720bcc46241a38346085c46241a38446285c2c88c99154212cc4f8418788960e2c0c9411387c2030a040c1a30562012a032c7e700ca145449c4065927a020448e815f00ca24dc18b8a9f0a46114c231406584c6020448e815f0fce128449e8695153e17c42918065060607da040c7e70102096438c4081888e24f4131801301021ddc0c388d280cb177431b8453167a352420d861f19460af416e83190226019212cc15f012e0962020c61114ce050402042639a3e24fa12cc09310d1006600c8a7484af00645a0424b80321f4a123c0190e6d01ce00c8072847b00641254231803227d207ac01901e901fe00c807e845f0064523422d803208b20c9c019197d05c600c85008187006424b4045870e01da018c019071a0494287820b089601144fa8057164629d4018853702ae2d3a04acc5f02ce2c3a03bc1710186025403b819312fa25020c9c171018628220c1ca1f009505c604a80770a1a083409081e7046d05b6401804a8187060c0b6809502e220c425d842b14d6030a0c1c16d106605b42ac87ca82e3060c0b6c0d1012a01dc4be84c7115d056620c804a828f071410b8520818b10840b640959a3e20dc0a38019018a01dc04a844909c205645a0879682b3251c50384530e8a22da04ac01911fe281c41b8811018a112403b820f012a2694309851d19fa3334528894708a601544fe838d197e04941618158818b1eb445b82f3106d025604a8a01018a098c0258429138e127c1cb8a06818b281c2298077012a28044b980130f5a03141de849307960f3420589c711fe127c0b88ce8818b006404a8a01088e0fa42088a0708a601dc00980c509c2008c5a0894708be17fc64c8517116d031647f8077012a280400987ad140e061c41b4095884201dc04a87ad06f220da04ac0c5140d01de68f8077012904ce18a804a80ef04cc03b836d0a16064c25085150bba22c4300806f156622ca0dbc2170ae6164c40b407780ee03440c9c0771a3e04cc41b850b06da1f2c0c9883100de1564419419380ee060e3e5849d1cdd01de03b886b0fd2071438d8a4102bd05a612b804a8267060c0b48193070601dc4a0813313ee1e2c6924133870606dc6b48d7302821e9c29d89fb026627e20dbc077128215cc2c9878b0445064e0b480c301a201dc504416982d201dc3e5886b115e061625080ec830701dc40881691a3e22dc4a389fd0232389a0b4c0770e361c0c2f3873c829b006421b40a3829219c204ac837116e1cfc4ca89c680ef01dc04a88370e7e028c03b8095106e024c45b40a3812e271a04ac42700ee20446e1407782fe0db403b809513be050c025807703ce27ac1ca88a303ee06141fd409580ee26d40a1804b02fe0d4c11e40778286012c1c1873b115e04ec0c189dc805b03140634019832613d40a684f9094a00641178155166a00340d2835f1b4e05a41f9809509462abc5118a87066206dc55b843904fe01dc5518aa7005a17f4555805705fa028c2d78a530a5a1ad203bc3f3029a01dc5534193812a0534252823102aa04dc0c9818111de00cc5578a23148a2a8c1698299048d08c600c822f829a09645114169829a1294251843313ae2ada00cc169012a053427c84f5156e2abc553801904e2053404a8169156e2a9c55780191502129425180259a3e17da00cc14d094a128c1178519048a05545518019148a06040124169829a288c04a8aaf054a012c20882b3029a05a4117c0330a3102561188095045e05340b4c169150109c60d981a084b32a040a68163150d08c60a68a2282b7114c4ed409584e2053425284f909ea056c04a41b7829a08c204ac095029a06dc118c167144506de0a68a86812b053404a8ab682b704d40d98b3502a9025611884a509460ab42198095094a055412c814d09f213d4142815b026a06cc59a415b814a0534240847d090a13e425184f50906) (q (ReplayFast.packedGroup 6 0x8242298019089201c415f84a10a3a18ac3098ccd0ba217ac21f8ca708ea11dc0b78c9b03ae032c0a08a1b03fd02961c480d5041201cc12980770922093422483d704b60f1c1f7409f80e60aec221407381aa0e241c0407187320d72031c09f055901860cd82fe809b0c140ec40258a2a00da002c2ef000a01340128259011e0c543c8850f024e0c241bd836b06c6071403185150a3a00dc66680610892075c0ba80f280c70c5417083291ae6150c14a402585de00140268363004a0fa403882ab1ae633340314071800a01c424f8097009a08141b581270a1e0c741da821105c6036a038c00500e201341778363012e0cc424f821b063901c61778005009a00941f482ab180e0aca012c005009a00640128063893e1472012c097199a001402682ef06d6023c01281410326075401b8449134203cc1b180618b02057425b81e5014a355a012cd6906c500162478061004a001404b837b0716049c2878063061e0eda002c48f062a00141c3832b00c20da4177835300e232dc187825102d20a64140803716be12ac3898b0280e3123c031c10d07b101862478791007704cc0868a90804b00141a982ef091e096414f832b004a01841a14025891e0bbc155810d0076061c012848f040a2fe417c406181c232da002c2ef091e001412c806107160d0c0708133070a043402082d50c120d12030c1270a1e0ed2012c2b3180e0fa2002c08f01920bbc247810d0f220d8c00280250032025c1bd813310b60102012c2ef091e04343c883e907ca186c06e4005800a123c01282ef024e00ec047850f088e061c5af8b2900e60fa406088fd077203940a2809e800b018c01281270a1e0f9c2af814105de123c038809700320dcc1b4800500c203841918b7e80e30bbc1b1879115160c52031c2ef091e0d8c3c8806300e22a2c00c407180c601c4177848f06c6043409383e919ae038c1f280610f522e0430d8b87067e0c52071c50f0abd018e177848f06c6009408687910076050403183e9028a03741c5844716be08b46be826d12c503761b98a9080c701040c38261003228a41c2809707920dec54680f2804b123c01b802505de123c01b8439021a00ec1b1807102aa061c00c80630a2101c60868127011e2f4407182db178d00ee01d82ef01ba104c243808f12b6049c51f8399053d00ee01d812705de0374186804d09d6143c2b680e300e208e413b403b85de13a424384e70a1e00ec4ad8127052e383c47e83b6807700ec177c541011e215c160836b0a1e0e3409283b704ae0bbc191437382660da2194c315028a0b8216dcad11aad03be01b80258292006401240eb88361084460406b851a319202fc31505f60bcc170404f862a0064002836905520ccc15682ab0c1a138c2db855101de049c02f804f00d6038202fc30f00be0b6c070833f06d62daa04fcba1013d013e2878127009e0edc1a983851b26170c2e385b70aa238ac1bb80ea863b184c64c8329096a2e8428442a9995e085c194427f84fe0c7201ec27f0079012e154804a85030a04025428b8516012a144c28900950a1e143804a851b0a3402542918522012a14cc29900950a96152804a85270a4c025429d853a012a150c2a100950c6e18d804a85070a0c02542a38546012a153c2a7009509d613a804a86b70d6c025436186c2012a19ec373067901de1bf807687030e0403b40d581aa01da19dc33b00ed0e261c48076870b0e1403b441389be01da1f2c18107c90976103860680332e8400c889f0c1a2aec30241ed865612cc2ee8a9f195218dc2f881c3081500660f68329040e11241c3840f00320e6403b4019808200642f3833283db07b426f83310f22103c1c28261082507b618a879104ba0da403b8331153e18ac2f885d103d9104e528833283db01045d0887b03c207b4653425d9742103c12e807706cf0e641c3425d84ba0ccc3c885dd0c020e1c2598625042a0cc459286ed06cd103e1c18395070d0f663c88a90813f0f6402083310f220c5404f8007006e0da42238ca119da2f740a084111afa03ca205c679159a2a82157c41f00950a3e157828f0095101e1c184cb01d2345a182c1c7038a0b420f1c2b503c501e6196807881a7081c27f405581a601da020c055008205dc06883048327347c0c943fb9a3e295a034cd1f00d1056e68f815a806f347c01b40059a3e00121b1cd1f06c501c668f80708627347c18943f19a3e12f21f2cd1f07c90fa668f862c85f3347c17c43e39a3e1d5a1eccd1f0bc50f4e68f8af6879b347c59743cb9a3e29e21e2cd1f13c50f0668f8620875b347c73c43ab9a3e19421d4cd1f137d0e7668f88ac8723347c47c43879a3e20b21becd1f11b50dee68f899686f3347c44943719a3e1e321b4cd1f10250d7668f899e86af347c35643439a3e1caa19ccd1f0e8d0cce68f87f28663347c3ef43299a3e1f5218acd1f10410c1668f895885fb347c43a42fb9a3e2282170cd1f0f310b7e68f87b485bb347c3c042d99a3e22fa169cd1f0ee10b4668f8860859f347c47642c99a3e1a3a161cd1f0ed50af668f87228567347c38a42b19a3e1e92156cd1f0eb10aae68f86f8853f347c39c42859a3e1c2a12ccd1f0e5d010668f804104b20a7c0188de080ab347c465404182ee347c142804104b2015414f89ad073a0aac09881510db50aae1c480d504160f1c1bf833907ad) (ReplayFast.packedGroup 6 0x1b624f8bc303ed002600081430002123c1c18009072a205201fc06b161e01ac01f8c5e80d303544a14063896a071410b814702ca089202fc001097610ac6b1405d8166058202dc22b069a2aa202ac39503ed013e5788b0f029e01361a781f6808f011c0268b1b053a31c2026c283050e2c7a023cc6f16320a446364045961631441488c4c808301ac62f403f854a316a01cc0cf012a0c9c035403789420c6c548403191822104068894e8053024c45c4027870614543a0401986b61fc2007cb1318b20a1c62e4001801e00640008062804b00140924001801e0c541c3802706d20004014819b0306038454186008003003c18a802706d200641c3832b055a1e4400081e10a3a397c0128bc302820f142e08601000a03cc1a3818304a2052a013c00f070e0c540008025000a2d240304025801e103a00cc019001f00940188039001e01c401b400f8072009425084e30af6003c09d8339123e0b62007c0410942138c2bd860d0be2177431b8001004e081401c805b024e0e541d480970726076c0a0800e804f00fc01c84a105be2a24013403f807e0bcc17d403f804a154c04b81e48073000401c820b000a12842ee860d09c618dc2f8857b0326013201cc001000a2fb404980e4806312840e3803109c615ec0ec8025000200141fd4031804a071c018839514820a7a018c3950751009e01282e107d22ab41584025807200040138031004a03341ca83908073000401c80270062345c0778013024208340a084a109c615ec3098cfd011e00fc1c480ff020a07c402a804700a2086c52682d906f204c418b8b64807f32cc31b839305b212d410d8aa1008100e600080270062009401bca7703ae01a2013c001004e0324014805d000a04340a281dd046a15ec01f815a804f009c0008005006e0b4c17982d0806f301c16f83950561009e3c88312803f127c19584b308f500261b0800782d207a2000c0070002017c15e83330796127c271857b0aa6222416e81a306f9000602f8001000e007c004849f0551002624f804109c6163401b8453093e138c2bd809703ba18342f88551007208541648a41076602440e487f908ee009c21f8243013600242a48567025e29c45214039893e18942398a40806f01041598343042a1ff4036830b0196011415d8380803f01042298007093e017c2ee86010002117c208810d003e00dc14f8343072a147c18f83d2806f001c24f85dd0c02007c231845f021a10442c98001006e0d5c1ae83950446089c08b8038803f068c00f4037863e100c0a08a69081d001e000804100be057c12c837b08a61ecc01b879119da03b4208810d063e04ea000c0410002114c00381a305c2017c12c8791065216a2003c15f059e0f042168a508003010405280c70002127c2ee859308a618041c88395019a060c113846306d609e2000c0c7093e32bc063804108a6127c2ee86371c0614742e08ccd043200042078367009d00060d182cd00be001c065800106560fc454a829e8003017c54f85f1093e17742c98185093e339c18c8311044e037404b83ab000103761a381d908ee2952003c05f03460b0c108849f000e05bc101817503862902063c0a500be0df415e81a305ba00fc2b7818b0665029602f849f0a3a333452882bd11120cca04fc1d500ed00e61cd80390b7609fa02fc05f008203740e680a5018e0f54020820900ba1284229809f0bce0de41ce8007073218940b780d51ce9027e02084530412019454f83990c4a17c406a8629013d07360af85e705f5017e06e830503a2073402f81ef043a2174161421d860a073406881ef89420b740f7804080bf073406e84a100be0bf425a862508a6010202fc1cd03a20374107805f0e99074606e837d01a20b420c2c18503a107a61578bae83cb0bcc14241e1855a16a415541d7879a09a20eac44909220cec2c38248826b2cd409a8b4a837f04a405f406b80d60a4c1458b1080d701ac58a41a1833e2c341468c54833f0a0414c8b0e80b700940ea400f8346009410381bf02f208740d0823b033e125427d805b001e0676162819c83ab0ce40e8c395053d068e00c81d1040e068a0e8c15f01a20bea0d1c025093e184c2f585dd0c6e00640ba8097032733440938040830f035403b4175850a034415e412788ee070c239840a824b0c6c1c140e796f22f340738b9c81cb051416140e398ae2c441438c5a809f0c541c3832b070a1e4418a804f01bb0374199404f859a143c002857d06a60ed41608115009d03763c882a880e30acc04b82ce80bf0e341d683888053029402080c700ba00943c880290196035406e8df9065a017a014c0a509f600940d1802900e2070410480c7008207a43038beb092607440e7832907c6351454f83ed0296308c2f88523082226640794029841200940528023018e13ec09280e300522832071c0250046001402e80d50aa60d9a06ec37905e60da2052c0dd01c6010427080250046095c24f8613193203941cc80a481cb0e641314071819201c40638025089901c6270825700e1031e2778025018d0176012805d05ba0b0c06882ac80bb032446e830f004a032428780c706e201042708257024a017412a80cb01aa118c300847f0be60782071c0dd07320ea206ec0d501b70e2403b820912fd0326012802280e3007c012c01900e20092052c517073901c605280410026)))) (q (q (ReplayFast.packedGroup 6 0x57e305800082bb0dbc000415b86da00020a7c3af0001052e26a8000828f134400041438a16000209bc4cd000104c625d8000825f001438e412b800a252a092c00512a104860028720823700144aa4119800a21ca08bc00502bd043e0028920821300143f14105800a249207fc005124503de002871e81eb001437340f3800a087a077c005129103b600287ee81cf00143f640e5800a2532071c005129d0376215800081b710bc00040c9800a21c2063c0050f8102ee002886e817300140e040b188620002054c4d30001024626d800080fb13640004075800a1dfa032c0050ef50166002886c80ab133c0004035800a213200ec005003a00d41ca8064806b007401a8217072a1f2201bc00501d6085c37787ee806b000400e803500aa2e8c01b859f00b210c421780a5072a0cfc413859d03ed01660488c74806f000400b8c7309a60dbc0868c74806b015400e803700ea0e545688005043e06d400b80b5015e1bd441e800b006a080402c4075800a06d410f801d041202cc6608495012500de00e8075006e0014059821e806f015400e839500fa001437a8065006e36346c3407d800a0e7c0948353018101d600e807d072a00141cf8129043e07ac04d86f502322f145d5839300e901f600e8393000a036c10f4055800a02e403e80a900aa005c10f81eb016e02ec058801d072a0e8c1d28bc500eb042403a40b98726007203ec00500aa087c00e80b3002e01f405d82e5010102a602a8017017606bc6204075815201d42a340a5800a23640af409b800a019202ac005003a005c05d80b1016e029402a809b17820e4c05c87c103be305c0d68c4081732f941cf821702321bc410480d501ee07fa04dc001002e015401e801d06c202dc05880bb056e10bc218809b175602e45ea81ad17b102e600281df04ca046c3e7409b8746007202ac0a5002e02ec00e8c73012231d402a836100110156000809b086200bc0aa835f00aa055a059c39301a9029600b80b7003a02ec0338bdf18e5024658e81670121026e58e8bfd02c6024661881ad182900761c18001003a12ec53584110012127c548401d800a002400e849f012232bc3f74091803a0474035408387160ec2035c0050f8218f43e8401d8002002424f836d0a160074035858f17861f42035c001093e0db4285817700d61f4425d806f14d61f3c208807f82d2270a035c15917cd0076000800500120db4285821700d6007425d806f14d61fb4208816905e90076000800500d600241b687ef00ca066c00e406b80020db4285858f0012127c0028bc30fdd019e00283cf05cd00f6002815f042e1f1a00ec275190d006e1c283b0802f005c01e8c66802f005c5fa801b000201ac00e8431085e00f407e8c66807b06c46134017800201ac00b842f003b319458881670039005e00b8ad1000201ac6d2836f18c6033c5dc834d08b207dc633815d0dad005e6138001000a01ac2d9836f002e00f46d280cf09b6123463281c10362063c6338201035e0fdc3ae8c4e807b005c6328bf502ca00760e58c26802f000400b8bf500d610c42d9845918ce03f400dc1491741005e000806b08620d7c6d38155003a005c0958137183e06040358bcd1622309c0cc81af16f2313c033801b02e614ac01e401d800201ac1b78c63179a00cc015802f1622315c5bc80e7173a019c00e406b80fe020c62d80e307ce01aa041c07f0e1a05b203fcc270bbe072a031c2f101e9018600084cd07c201fa00ac01500ab38dc0bd8ade809704cc4074037800a019473987c8801300242f680370f8e012c002849d1cde057a025c001000a057c10b803710360c0c08e881c806f002401b805500c20014000815f07320e140e282170966142c1b683b1036e0ed41878d69022a350c11280630b2a16440ae81630b0216c408789d10f1e25841a8804a80c30004181800502be26bc3a24055800a057c04180378002128428a889b06062f0c44e401986360062004c00502be22540688814800b00040f38001091e001400488a500aa15dc29180608013000401b848f001205fc1a9839504d204ea002c001012200dc2478005001205fc1a9823f03ee0e5471e813a8123000401b817f035a07d405c8b9480c300040a1800503ee056418d89b7115501561ca803700aa031c44a40559a36002201bc00100c20014048848f006e082c2868705019e26f402a8001012200dc105850d000a1c14030848f019e26f43848095872a1c02048c001006e082c2478009012e04ec1ca8001000a14340fb8709112900de0048091012e00da048c009013a024201bc001091e04ec0a1810d006e0022048c00500c2002437582f30e0d001600089eb00c2024404a809b072a001400481f90275025628a80088123000429c8095012202cc18d80c7014902ce0008d3713d601840bf835317ea2e4c2ae4091800227ac004814901660244063c001001205fc1a98268812302440c6813a81670004004814913d60184002809b0166025c2f640b380020184004814913d6001404d83950e810296247813a8137088400440958002123c193406182420182049c3930712061a036c4b1096607da030c0010a1a083411b402583220f6a004c001028600040368009081218e4413881b021a01840128a908123123c000407188120002036c00100da01c440a406d800201b4038c48f0c2d) (q (ReplayFast.packedGroup 6 0x10440988115041e091c193823d01b2074c1c080f3067a030c1de80410efa002404d800101421c3a020c0a700ce05ec13e8184807f002c05b80b5002a036c06e8147015200fc193838b0082091c079804703a20794053806702f6025c57c40418016005406d80a908222b9c044403f802a036c0918326802b002c05e81310296050c00a812880730e0c5348026802b002c00a8131029613cc05b80b509e200e40d781ab020206c424983c915be00fc06580f10afe050402081850a2a019a020cadf0c7201040bb8caf181e039a020c1310296050c0208d03072a145447940418706064c68180cc807f040c028808c807304c40a58015007201c40074039801602dc00a8131016a00e40788051011a103201cc131029613cc00a84ef034a06cc20683c90262052c279801509de06a422b814302ae00cc14782b5064d005e02c82f300c9005600a82b7002a04c40a58143022a04a4192851f0c72008c0f0839515ba026a00ac1310296050c19380b9002a005c62182a71609005e15182a1161100565838c41054a311a006c3170211001e0ad81e280030004006849f000e066c73787c8801b3934000c00d076603840ad81430002247c2b98593002a0e2c0db40158396088a000c00d0766038424f815b021a22341c58000801b025c00d400b801605740068039002a10d2006c00d015e002c00b815d00be056c1378327001605740b64017801a005c0988039080a14cc043883d018500e6005815b02ba0c9c01f401780ba003200ac00b038e056c0068327015e021c042803f02da04dc0894011812e0022006c00b02ba0032007c4f309de0132006c045002a00440078071001604ec1c18353001a00e419080170266266c4458041134d00e61c7800b041e112c299817100aa00e4026c1b30269003605c8155001901160078045064e086a020c169112e2d6200ac00b02ba005200cc3170f890056008800f00820c8400b8015019e06e40d6822900310106008800f00160104125822900c10106008838f001e14cc00580f3009a06cc0d68da51a8e30841938183030205b40ac80df05e2010402a806302e203e405f404d8a66002c026823100c3015401c404d80160d4c05c83d10a3612e421a83e7027e30941438c228033005c18d819318410056099831b0b7e26a2008c00f00320114086807700fa01340e38015008a043403e800b06a60c6c0cf81a1070604ec6de82e502820044030816114e501f609881c10792037427784e504662e7a00cc00f008a01dc004800b06a609a4005835300320e0a03bc08f0099016e3e880970e0d013600781be808b05740054019803205a41a485c1171d006e0b487ba80331bdc0738019104d00561938016801f056c005c00f00160592007c01500171044005800f061e2a6c548401583e200541a5801b037206ec0fc401b8016146a00ac00b002a07dc6158c2500160fe41fa80cf037630b2005c00b0171003e00b81eb001e0594058801b0016055405c810717d5006e0a183990035003e00b820d001605540f880b9074200360748bea80170134006801500b601f40d8800b019e20bc1ac818280170054022800f00fa02bc0058011010e06c4568800d02ae02c403b407d808a003c00684b90a3602c4139405b809a01145688207107a07f2026c04515a220f407981b50401011600a800d008a06f40d78c29042a2ac40fb4045808a0132027c45303e9013600680cf002a013402785071859013e0068015001e016c06781ab15be123403e814303e2013c0488163016206240cc81ab15be12340e7807d034e09ec0ab405b819e01340c8805b030501365da8945189a01346284077829e044427881f7073201da022c01508b1003e00a815f03d6005c007800d041610d40a183e703920c8c0d7814d008a05ec0c8819b0ba9072600a800f02be10d41f3800d0971057e0b2820a802b04c40af80db00fa050c104400d843a06cc0d6800d0262072403e8245169500360d68161037206ec02e800d002a30946148219184211540c1421998a608645dd421d8366158409881c900fa13bc2798135835a04d20fac1770a2a03f2007c1f5001d086e18d801684330d3c0c84215819e30b41fe8c24841707c40f381f708b225bc2288c6105222c5a0f8c20b02be036c19381f1002d082e22c820b1851083605882b6841706bc2eb4209864e07ac00b42058286157a101c31b03ad07fe18d812a83f331842838c4c83eb07d4587829d18a907d61418291161907ae0f581f196260a3462e41e981e606d40d7825d175a04a20f3c19b06b604ea044c1e703d2022409f41ef893e00220f5c2a305122c3a044c287011107a6141829d1605079e5808c37052230e20f2c17b02d20612018c11702d2038407f4005800a00c20dfc005037d07860028406800310f4000408b811600020efc00505ad04fe09f800081130224000406f80de00020edc58f00010766535800083af001425641d58a7e00020e8c0050ac9073629d8000834f00140d341cb800a2ec20e4c5e10001071e00283068383135c00041a3800a211a0c9c005119d06460028300831f00144284129800a04a20c6c4250001062e57980008133026400040a7800a029a0c3c37500010616002876c830700143ae4181800a1d6a0bfc401000105ee00284a882eb00146f5417392fa00020b2c4dd0001) (ReplayFast.packedGroup 6 0x1154234400b801a128400b81410016138c68b859b0af635a411180348017001c0068193001606041798c07072a2152005c007001a14540c2819300161284009818f062e01c40c1841b0c3d002e00684a1002e050465c8212800f001c1c2838d001a005c0a0801100160022008c00d094220e400b400b87320b1a003c01103b21234243848b0286003400b8141000e002c103814d045e189c0ca8da706be08044e9819c80170764098815b01e60064005400783b2121c0a1802304620d7c2fe80068017050c1098571193237240fb800b0ef900660bd801914d2029a00cc1d90262060c22a817b090e050c011818d046206141878197031d004600b8141002200340b982130af6343a008c15b0286004400c838d02460ed200cc01703b204c4108800d0282002400c8d6903ba077c31e805a8033129c09885710ae632642c985091542088c0ba4011802e00cc682815313fe002400b83dd017207640988da5001a0504577801100320bcc02c805a803303d473386e4801b005c006838302b60064108803d00ce127c0168049005d00ce01980068093005c006838300320844033802d03b204c402a8455091a121c0a1844915be081c0b8845903560e141cc805e805b0764246815515be00a40034019801a00b41c1400d801a068c1ef82f6801b1adc032800d007a127c00c804902ba01aa024c00d003200f424f807102ee11645d0885b0742323a017c211005e2f0c02a402f879201bc27784f3009204e468281fa8033106c0388054801b00340318069042e10843e7400d809a18e41cf802f0bba164c006829b003100be00b8141005e03cc033806900da0c6c0ae8c77074e2f840008061083a0172036c02f00ce01a4026c639009901a60348062805f18e4017810d00d70c6c026c85b02ed00be00b8155040e112c1af839f02ba00bc014803302fa055c71b81af03d2115c0de82ed1096116c1d3801c805f005c0aa802f0d4600de187804c805f05740178037061e0ae201bc63917421774677863701d600dc4e2404d8c722e84673402f802e369c6cf815d000202bc060402b8c7a04740634027998a3924017802b006603ec01381e280470764243818a803f056c1024017803e1084011801f002e013420d82230b2201b464c89ef15422e8406888c6809b005c011804d00d318e4657404d8262007c6be84ef02fe043200bc01f009a01a400b806a80d3013409881d900f90136011801f00d6106c04080c88047007c011804d00f6020c04281170422043420d815d0132099c12f80c90306026c1288e37065604f41cc80690241021620d80e28107007c026807b004604c40ec801700fb01dc0774017826207640e68077002d01ee210801e809b007c2108217003e008c250810d08360574026817f03b6123424480eb030628a41f5876909fa05140b5404d803e106c10b8023094213bc279804d01d6060c44e83eb118e07dc1de81ec809b050c2778d7d11720e54026402380d6085c0868421083605743e780230fa101ae08684210836057407380ed004735f427781da803f008c00f803d093e015a02ac7d1042e03b200fc023003e00b60ec813100d6047402a80ec804700b403d801f03b204c40ad8023030a060c0c8814901460efc20a8c00804700b4108801f03b21234011817915bd00b603d801f03b204c40168bff029230d40d880fd18f100b60d7802c80f7007c0ec84891452008e05c8023005b268c2d5402389421834291850708bd007e03e8023005a12840e2807b039a28a40408217022e0ef4309801f0135020625084b5023a03440f9811a80f701f401680d106821454092402d805a020431c807d096a01965d08624805b020431c807d00ca019c10b80e702ee114c016807b021102061c1802300fa12d403281cd145211645d0849115d218940498066804701f425a80650102008c0bb80f300ce114c5698624810302e403e8065004603cc1798181186901f603e804705ee33b200cc019070501f617b806500fa004c040860d0a460e5c233889080fb0bdc011807d072e046203ec0f301720bdc1cb86c518690196032838303de020403e80d1025d02061cb88bc80fb04ec4ca838280cb019400440738a2a02ea032c06503de01cc03b80d1012901de1ca809a80e7025c039809b06aa09a2039c097072a377c1cb88aa80cb07bc02bc39702ed014e1af844b1592015c02988fb021606bc22b40638842039a030c001022a18e407680a10fb9017e3d781f680bb210431e80e680b3106c55a8bc280ab085c2ac8223023e2072028c39300e5013628a88a6808f114c2d288c2808b050c0a6404186aa226a01fc275013500a60198dae80171efc0054027817a002a00dc14700150056054800a8003002c00d8001002a036c06e80a904d6020200dc541007e005406d80dd022a18e40208009004e01141c18097003600a2013c027008b0c6c1b0853c8083002c00a8001028e02a4041403f8016000400a8147007e0634125403f801600fc00a8147046200040c680db01ba0c6c0f0403f801600540a382310016000400a80db01ba051c08a818d0c72092c00485dd03c20d842ec4001802a036c191800b002a02a42088115016a0004573803f04821d8c576403f861e140c04d4001801600fc1748015028e036c2a082eb02e2037452c80a904de02ac12880b50c72))) (q (ReplayFast.packedGroup 5 0x62c09040098012034400140098012000c00c800501ba128400b803b111d002600c801b000a037400b8447003a02e4004808b002b060c07980148013007400c800501ba007c00b80090006085c02d85530ed1007e2648008802b001400a8c33185e0a4457f401d8036000c00c800501ba005c02281830595006e00c800501ba005c00d81e703ed006e00e83270035007600c800501ba005c00181ff04060b2a00dc005002a31040d881af15c6323200cc0010006128406880050822011c67640118022076a000c007002e038c00080030032001420880db003e1284077831b10b6049200cc11701fe02ec0e2800501b62904018826b026603dc0b980ef06420d840c34017813a000a008c01b0009001e28a80038022005c001800d001e2102001c017000e001400a801b0046037400c8021003a012c00188e9171900860108019802e001401180dd061e10443e880550031008e00880171082000440d800500360054003803700460eec5948385004a3962011c03700430e0c18d801c8033130c0bb401794f6106c1978008800f001400b80110f9e0f7c00340178822005c17b8056802f03740588007042e02940cd8007042e037401581f680230014208849d00ad003e06d8004801b02c40084007800e004420880b101ba03b422a81770786117c30185ef007e0ffa003c0e7022e05dc00382af00fd001e0bb80e7018e001420880db08a603b4003845e801700540024007866a0cda002c00b000e004400683650a2a0012005c0070022013a003c007001a005c0a0800f1cce045c000800b00220554103835f003203bc01c802700a60354065810f00f2039200cc00d002e05040078e6700ed003e0058017002205540068141001e06bc0d58adf038634e2007c011001a006428a8047001e1b444f74019802201cc006400f842200440238131002e05540058007001a00640ae817f09de003c01080230052034c56f4023987630140b38b00804300041f98a5d01ae008421088b90082229a010cc09188e094415c8b09061e008423285270c02155c2b9812d01590066386810d18760064623829d161100660ea8287187d0046038800b000e003400b8141002200641798e67023a045c03a812b14d20484059801307260e2404f4019802200342508019195e032200cc011001a12842928dc88023004422a841b1a7a0032008c0110422002c00684a1002e050444e80190ed2154c6508d3900b605bc0214019801a002c25080170282081c46385dd04e234e431b85eb024d0046108800b000e003400b8141042e0bcc08b801103ae01d4224815114d20484085824f00a1004600b8da50836) (q (ReplayFast.packedGroup 2 0x230473381c5096a085c11181630ac5000600580090002007c0018017018a00140048011042e2302004c00d000b006400280dd0006005c00481170192071400e801314820482009c01b0032111c00280dd002e004c04580b90029007600c800501ba005c00d80090192045c0018541020a038417983b300ea) (ReplayFast.packedGroup 0 0x1400780090002005c00380e30006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20959 : (runProg 6 (evenMask 217) (s20959,get4 s20959 0) p20959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h47 h54 h56 h63 h64 h68 h76 h84 h87 h90 h91 h99 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20959 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5358 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1498,Z5826,Z1498,Z1498⟩,⟨Z2635,Z7562,Z2635,Z2635⟩,Z3827⟩,⟨⟨(R u65 Z422 65),(R Z5448 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1819,(R Z6358 u24 24),Z1819,Z1819⟩,⟨(R u121 Z2951 121),Z7808,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4363 u91 91)⟩,⟨⟨Z702,Z5566,Z702,Z702⟩,⟨(R u47 (R u7 Z1986 7) 47),(R (R Z6831 u24 24) u68 68),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,(R u126 Z3210 126),(R (R Z4957 u91 91) u107 107)⟩,⟨⟨Z1076,Z5685,Z1076,Z1076⟩,⟨(R Z2345 u111 111),Z7014,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3575,Z5245⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5380 u90 90) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1606,(R Z5972 u68 68),Z1606,Z1606⟩,⟨(R u56 (R u20 Z2679 20) 56),(R (R Z7688 u24 24) u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3866⟩,⟨⟨(R u76 Z477 76),(R (R Z5471 u91 91) u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1835,(R Z6500 u24 24),Z1835,Z1835⟩,(R u62 (R u57 Z2972 57) 62),Z4487⟩,⟨⟨(R u76 Z796 76),Z5601,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6856 u68 68) u99 99),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3333,Z4986⟩,⟨⟨Z1124,Z5725,Z1124,Z1124⟩,⟨(R u47 Z2459 47),(R Z7136 u28 28),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3633,(R Z5280 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5403 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z1663 1),Z6044,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7723 u24 24),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4067⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z5494 u91 91),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1894,(R (R Z6542 u28 28) u99 99),Z1894,Z1894⟩,(R Z3092 u64 64),(R Z4591 u107 107)⟩,⟨⟨Z864,Z5625,Z864,Z864⟩,⟨(R Z2157 u46 46),(R Z6890 u24 24),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3425,Z5036⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5761 u106 106),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2512 57),Z7283,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710,(R (R Z5314 u90 90) u91 91)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5429 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1744,Z6212,Z1744,Z1744⟩,⟨(R u56 (R (R Z2901 u24 24) u54 54) 56),(R (R Z7753 u28 28) u99 99),(R u56 (R (R Z2901 u24 24) u54 54) 56),(R u56 (R (R Z2901 u24 24) u54 54) 56)⟩,(R Z4239 u117 117)⟩,⟨⟨Z652,Z5525,Z652,Z652⟩,⟨Z1954,(R Z6646 u99 99),Z1954,Z1954⟩,(R u126 (R u121 Z3157 121) 126),(R Z4715 u117 117)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5659 u117 117),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z2253,Z6927,Z2253,Z2253⟩,Z3512,(R Z5211 u91 91)⟩,⟨⟨(R Z1363 u28 28),(R Z5791 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2589,Z7459,Z2589,Z2589⟩,Z3776,(R Z5340 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5365 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u126 Z1536 126),(R Z5839 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2660 u99 99),(R Z7586 u24 24),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3831⟩,⟨⟨(R u65 Z430 65),(R Z5456 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1823,(R Z6408 u24 24),Z1823,Z1823⟩,⟨(R u121 Z2955 121),(R Z7828 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4387 u107 107)⟩,⟨⟨(R u7 Z716 7),Z5575,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u47 (R u7 Z1995 7) 47),(R (R Z6837 u24 24) u68 68),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4962 u91 91) u117 117)⟩,⟨⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5691,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u126 Z2384 126),Z7045,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3594,Z5256⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5385 u90 90) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1637,(R (R Z5992 u28 28) u68 68),Z1637,Z1637⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R Z7693 u24 24) u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3875⟩,⟨⟨(R Z515 u12 12),(R (R Z5476 u91 91) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1843,(R (R Z6508 u24 24) u99 99),Z1843,Z1843⟩,(R u63 (R u57 Z3019 57) 63),Z4527⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5609 u106 106),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z2083,(R (R Z6864 u68 68) u99 99),Z2083,Z2083⟩,Z3352,Z5000⟩,⟨⟨Z1128,Z5733,Z1128,Z1128⟩,⟨(R (R Z2480 u46 46) u64 64),Z7163,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3644,Z5287⟩⟩,⟨⟨⟨Z263,(R Z5410 u90 90),Z263,Z263⟩,⟨(R u65 Z1694 65),Z6068,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2816 126),(R Z7729 u24 24),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4091⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z5501 u91 91),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6568 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3102,(R Z4615 u107 107)⟩,⟨⟨(R u20 Z879 20),Z5632,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z2162 u46 46),(R Z6894 u99 99),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3446,(R Z5043 u117 117)⟩,⟨⟨(R u57 Z1244 57),(R Z5768 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2535 121),Z7338,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733,(R (R (R Z5318 u90 90) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5434 u91 91) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1757,Z6240,Z1757,Z1757⟩,⟨(R u57 Z2933 57),(R Z7765 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4263 u90 90)⟩,⟨⟨Z663,(R Z5544 u106 106),Z663,Z663⟩,⟨Z1961,Z6709,Z1961,Z1961⟩,(R u126 Z3198 126),Z4931⟩,⟨⟨(R u20 Z986 20),(R Z5665 u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2285,Z6941,Z2285,Z2285⟩,Z3527,(R Z5217 u91 91)⟩,⟨⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5797 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2607,(R Z7491 u28 28),Z2607,Z2607⟩,Z3783,(R Z5344 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5369 u90 90) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1553,(R Z5848 u117 117),Z1553,Z1553⟩,⟨Z2666,(R Z7595 u28 28),Z2666,Z2666⟩,Z3854⟩,⟨⟨Z446,(R (R Z5460 u91 91) u117 117),Z446,Z446⟩,⟨Z1827,(R Z6452 u24 24),Z1827,Z1827⟩,(R u121 Z2961 121),Z4415⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z5589 u107 107),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u56 Z2033 56),(R (R Z6843 u28 28) u68 68),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R (R Z3315 u120 120) u127 127),Z4972⟩,⟨⟨Z1105,(R Z5703 u117 117),Z1105,Z1105⟩,⟨(R u47 Z2402 47),Z7077,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3614,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5391 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1650,(R (R Z6004 u68 68) u99 99),Z1650,Z1650⟩,⟨Z2706,(R Z7700 u24 24),Z2706,Z2706⟩,Z3879⟩,⟨⟨(R u76 Z575 76),(R Z5482 u91 91),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1866 u68 68) u99 99),(R Z6516 u24 24),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R u1 Z823 1),(R (R Z5613 u106 106) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2093 57),(R Z6876 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3375,(R Z5022 u107 107)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z5743 u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R Z2501 u111 111),(R (R Z7241 u24 24) u99 99),(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3654,Z5293⟩⟩,⟨⟨⟨Z290,(R Z5420 u91 91),Z290,Z290⟩,⟨Z1712,Z6112,Z1712,Z1712⟩,⟨(R u56 Z2826 56),(R Z7737 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4113⟩,⟨⟨Z631,(R Z5511 u106 106),Z631,Z631⟩,⟨Z1928,Z6584,Z1928,Z1928⟩,Z3115,Z4641⟩,⟨⟨Z909,(R Z5639 u117 117),Z909,Z909⟩,⟨(R u47 Z2207 47),Z6899,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3458,(R Z5195 u90 90)⟩,⟨⟨(R u121 Z1280 121),(R Z5774 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2548 121),Z7409,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739,(R (R Z5322 u90 90) u91 91)⟩⟩,⟨⟨⟨Z387,(R Z5438 u91 91),Z387,Z387⟩,⟨(R Z1763 u106 106),(R Z6256 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 Z2940 57),(R Z7778 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z680,(R Z5552 u107 107),Z680,Z680⟩,⟨Z1969,(R (R Z6754 u28 28) u68 68),Z1969,Z1969⟩,(R u126 Z3202 126),(R (R Z4937 u90 90) u91 91)⟩,⟨⟨Z1032,(R Z5670 u106 106),Z1032,Z1032⟩,⟨(R (R Z2289 u106 106) u107 107),Z6976,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3563,Z5233⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R Z5805 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2612,(R Z7522 u28 28),Z2612,Z2612⟩,Z3801,(R (R Z5348 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5375 u90 90) u106 106),Z35,Z35⟩,⟨(R u63 Z1563 63),(R Z5864 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u56 Z2672 56),Z7626,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3861⟩,⟨⟨Z460,(R (R Z5466 u91 91) u106 106),Z460,Z460⟩,⟨Z1831,Z6492,Z1831,Z1831⟩,Z2965,Z4439⟩,⟨⟨Z774,Z5596,Z774,Z774⟩,⟨(R u56 Z2046 56),(R Z6848 u68 68),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3322,(R Z4982 u107 107)⟩,⟨⟨Z1114,(R Z5717 u107 107),Z1114,Z1114⟩,⟨(R u63 (R u47 Z2413 47) 63),(R Z7128 u28 28),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,Z3618,(R Z5275 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5397 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1656,(R Z6028 u68 68),Z1656,Z1656⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7708 u24 24),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3883⟩,⟨⟨(R u76 Z585 76),(R Z5488 u91 91),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1870 u68 68),(R Z6529 u24 24),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u57 Z3034 57),(R Z4567 u106 106)⟩,⟨⟨(R u65 Z845 65),(R Z5619 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2126 121),Z6886,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386,(R Z5027 u107 107)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5755 u106 106) u107 107),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2505 u111 111),(R Z7252 u28 28),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3677,Z5301⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5424 u91 91),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1729,Z6188,Z1729,Z1729⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z7744 u28 28),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,Z4203⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5516,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6622,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3120,Z4667⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5648 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2245,Z6918,Z2245,Z2245⟩,Z3501,(R Z5206 u90 90)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z5781 u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2582 u54 54),(R Z7439 u24 24),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3759,(R Z5328 u90 90)⟩⟩,⟨⟨⟨(R u1 Z405 1),(R (R Z5444 u91 91) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1788,Z6292,Z1788,Z1788⟩,⟨(R u57 Z2947 57),Z7796,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4325 u91 91)⟩,⟨⟨Z695,(R Z5557 u107 107),Z695,Z695⟩,⟨Z1975,(R (R Z6807 u24 24) u68 68),Z1975,Z1975⟩,(R u126 Z3206 126),(R Z4950 u90 90)⟩,⟨⟨(R u87 Z1051 87),(R (R Z5676 u107 107) u117 117),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6996 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3569,Z5239⟩,⟨⟨Z1490,Z5818,Z1490,Z1490⟩,⟨Z2623,(R Z7529 u28 28),Z2623,Z2623⟩,Z3808,(R (R Z5354 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5359 u90 90) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1499,(R Z5828 u117 117),Z1499,Z1499⟩,⟨Z2638,(R (R Z7578 u24 24) u28 28),Z2638,Z2638⟩,Z3828⟩,⟨⟨(R u65 Z424 65),(R Z5449 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1820,Z6400,Z1820,Z1820⟩,⟨(R u121 Z2952 121),Z7810,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4371⟩,⟨⟨Z703,Z5567,Z703,Z703⟩,⟨(R u7 Z1990 7),(R (R (R Z6832 u24 24) u68 68) u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 (R u47 Z3228 47) 63),(R Z4958 u91 91)⟩,⟨⟨Z1082,Z5687,Z1082,Z1082⟩,⟨Z2346,(R Z7016 u99 99),Z2346,Z2346⟩,Z3589,(R Z5249 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5382 u90 90) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5986 u24 24) u68 68),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2681 20),(R (R Z7689 u24 24) u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3868⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5473 u91 91) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1836,(R Z6502 u24 24),Z1836,Z1836⟩,(R u126 (R u121 Z2992 121) 126),Z4491⟩,⟨⟨(R u76 Z797 76),Z5602,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6858 u68 68),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3335,Z4989⟩,⟨⟨Z1125,(R Z5728 u117 117),Z1125,Z1125⟩,⟨(R u47 Z2461 47),Z7140,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3635,(R (R Z5281 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5404 u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z1666 1),Z6056,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7725 u24 24),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4079⟩,⟨⟨(R u76 Z595 76),(R (R Z5495 u91 91) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1902,(R Z6550 u28 28),Z1902,Z1902⟩,(R (R Z3093 u28 28) u64 64),(R Z4595 u107 107)⟩,⟨⟨Z869,Z5627,Z869,Z869⟩,⟨(R Z2159 u46 46),(R Z6891 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3427,Z5037⟩,⟨⟨Z1235,(R Z5763 u106 106),Z1235,Z1235⟩,⟨(R u57 Z2518 57),Z7293,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3712,(R (R Z5315 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5431 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1750,Z6218,Z1750,Z1750⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z7759 u28 28),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,Z4247⟩,⟨⟨Z653,Z5527,Z653,Z653⟩,⟨Z1955,(R Z6652 u99 99),Z1955,Z1955⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z4921 u90 90)⟩,⟨⟨(R u20 Z973 20),Z5661,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2254,Z6931,Z2254,Z2254⟩,Z3519,(R (R Z5212 u91 91) u106 106)⟩,⟨⟨(R Z1364 u28 28),(R (R Z5792 u107 107) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2590,Z7466,Z2590,Z2590⟩,Z3778,(R Z5341 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5366 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u126 Z1541 126),Z5841,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2661,(R Z7588 u28 28),Z2661,Z2661⟩,Z3832⟩,⟨⟨(R u65 Z431 65),(R Z5457 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1824,Z6416,Z1824,Z1824⟩,⟨(R u121 Z2956 121),Z7844,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4391⟩,⟨⟨(R u7 Z719 7),Z5579,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1996 7),(R (R Z6839 u28 28) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3302 126),(R Z4964 u91 91)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5696,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u126 Z2388 126),Z7054,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3595,Z5261⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1639,(R Z5996 u68 68),Z1639,Z1639⟩,⟨Z2694,(R (R Z7695 u24 24) u28 28),Z2694,Z2694⟩,Z3876⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5477 u91 91) u107 107) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1856,(R Z6510 u24 24),Z1856,Z1856⟩,(R u57 Z3020 57),(R Z4539 u117 117)⟩,⟨⟨Z811,(R Z5610 u106 106),Z811,Z811⟩,⟨(R u57 Z2086 57),(R (R Z6865 u68 68) u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3353,Z5010⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5734 u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2495,Z7197,Z2495,Z2495⟩,Z3645,(R Z5288 u117 117)⟩⟩,⟨⟨⟨Z267,(R (R Z5413 u90 90) u117 117),Z267,Z267⟩,⟨(R u65 Z1695 65),Z6093,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2818 126),(R Z7732 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4095⟩,⟨⟨Z599,(R (R Z5504 u91 91) u117 117),Z599,Z599⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6572,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3103,Z4623⟩,⟨⟨Z881,Z5633,Z881,Z881⟩,⟨(R u47 Z2194 47),Z6895,(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3454,Z5045⟩,⟨⟨(R u57 Z1245 57),(R Z5769 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2541 121),(R Z7348 u24 24),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3735,(R (R Z5319 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5435 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1759 u106 106),Z6244,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u57 Z2935 57),(R Z7768 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5547 u106 106) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1962,Z6710,Z1962,Z1962⟩,(R u126 Z3199 126),Z4932⟩,⟨⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R Z5666 u106 106),(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u76 Z2286 76),Z6942,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3528,(R Z5220 u91 91)⟩,⟨⟨Z1447,(R (R Z5798 u107 107) u117 117),Z1447,Z1447⟩,⟨Z2608,(R (R Z7512 u24 24) u28 28),Z2608,Z2608⟩,Z3784,(R Z5345 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5371 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1554,(R Z5853 u117 117),Z1554,Z1554⟩,⟨(R u56 Z2667 56),(R Z7596 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3858⟩,⟨⟨Z450,(R Z5462 u91 91),Z450,Z450⟩,⟨Z1828,Z6460,Z1828,Z1828⟩,(R u121 Z2962 121),Z4427⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z5591,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z2041,(R (R Z6844 u28 28) u68 68),Z2041,Z2041⟩,Z3317,(R Z4975 u117 117)⟩,⟨⟨Z1108,(R Z5710 u106 106),Z1108,Z1108⟩,⟨(R u63 (R u47 Z2404 47) 63),(R Z7096 u24 24),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,Z3615,(R Z5270 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5392 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1653,(R Z6016 u68 68),Z1653,Z1653⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7701 u24 24),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3880⟩,⟨⟨(R u76 Z576 76),(R Z5483 u91 91),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z6520 u24 24),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4559 u106 106)⟩,⟨⟨(R u1 Z825 1),(R Z5615 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u57 Z2095 57),(R Z6879 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3382,(R Z5023 u107 107)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5748 u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R Z2502 u111 111),(R Z7244 u24 24),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3663,(R Z5294 u117 117)⟩⟩,⟨⟨⟨Z291,(R (R Z5421 u91 91) u106 106),Z291,Z291⟩,⟨Z1723,(R Z6126 u24 24),Z1723,Z1723⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7740 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z4115⟩,⟨⟨Z632,(R Z5512 u107 107),Z632,Z632⟩,⟨Z1937,Z6593,Z1937,Z1937⟩,Z3117,Z4643⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5641,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2242,Z6900,Z2242,Z2242⟩,Z3469,(R Z5196 u90 90)⟩,⟨⟨(R (R Z1282 u90 90) u91 91),(R (R Z5775 u106 106) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2560,(R Z7412 u24 24),Z2560,Z2560⟩,Z3741,(R (R (R Z5323 u90 90) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5439 u91 91) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1764 u106 106),Z6260,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 Z2941 57),Z7787,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4307 u90 90)⟩,⟨⟨Z683,(R Z5553 u107 107),Z683,Z683⟩,⟨Z1971,(R (R Z6782 u24 24) u68 68),Z1971,Z1971⟩,(R u126 Z3203 126),(R Z4940 u90 90)⟩,⟨⟨(R Z1044 u23 23),(R Z5673 u107 107),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2295,Z6981,Z2295,Z2295⟩,Z3564,Z5235⟩,⟨⟨(R (R Z1471 u30 30) u61 61),(R (R Z5807 u107 107) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2613,(R (R Z7524 u28 28) u99 99),Z2613,Z2613⟩,Z3803,(R Z5350 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5376 u90 90) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u63 Z1566 63),Z5918,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7632,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3862⟩,⟨⟨(R Z462 u12 12),(R (R Z5467 u91 91) u106 106),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1832,(R (R Z6493 u24 24) u28 28),Z1832,Z1832⟩,(R u62 (R u57 Z2966 57) 62),Z4443⟩,⟨⟨(R Z780 u12 12),(R Z5598 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u56 Z2047 56),(R (R Z6849 u68 68) u99 99),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3323,Z4983⟩,⟨⟨Z1115,(R Z5718 u107 107),Z1115,Z1115⟩,⟨(R u63 (R u47 Z2418 47) 63),(R (R Z7130 u28 28) u99 99),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,Z3619,(R Z5277 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5398 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1657,Z6030,Z1657,Z1657⟩,⟨Z2731,(R Z7710 u24 24),Z2731,Z2731⟩,Z3884⟩,⟨⟨(R u76 Z588 76),(R Z5489 u91 91),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1871,(R Z6532 u24 24),Z1871,Z1871⟩,(R u121 Z3046 121),(R Z4571 u106 106)⟩,⟨⟨(R u65 Z849 65),(R Z5620 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2128 121),Z6887,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388,Z5029⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5756 u106 106) u107 107),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2506,(R Z7256 u28 28),Z2506,Z2506⟩,Z3689,Z5305⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5425 u91 91),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1735,(R Z6190 u24 24),Z1735,Z1735⟩,⟨(R u56 Z2884 56),(R (R Z7749 u28 28) u99 99),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z4219 u107 107)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5519,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6624,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3121,(R Z4679 u117 117)⟩,⟨⟨Z917,Z5655,Z917,Z917⟩,⟨Z2247,Z6920,Z2247,Z2247⟩,Z3503,(R Z5208 u91 91)⟩,⟨⟨(R Z1312 u28 28),(R (R Z5784 u106 106) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2584,(R Z7442 u24 24),Z2584,Z2584⟩,Z3762,(R Z5333 u90 90)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z5445 u91 91) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1790,Z6304,Z1790,Z1790⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7798 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4327 u91 91)⟩,⟨⟨Z699,Z5561,Z699,Z699⟩,⟨Z1976,(R (R Z6808 u28 28) u68 68),Z1976,Z1976⟩,(R u126 Z3207 126),(R Z4952 u91 91)⟩,⟨⟨Z1054,(R Z5678 u107 107),Z1054,Z1054⟩,⟨Z2339,(R Z7000 u28 28),Z2339,Z2339⟩,Z3570,Z5240⟩,⟨⟨Z1495,(R Z5819 u117 117),Z1495,Z1495⟩,⟨Z2629,(R Z7530 u28 28),Z2629,Z2629⟩,Z3809,(R Z5355 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5361 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u126 Z1530 126),Z5830,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2643,(R Z7580 u24 24),Z2643,Z2643⟩,Z3829⟩,⟨⟨(R u65 Z427 65),(R (R Z5450 u91 91) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1821,Z6404,Z1821,Z1821⟩,⟨(R u121 Z2953 121),Z7813,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4379⟩,⟨⟨Z704,(R Z5568 u117 117),Z704,Z704⟩,⟨(R u47 (R u7 Z1992 7) 47),(R (R Z6834 u24 24) u68 68),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,(R u63 (R u47 Z3230 47) 63),(R Z4959 u91 91)⟩,⟨⟨(R (R Z1097 u24 24) u30 30),Z5688,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u126 Z2377 126),Z7026,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3591,Z5253⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5383 u90 90) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5988 u24 24) u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2683 56),(R (R (R Z7690 u24 24) u28 28) u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3873⟩,⟨⟨Z493,(R (R Z5474 u91 91) u107 107),Z493,Z493⟩,⟨Z1837,(R Z6504 u24 24),Z1837,Z1837⟩,(R u126 (R u121 Z2996 121) 126),(R Z4519 u107 107)⟩,⟨⟨Z800,Z5603,Z800,Z800⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6859 u68 68),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3341,Z4996⟩,⟨⟨Z1126,Z5730,Z1126,Z1126⟩,⟨(R u47 Z2463 47),(R Z7145 u99 99),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3641,(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5406 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1672 1),(R Z6058 u24 24),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7726 u24 24),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4083 u106 106)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z5497 u91 91),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6562 u28 28),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R (R Z3094 u28 28) u64 64),(R Z4603 u107 107)⟩,⟨⟨(R u20 Z875 20),(R Z5628 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2160,Z6892,Z2160,Z2160⟩,Z3443,(R Z5038 u117 117)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5764 u106 106) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2524 57),Z7302,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3713,(R (R Z5316 u90 90) u91 91)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R Z5432 u91 91),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1751,Z6232,Z1751,Z1751⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),(R Z7761 u28 28),(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩,(R (R Z4255 u90 90) u91 91)⟩,⟨⟨Z654,Z5530,Z654,Z654⟩,⟨Z1957,Z6672,Z1957,Z1957⟩,(R u126 Z3195 126),(R Z4922 u91 91)⟩,⟨⟨(R u20 Z974 20),(R (R Z5663 u106 106) u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2256,Z6932,Z2256,Z2256⟩,Z3521,(R Z5214 u91 91)⟩,⟨⟨(R Z1365 u28 28),(R Z5794 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2596,Z7479,Z2596,Z2596⟩,Z3780,(R (R Z5342 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5367 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u126 Z1542 126),(R Z5843 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2663 u99 99),(R (R Z7590 u28 28) u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3833⟩,⟨⟨Z436,(R Z5458 u91 91),Z436,Z436⟩,⟨Z1825,Z6428,Z1825,Z1825⟩,⟨(R u121 Z2957 121),Z7845,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4407 u117 117)⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z5582 u117 117),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R (R Z6840 u28 28) u68 68),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,(R u126 Z3303 126),Z4966⟩,⟨⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5698 u117 117),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u126 Z2390 126),Z7063,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3596,Z5266⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5388 u90 90) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1643,(R Z5998 u68 68),Z1643,Z1643⟩,⟨Z2695,(R (R Z7696 u24 24) u28 28),Z2695,Z2695⟩,Z3877⟩,⟨⟨Z519,(R (R Z5479 u91 91) u107 107),Z519,Z519⟩,⟨Z1861,(R Z6512 u24 24),Z1861,Z1861⟩,(R u57 Z3021 57),Z4545⟩,⟨⟨(R u1 Z814 1),(R Z5611 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2089 57),(R (R Z6867 u68 68) u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3359,(R (R Z5017 u106 106) u117 117)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5736,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2498,Z7198,Z2498,Z2498⟩,Z3647,Z5290⟩⟩,⟨⟨⟨Z268,(R Z5418 u91 91),Z268,Z268⟩,⟨(R u65 Z1703 65),Z6100,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7734 u28 28) u99 99),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4099⟩,⟨⟨Z620,Z5509,Z620,Z620⟩,⟨Z1924,(R Z6576 u99 99),Z1924,Z1924⟩,Z3105,Z4627⟩,⟨⟨Z882,(R Z5634 u117 117),Z882,Z882⟩,⟨(R u47 Z2196 47),Z6896,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3455,Z5049⟩,⟨⟨(R u57 Z1248 57),(R (R Z5770 u106 106) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2542 121),(R Z7357 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3737,(R (R Z5320 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5436 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1760 u106 106),Z6248,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 Z2936 57),(R Z7769 u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4283 u90 90)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5549 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1963,(R Z6713 u68 68),Z1963,Z1963⟩,(R u126 Z3200 126),(R Z4933 u117 117)⟩,⟨⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R Z5667 u106 106),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R u76 Z2287 76),Z6973,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3531,Z5222⟩,⟨⟨Z1461,(R Z5800 u107 107),Z1461,Z1461⟩,⟨Z2610,(R Z7513 u24 24),Z2610,Z2610⟩,Z3786,(R Z5346 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u63 Z1557 63),Z5855,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u20 Z2670 20),Z7600,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3859⟩,⟨⟨Z458,(R (R (R Z5464 u91 91) u106 106) u107 107),Z458,Z458⟩,⟨Z1829,(R Z6468 u99 99),Z1829,Z1829⟩,(R u121 Z2963 121),(R Z4433 u107 107)⟩,⟨⟨Z758,Z5593,Z758,Z758⟩,⟨(R u56 Z2042 56),(R (R Z6846 u28 28) u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3318,Z4977⟩,⟨⟨Z1109,(R (R Z5713 u106 106) u117 117),Z1109,Z1109⟩,⟨(R u63 (R u47 Z2407 47) 63),(R (R Z7118 u24 24) u28 28),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,Z3616,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5393 u90 90) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1654,(R Z6022 u68 68),Z1654,Z1654⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7703 u24 24),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3881⟩,⟨⟨(R u76 Z578 76),(R (R Z5484 u91 91) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1868 u68 68) u99 99),(R Z6525 u24 24),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4561 u106 106)⟩,⟨⟨(R u65 Z840 65),(R Z5617 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2100 57),Z6884,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3384,(R Z5024 u107 107)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5753 u106 106) u107 107),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z2503 u111 111),(R Z7248 u28 28),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3671,Z5296⟩⟩,⟨⟨⟨Z292,(R (R Z5422 u91 91) u107 107),Z292,Z292⟩,⟨Z1724,(R Z6128 u24 24),Z1724,Z1724⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z7741 u28 28) u99 99),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4191 u90 90)⟩,⟨⟨Z635,Z5514,Z635,Z635⟩,⟨(R (R Z1945 u46 46) u54 54),Z6600,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3118,(R Z4659 u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5643 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2243,Z6905,Z2243,Z2243⟩,Z3470,(R (R Z5199 u90 90) u107 107)⟩,⟨⟨Z1296,(R Z5777 u106 106),Z1296,Z1296⟩,⟨Z2576,Z7418,Z2576,Z2576⟩,Z3754,(R (R Z5325 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5441 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1773,(R Z6268 u99 99),Z1773,Z1773⟩,⟨(R u57 Z2945 57),Z7789,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4315 u91 91)⟩,⟨⟨Z692,(R Z5554 u107 107),Z692,Z692⟩,⟨Z1972,(R (R Z6795 u24 24) u68 68),Z1972,Z1972⟩,(R u126 Z3204 126),(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R Z1046 u23 23),(R Z5674 u107 107),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u47 Z2306 47),(R (R Z6982 u24 24) u28 28),(R u47 Z2306 47),(R u47 Z2306 47)⟩,Z3566,(R Z5237 u106 106)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),(R (R Z5812 u107 107) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2619,(R Z7526 u28 28),Z2619,Z2619⟩,Z3805,(R Z5352 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5377 u90 90) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1581 87),Z5950,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u56 Z2677 56),(R (R Z7633 u24 24) u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3863⟩,⟨⟨(R Z464 u12 12),(R (R Z5468 u91 91) u106 106),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1833,(R (R Z6494 u24 24) u28 28),Z1833,Z1833⟩,(R u62 (R u57 Z2970 57) 62),(R Z4455 u117 117)⟩,⟨⟨(R Z781 u12 12),(R Z5599 u107 107),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z2052,(R Z6851 u68 68),Z2052,Z2052⟩,Z3325,Z4984⟩,⟨⟨Z1118,(R Z5720 u107 107),Z1118,Z1118⟩,⟨(R u47 Z2423 47),(R Z7132 u28 28),(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3620,(R Z5278 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5399 u90 90) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1658,Z6032,Z1658,Z1658⟩,⟨Z2735,(R (R Z7714 u24 24) u99 99),Z2735,Z2735⟩,Z3886⟩,⟨⟨(R u76 Z591 76),(R (R Z5490 u91 91) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1874,(R Z6536 u28 28),Z1874,Z1874⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z4575 u106 106) u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R Z5621 u107 107) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6888,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3413,(R Z5032 u117 117)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2507,(R Z7258 u99 99),Z2507,Z2507⟩,Z3707,(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5426 u91 91),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1736,(R Z6192 u24 24),Z1736,Z1736⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z7750 u28 28) u99 99),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,Z4227⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5522 u106 106),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1951,Z6628,Z1951,Z1951⟩,Z3123,Z4687⟩,⟨⟨(R u20 Z926 20),Z5656,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2248,Z6923,Z2248,Z2248⟩,Z3509,(R Z5209 u91 91)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R Z5789 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2585 u54 54),(R Z7443 u24 24),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3763,(R Z5335 u90 90)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5446 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1791,(R Z6308 u24 24),Z1791,Z1791⟩,⟨(R u121 Z2949 121),(R Z7799 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4339 u91 91)⟩,⟨⟨Z700,(R Z5562 u117 117),Z700,Z700⟩,⟨(R u7 Z1981 7),(R (R (R Z6829 u24 24) u28 28) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3208 126),(R Z4953 u91 91)⟩,⟨⟨(R u87 Z1060 87),Z5680,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R Z2342 u111 111),Z7003,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3572,Z5241⟩,⟨⟨Z1496,Z5821,Z1496,Z1496⟩,⟨Z2632,Z7534,Z2632,Z2632⟩,Z3823,(R Z5356 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5363 u90 90) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u126 Z1535 126),(R Z5833 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2646,(R Z7584 u24 24),Z2646,Z2646⟩,Z3830⟩,⟨⟨(R u65 Z428 65),(R Z5452 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1822,(R Z6406 u24 24),Z1822,Z1822⟩,⟨(R u121 Z2954 121),(R Z7823 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4383 u106 106)⟩,⟨⟨(R u7 Z713 7),Z5570,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1993 7),(R (R Z6835 u24 24) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 (R u47 Z3231 47) 63),(R Z4961 u91 91)⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5689 u117 117),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u126 Z2382 126),Z7032,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3593,(R Z5254 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5384 u90 90) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5990 u28 28) u68 68),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z7692 u24 24) u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3874⟩,⟨⟨(R Z514 u12 12),(R (R Z5475 u91 91) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1838,(R (R Z6506 u24 24) u99 99),Z1838,Z1838⟩,Z3018,Z4523⟩,⟨⟨(R u76 Z803 76),(R (R Z5608 u106 106) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6861 u68 68),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3351,Z4997⟩,⟨⟨Z1127,Z5732,Z1127,Z1127⟩,⟨Z2472,(R Z7154 u99 99),Z2472,Z2472⟩,Z3642,Z5285⟩⟩,⟨⟨⟨Z247,(R (R Z5408 u90 90) u117 117),Z247,Z247⟩,⟨(R u65 Z1692 65),(R Z6060 u24 24),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2815 126),(R Z7728 u24 24),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4087 u107 107)⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z5499 u91 91) u117 117),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z6565 u28 28),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R u20 Z877 20),Z5630,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z2161 u46 46),Z6893,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3445,Z5040⟩,⟨⟨(R u57 Z1242 57),(R Z5766 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2525 57),Z7318,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3715,(R (R (R Z5317 u90 90) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5433 u91 91) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1754,Z6236,Z1754,Z1754⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z7762 u28 28),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩,(R Z4259 u90 90)⟩,⟨⟨Z657,Z5535,Z657,Z657⟩,⟨Z1960,Z6688,Z1960,Z1960⟩,(R u126 Z3197 126),Z4924⟩,⟨⟨(R u20 Z980 20),(R Z5664 u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2259,(R Z6936 u28 28),Z2259,Z2259⟩,Z3524,(R Z5215 u91 91)⟩,⟨⟨(R u76 Z1439 76),(R Z5796 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2602,(R Z7490 u24 24),Z2602,Z2602⟩,Z3782,(R (R Z5343 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5368 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u126 Z1546 126),Z5845,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2665 u99 99),(R Z7593 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3837⟩,⟨⟨Z440,(R Z5459 u91 91),Z440,Z440⟩,⟨Z1826,Z6448,Z1826,Z1826⟩,⟨(R u121 Z2958 121),Z7851,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4413⟩,⟨⟨(R u7 Z722 7),(R Z5588 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2030,(R (R (R Z6841 u28 28) u68 68) u99 99),Z2030,Z2030⟩,(R u126 Z3306 126),(R Z4970 u107 107)⟩,⟨⟨Z1103,Z5700,Z1103,Z1103⟩,⟨(R u126 Z2394 126),Z7068,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3613,(R (R Z5268 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5390 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1649,(R (R Z6002 u68 68) u99 99),Z1649,Z1649⟩,⟨Z2700,(R (R Z7698 u24 24) u99 99),Z2700,Z2700⟩,Z3878⟩,⟨⟨(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R Z5481 u91 91),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107)⟩,⟨(R Z1865 u99 99),(R Z6514 u24 24),(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R u57 Z3022 57),Z4547⟩,⟨⟨(R u1 Z817 1),(R Z5612 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2091 57),(R Z6874 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3373,(R Z5019 u106 106)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5741,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2500,(R (R Z7238 u24 24) u28 28),Z2500,Z2500⟩,Z3651,Z5292⟩⟩,⟨⟨⟨Z270,(R Z5419 u91 91),Z270,Z270⟩,⟨(R u65 Z1704 65),Z6108,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,(R Z7736 u28 28),Z2825,Z2825⟩,(R Z4107 u117 117)⟩,⟨⟨Z625,Z5510,Z625,Z625⟩,⟨Z1925,Z6580,Z1925,Z1925⟩,Z3114,(R Z4635 u117 117)⟩,⟨⟨Z897,Z5638,Z897,Z897⟩,⟨Z2198,Z6897,Z2198,Z2198⟩,Z3456,(R Z5052 u117 117)⟩,⟨⟨(R u121 Z1279 121),(R Z5772 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2547 121),Z7365,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3738,(R (R Z5321 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5437 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1762 u106 106),(R Z6252 u24 24),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 Z2939 57),Z7772,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4291 u90 90)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5551 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1966,(R (R Z6737 u24 24) u68 68),Z1966,Z1966⟩,(R u126 Z3201 126),Z4935⟩,⟨⟨Z1023,(R (R Z5668 u106 106) u117 117),Z1023,Z1023⟩,⟨(R u76 Z2288 76),(R Z6975 u99 99),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3534,Z5228⟩,⟨⟨(R (R Z1469 u30 30) u61 61),(R (R Z5803 u107 107) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2611,(R Z7520 u24 24),Z2611,Z2611⟩,Z3787,(R Z5347 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5374 u90 90) u106 106),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u63 Z1560 63),(R Z5858 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u56 Z2671 56),Z7623,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3860⟩,⟨⟨Z459,(R (R Z5465 u91 91) u106 106),Z459,Z459⟩,⟨Z1830,Z6472,Z1830,Z1830⟩,(R u121 Z2964 121),(R Z4435 u107 107)⟩,⟨⟨Z772,(R Z5594 u117 117),Z772,Z772⟩,⟨(R u56 Z2044 56),(R (R Z6847 u28 28) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3319,Z4979⟩,⟨⟨Z1113,(R Z5715 u106 106),Z1113,Z1113⟩,⟨(R u63 (R u47 Z2411 47) 63),(R Z7126 u24 24),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,Z3617,(R (R Z5273 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5395 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1655,(R Z6024 u68 68),Z1655,Z1655⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7705 u24 24) u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3882⟩,⟨⟨(R u76 Z584 76),(R Z5486 u91 91),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1869 u68 68) u99 99),(R Z6526 u24 24),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,(R u57 Z3033 57),(R Z4563 u106 106)⟩,⟨⟨(R u65 Z843 65),(R Z5618 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2102 57),Z6885,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3385,(R (R Z5025 u107 107) u117 117)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5754 u106 106) u107 107),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2504 u111 111),(R (R Z7250 u28 28) u99 99),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3675,Z5298⟩⟩,⟨⟨⟨Z293,(R Z5423 u91 91),Z293,Z293⟩,⟨Z1726,Z6184,Z1726,Z1726⟩,⟨(R u63 Z2836 63),(R Z7743 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4195 u91 91)⟩,⟨⟨Z644,Z5515,Z644,Z644⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6602 u99 99),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3119,Z4665⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5645,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2244,Z6911,Z2244,Z2244⟩,Z3498,(R Z5201 u90 90)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R (R Z5779 u106 106) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2581 u54 54),(R (R Z7434 u24 24) u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3756,(R Z5327 u90 90)⟩⟩,⟨⟨⟨(R u1 Z404 1),(R Z5443 u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1787,Z6272,Z1787,Z1787⟩,⟨(R u57 Z2946 57),Z7792,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4319 u91 91)⟩,⟨⟨Z693,(R (R Z5555 u107 107) u117 117),Z693,Z693⟩,⟨Z1974,(R (R Z6796 u28 28) u68 68),Z1974,Z1974⟩,(R u126 Z3205 126),(R Z4946 u90 90)⟩,⟨⟨(R Z1049 u23 23),(R Z5675 u107 107),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u47 Z2310 47),(R Z6993 u28 28),(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3568,(R Z5238 u107 107)⟩,⟨⟨Z1487,Z5817,Z1487,Z1487⟩,⟨Z2620,(R Z7527 u28 28),Z2620,Z2620⟩,Z3806,(R (R Z5353 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),(R Z5968 u68 68),(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨(R u56 Z2678 56),(R Z7647 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3864⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5469 u91 91) u106 106) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1834,(R (R Z6496 u24 24) u28 28),Z1834,Z1834⟩,(R u62 (R u57 Z2971 57) 62),(R Z4475 u106 106)⟩,⟨⟨(R Z784 u12 12),Z5600,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z2067,(R Z6852 u68 68),Z2067,Z2067⟩,Z3331,Z4985⟩,⟨⟨Z1123,(R Z5723 u107 107),Z1123,Z1123⟩,⟨Z2454,(R Z7135 u28 28),Z2454,Z2454⟩,Z3632,(R Z5279 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5401 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1659,Z6040,Z1659,Z1659⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7716 u24 24) u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4055⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z5492 u91 91),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1879,(R Z6538 u28 28),Z1879,Z1879⟩,Z3071,(R Z4583 u106 106)⟩,⟨⟨Z859,(R Z5623 u107 107),Z859,Z859⟩,⟨Z2151,Z6889,Z2151,Z2151⟩,Z3420,Z5034⟩,⟨⟨(R u87 Z1210 87),(R (R Z5759 u106 106) u107 107),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u57 Z2509 57),Z7261,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708,(R (R Z5313 u90 90) u91 91)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5427 u91 91) u117 117),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1741,(R Z6206 u99 99),Z1741,Z1741⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R Z7752 u28 28) u99 99),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩,Z4231⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5523 u107 107),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1953,(R Z6632 u99 99),Z1953,Z1953⟩,(R u126 (R u121 Z3156 121) 126),(R Z4695 u117 117)⟩,⟨⟨(R Z943 u23 23),Z5658,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2250,Z6926,Z2250,Z2250⟩,Z3510,(R Z5210 u91 91)⟩,⟨⟨Z1358,(R Z5790 u107 107),Z1358,Z1358⟩,⟨(R Z2586 u54 54),Z7456,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3775,(R Z5338 u90 90)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5447 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1818,Z6348,Z1818,Z1818⟩,⟨(R u121 Z2950 121),(R Z7801 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4343 u91 91)⟩,⟨⟨Z701,Z5564,Z701,Z701⟩,⟨(R u7 Z1984 7),(R (R Z6830 u24 24) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3209 126),(R Z4954 u91 91)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5683 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2344 u111 111),Z7011,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3574,Z5242⟩,⟨⟨Z1497,(R Z5824 u117 117),Z1497,Z1497⟩,⟨Z2634,Z7537,Z2634,Z2634⟩,Z3826,(R Z5357 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20959 ok20959)
