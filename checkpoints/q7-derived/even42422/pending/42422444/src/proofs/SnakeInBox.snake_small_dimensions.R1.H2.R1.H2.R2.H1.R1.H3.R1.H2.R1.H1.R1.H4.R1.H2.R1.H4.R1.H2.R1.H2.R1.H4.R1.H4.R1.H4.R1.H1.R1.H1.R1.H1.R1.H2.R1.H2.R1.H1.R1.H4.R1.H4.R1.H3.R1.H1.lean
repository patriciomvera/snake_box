import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s42260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 1044943972181147718) (lf 57349)) (node (lf 12819095707) (lf 7527091322972686172188) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 1035947767908483130) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 828747003763834900) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 106507) (lf 864776894657298443) (lf 106507) (lf 106507)) (node (lf 88859811084653856798556166) (lf 981884780365135912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 909809595953266710) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 936831191771381782) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 119856096297012) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 8043645201829859950636) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 855775197792616456) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3383707) (lf 891800693055733792) (lf 3383707) (lf 3383707))) (node (node (lf 828750302433935496) (lf 1035937874786959432) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 7010591510958326464662) (lf 1008926169741606964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990912328639266970) (lf 7453178237092054122508) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522861) (lf 1044936280029069354) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 8043645193033766928412) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1679493) (lf 8043735284817523802176) (lf 1679493) (lf 1679493)) (node (lf 66527500754985) (lf 8560036929110215540756) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112711552868493) (lf 1116978478823964700) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727112241161) (lf 1035933474257109032) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510062301387) (lf 828739306377019400) (lf 121510062301387) (lf 121510062301387)) (node (lf 974903) (lf 747682206444732442) (lf 974903) (lf 974903))) (node (node (lf 12013707411) (lf 900819990092513334) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622121) (lf 8265096202707324796972) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 101164197281800) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 765702102512386084) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 1117009263874179083) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559213) (lf 7822284278442500816950) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 8560027917512914272268) (lf 6510338079) (lf 6510338079)) (node (lf 3440955) (lf 1044939578966605872) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 15100813457) (lf 9150539909450900865052) (lf 15100813457) (lf 15100813457)) (node (lf 15503843527) (lf 8486457146985404858440) (lf 15503843527) (lf 15503843527)) (node (lf 893005) (lf 8560226080294565445652) (lf 893005) (lf 893005))) (node (node (lf 385055) (lf 109960491499560) (lf 385055) (lf 385055)) (node (lf 783720904639398026) (lf 1008926169741606952) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 5682272789415183171592) (lf 6375989319) (lf 6375989319)) (node (lf 141303956185273) (lf 909831588668850202) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182981046450943836164) (lf 116557561364538) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864788446912544912) (lf 1035927976698888244) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16577716375) (lf 8781587002582412951560) (lf 16577716375) (lf 16577716375)) (node (lf 3277083) (lf 999889283538681892) (lf 3277083) (lf 3277083))) (node (node (lf 1279038238836817932) (lf 85765396955164) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222913568) (lf 8043735279319965663286) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332287299617) (lf 792710506137124876) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293511) (lf 130854635896942) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 3473791) (lf 1122439) (lf 1122439)) (node (lf 1351717) (lf 1116987273641295912) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 9150593979034708475980) (lf 15638012103) (lf 15638012103)) (node (lf 7449944113) (lf 747680007421476886) (lf 7449944113) (lf 7449944113))) (node (node (lf 1695903) (lf 918828887084204043) (lf 1695903) (lf 1695903)) (node (lf 103915728511147) (lf 7379517379178834346028) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750395977) (lf 7305631303900850290696) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018049) (lf 828753601639006240) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237139) (lf 1008911876090232843) (lf 1237139) (lf 1237139)) (node (lf 1387172460461588500) (lf 1116998268757737524) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909905947) (lf 8559955859918876213260) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162407) (lf 936853187238428710) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615939732) (lf 8043555121041219354652) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197630113) (lf 1116998268757737530) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564843680) (lf 8560181039900245147660) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244369) (lf 1044943977952641094) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548869) (lf 3211615) (lf 8560226109981379395658) (lf 548869)) (node (lf 14966841503) (lf 8486322014807327686684) (lf 14966841503) (lf 14966841503)) (node (lf 1646787) (lf 1117019159478976570) (lf 1646787) (lf 1646787)) (node (lf 135805726941351) (lf 6051252713483388846100) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155211) (lf 954848891969896476) (lf 1155211) (lf 1155211)) (node (lf 127005875298467) (lf 105557411708968) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698504387) (lf 909815093511405600) (lf 14698504387) (lf 14698504387)) (node (lf 2023635) (lf 1071939182068957206) (lf 2023635) (lf 2023635))) (node (node (lf 14026940553) (lf 123154631229492) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 7527172396562072010796) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 8560036922513145774088) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 8781587015776552484896) (lf 3260681) (lf 3260681))) (node (node (lf 101165808402568) (lf 981896878281670732) (lf 101165808402568) (lf 101165808402568)) (node (lf 9076653869361651826838) (lf 1117015860944044084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 8559982881516640485388) (lf 14832853197) (lf 14832853197)) (node (lf 3375413) (lf 936842186887659562) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 106113677910173) (lf 7527172387765978988572) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630151028807) (lf 8265123235300205346880) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500509225) (lf 104465953882132) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7526974222789667537028) (lf 3489988615) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 57727649128457) (lf 981894675969933352) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832771277) (lf 630578720528236552) (lf 14832771277) (lf 14832771277)) (node (lf 16712130743) (lf 7305703371390492999706) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 1008906381149601846) (lf 14161207443) (lf 14161207443)) (node (lf 3288703017) (lf 8486484153190006341676) (lf 3288703017) (lf 3288703017)) (node (lf 12544308436063486623764) (lf 936853185225162760) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195157) (lf 7674638258362913259556) (lf 3195157) (lf 3195157))) (node (node (lf 8043492070650799079562) (lf 1117012562409111563) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691372719) (lf 9150449851752004452406) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321435) (lf 7305658327697637818380) (lf 15101321435) (lf 15101321435)) (node (lf 3350935) (lf 8560181059691454447664) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 2617548835) (lf 8486511165991677591580) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874311) (lf 9150566955237920948296) (lf 57729796874311) (lf 57729796874311)) (node (lf 909415) (lf 828747003898052630) (lf 909415) (lf 909415))) (node (node (lf 1187979) (lf 119852807553035) (lf 1187979) (lf 1187979)) (node (lf 59926672416811) (lf 1117019159478976552) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027448519) (lf 675614716802023432) (lf 14027448519) (lf 14027448519)) (node (lf 136905708339384) (lf 909811793030365210) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 117108525670547) (lf 136348502523962) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 112155286782004) (lf 3691421747) (lf 3691421747)) (node (lf 135254830104726) (lf 5903624713299868942348) (lf 135254830104726) (lf 135254830104726)) (node (lf 3473693) (lf 7305703377987562766374) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682651) (lf 900805692213231644) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691389105) (lf 8265123229802647207990) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738332016672) (lf 891813890684928012) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3457353) (lf 1044943977549987910) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 136348502523915) (lf 1122313) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 109955995041832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638077641) (lf 9150566961834990714964) (lf 15638077641) (lf 15638077641)) (node (lf 7315529777) (lf 792716003695263766) (lf 7315529777) (lf 7315529777))) (node (node (lf 1140957193) (lf 1035922479140667403) (lf 1140957193) (lf 1140957193)) (node (lf 103915460059277) (lf 8264961094718503436332) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510223433) (lf 6272631650169745866760) (lf 6510223433) (lf 6510223433)) (node (lf 3195139) (lf 7305703374689027883040) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 1116998269764829248) (lf 12282159251) (lf 12282159251)) (node (lf 1396180759362289686) (lf 1008916274136809524) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1558297154224209946) (lf 6493929530858903093260) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 891803991590617126) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 85765799706652) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595480224) (lf 1035937872303685690) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1594330349826490402) (lf 8560226075896518934540) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3391829) (lf 999913479236993104) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 8560289163674697580624) (lf 286739)) (node (lf 53330676293663) (lf 918820090991296540) (lf 53330676293663) (lf 53330676293663)) (node (lf 14295867593) (lf 8265042170506912530496) (lf 14295867593) (lf 14295867593)) (node (lf 1108016365787996326) (lf 7305631310497920057364) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1155085) (lf 981870486713761803) (lf 1155085) (lf 1155085)) (node (lf 1035927981061849222) (lf 119852807700520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710733) (lf 1044949470611832912) (lf 59928551710733) (lf 59928551710733)) (node (lf 991349) (lf 855771900465643546) (lf 991349) (lf 991349))) (node (node (lf 7674638256168252833928) (lf 136347495333895) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 8486403088396713525292) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 855780695350837256) (lf 1745107) (lf 1745107)) (node (lf 3195149) (lf 8560289137286418513952) (lf 3195149) (lf 3195149))) (node (node (lf 32437539397651) (lf 1117004866834595916) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622839) (lf 918834384642457654) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 828750301761896460) (lf 15101304989) (lf 15101304989)) (node (lf 3506485) (lf 891813893100847152) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597603) (lf 3539313) (lf 1597603) (lf 1597603)) (node (lf 123708011454623) (lf 9150485866255372320796) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736546106405347334) (lf 9150593972437638709312) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16712016073) (lf 1044936278552674324) (lf 16712016073) (lf 16712016073))) (node (node (lf 139275) (lf 100064618266664) (lf 139275) (lf 139275)) (node (lf 1400875) (lf 954875276826345512) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 6124985639985762959368) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 104465953931290) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 105562176487482) (lf 1220629) (lf 1220629)) (node (lf 3288670225) (lf 9150620983040286703660) (lf 3288670225) (lf 3288670225)) (node (lf 14295916693) (lf 7453376393276635529224) (lf 14295916693) (lf 14295916693)) (node (lf 3211543) (lf 936849888569327652) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 1035951068926492768) (lf 1286173) (lf 1286173)) (node (lf 105565935550622) (lf 8265042165009354391606) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321375) (lf 8560036924712169029644) (lf 15101321375) (lf 15101321375)) (node (lf 3473729) (lf 1044931877553242160) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (node (lf 3422904355) (lf 819749693805658152) (lf 3422904355) (lf 3422904355)) (node (lf 57729259986953) (lf 8043735291414593568844) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927727) (lf 855771900197208086) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695889) (lf 126450682626059) (lf 1695889) (lf 1695889)) (node (lf 59926672416805) (lf 918828887084269612) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972619) (lf 828747002958528520) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 999883785980543002) (lf 2105533) (lf 2105533))) (node (node (lf 954848892909928580) (lf 900825487919087680) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959840803) (lf 126450682773556) (lf 3959840803) (lf 3959840803)) (node (lf 53332287332425) (lf 6493920523659648335884) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211553) (lf 104465954029606) (lf 3211553) (lf 3211553))) (node (node (lf 121506572230797) (lf 1008892084880736284) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744817) (lf 9150593966940080570422) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025113761) (lf 1044936278015803404) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244363) (lf 1044949475108126800) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760605864921497911300) (lf 85771235524636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611185285) (lf 123151745187880) (lf 11611185285) (lf 11611185285)) (node (lf 1044949476249747592) (lf 8486511200076538052698) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1657385143260282928) (lf 1044936278686892054) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 2214731785) (lf 3892740107) (lf 2214731785) (lf 2214731785)) (node (lf 846773498580123812) (lf 954857684640153644) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085573325) (lf 7305649318299359805448) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293443) (lf 8781442900588476366880) (lf 3293443) (lf 3293443))) (node (node (lf 12416376981) (lf 918844280247222283) (lf 12416376981) (lf 12416376981)) (node (lf 105015777091751) (lf 981896874993221684) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733373595) (lf 5903651734897633214476) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162411) (lf 999890383050309670) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 954848888547082268) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1008918473160097850) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 1071933684510818316) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178841) (lf 127556100358232) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 53330676293649) (lf 1116978477548388380) (lf 53330676293649) (lf 53330676293649)) (node (lf 14295834757) (lf 8043699256020504772672) (lf 14295834757) (lf 14295834757)) (node (lf 8121032807) (lf 6494001592850987663380) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000834017446539126980612) (lf 1035913683047514123) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 22542605918217) (lf 918839882200645672) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124497688531386380) (lf 6051162634893771505672) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 991351) (lf 7305649328194964455450) (lf 991351) (lf 991351))) (node (node (lf 1812127763) (lf 100064618299446) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 8265060173910305767468) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 8560081958509419560968) (lf 1794259) (lf 1794259)) (node (lf 3326221) (lf 7305658340891777351716) (lf 3326221) (lf 3326221))) (node (node (lf 85231410240267290920763402) (lf 1008922874092453972) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 172627285393434) (lf 1035927976698921014) (lf 172627285393434) (lf 172627285393434)) (node (lf 8265136760400524181660) (lf 720652912099065868) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3424567) (lf 891817191635730480) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (node (lf 106113677893777) (lf 9150503880653881835548) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007083520195) (lf 8486421118188385828936) (lf 127007083520195) (lf 127007083520195)) (node (lf 1949866) (lf 7674737328758622568468) (lf 1949866) (lf 1949866))) (node (node (lf 90119) (lf 105557411561483) (lf 90119) (lf 90119)) (node (lf 10994520702000933650442) (lf 981901273039798312) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449747535) (lf 7674512142180183867400) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988264583256) (lf 101165405241370) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46731190509573) (lf 109960491499578) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751766673) (lf 918834384642424884) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967005335) (lf 8560181037701221892104) (lf 14967005335) (lf 14967005335)) (node (lf 3326231) (lf 936853187104210980) (lf 3326231) (lf 3326231))) (node (node (lf 18143888187405) (lf 1117019160485757030) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 8043699250522946633782) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 765688908372852748) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 111063426596938) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 3359103) (lf 73735) (lf 73735)) (node (lf 11476983971) (lf 954857684640038952) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 8265123241897275113548) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976937) (lf 7305649325995941199894) (lf 7449976937) (lf 7449976937))) (node (node (lf 1302663) (lf 819749699241558060) (lf 1302663) (lf 1302663)) (node (lf 11068532859376786292748) (lf 1035922479140732972) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040845519) (lf 8559982879317617229832) (lf 16040845519) (lf 16040845519)) (node (lf 25636552814) (lf 6125057710773940551712) (lf 25636552814) (lf 25636552814))) (node (node (lf 1252030384766599174) (lf 954868679756480523) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 29140480991253) (lf 954868679756480564) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549291054346960968) (lf 7453151215494289850380) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3178789) (lf 101166210547750) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682637) (lf 7084324429206577840156) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557105825) (lf 954868679756480570) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564942032) (lf 7453376395475658784780) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457357) (lf 130854232637528) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13490004101) (lf 85770967138332) (lf 13490004101) (lf 13490004101)) (node (lf 56628540153895) (lf 864791188308672552) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175256455500821782538) (lf 891787500862357512) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 958547) (lf 7674737329858134196246) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 112155286732811) (lf 5436088337) (lf 5436088337)) (node (lf 846773498580074636) (lf 1116987273641410604) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123709085556881) (lf 8560027915313891016712) (lf 123709085556881) (lf 123709085556881)) (node (lf 3449251) (lf 1044936279357980704) (lf 3449251) (lf 3449251))) (node (node (lf 10805747849) (lf 1008916274136809483) (lf 10805747849) (lf 10805747849)) (node (lf 100617327796375) (lf 981901273039798324) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 6493947545257412608012) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391789) (lf 104465954062378) (lf 3391789) (lf 3391789))) (node (node (lf 10805829783) (lf 1116978477548339228) (lf 10805829783) (lf 10805829783)) (node (lf 1630403) (lf 1008922871206674490) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118798886) (lf 855766402504769556) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342681) (lf 936857580050448454) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 1071965570348023878) (lf 90117)) (node (lf 14966579355) (lf 7822239228152575868956) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 1117012562409111610) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 855768601528057876) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 221195) (lf 900805696441352220) (lf 221195) (lf 221195)) (node (lf 88859811120685952419553286) (lf 1008906378532012072) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980291) (lf 765696606900404250) (lf 13758980291) (lf 13758980291)) (node (lf 811059) (lf 8560226081394077073430) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 123151745187847) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 8265006130714777223212) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 7305658325498614562824) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178761) (lf 8560181050895361425440) (lf 3178761) (lf 3178761))) (node (node (lf 87970997764232) (lf 1117002667811340360) (lf 87970997764232) (lf 87970997764232)) (node (lf 9076653869361651925158) (lf 1035947767908483124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999919527894007962) (lf 7674539165976971395084) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178801) (lf 909831589742592042) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 10625756967207516225552) (lf 8265006121918684200988) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1745029) (lf 8265096213702441074752) (lf 1745029) (lf 1745029)) (node (lf 8121032777) (lf 7674638249566820237332) (lf 8121032777) (lf 8121032777))) (node (node (lf 95118293049477) (lf 94560953106439) (lf 95118293049477) (lf 95118293049477)) (node (lf 26940786647049) (lf 1116998268757737512) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 855760904141242376) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 7674611231267590848538) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 900819990360948790) (lf 14161191059) (lf 14161191059)) (node (lf 3288719401) (lf 8486457131592242069548) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 1044936277747367944) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 828759099465662500) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 1008926169741606923) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559197) (lf 8043645207327418089526) (lf 12953559197) (lf 12953559197)) (node (lf 6376087631) (lf 6494001588452941152268) (lf 6376087631) (lf 6376087631)) (node (lf 3473723) (lf 7674737344151785357360) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 15101075617) (lf 8265123215508996046876) (lf 15101075617) (lf 15101075617)) (node (lf 8486430125394151096454) (lf 9150539933640156676168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892973) (lf 999880487445659668) (lf 892973) (lf 892973))) (node (node (lf 647199) (lf 112159246352424) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 1117012562409111592) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 6051207670890045292552) (lf 7449731143) (lf 7449731143)) (node (lf 140754200477928) (lf 936853186433122330) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10182981059645553156114) (lf 119852807700491) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 105564995960976) (lf 1116992771199516724) (lf 105564995960976) (lf 105564995960976)) (node (lf 16577519767) (lf 1044909887320686600) (lf 16577519767) (lf 16577519767)) (node (lf 3375389) (lf 828755801064947750) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397525) (lf 819740897712603164) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691421881) (lf 8265096208204882935862) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457315920) (lf 8191147079233580695564) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342663) (lf 936857586492899398) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (node (lf 29139809902627) (lf 100059182432296) (lf 29139809902627) (lf 29139809902627)) (node (lf 13490512009) (lf 9150621000632472748108) (lf 13490512009) (lf 13490512009)) (node (lf 7449747505) (lf 6494019608349008805910) (lf 7449747505) (lf 7449747505))) (node (node (lf 1695919) (lf 954857688062918700) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 7527091331768779194412) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448841) (lf 720650713075810312) (lf 5436448841) (lf 5436448841)) (node (lf 17248821441) (lf 747685504979615776) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302679) (lf 1035933476472012864) (lf 1302679) (lf 1302679)) (node (lf 1499191) (lf 918844280247222324) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 8781316788803793485836) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 104464745431078) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939724) (lf 8264916049926136627228) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7121298999747529801888) (lf 918844280247222330) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153045214430625952) (lf 909804096448970764) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3260753) (lf 936859785918808138) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155659) (lf 3244383) (lf 999913472794493008) (lf 155659)) (node (lf 1318945) (lf 9150404801462079504412) (lf 1318945) (lf 1318945)) (node (lf 14295867587) (lf 7527172407557188288576) (lf 14295867587) (lf 14295867587)) (node (lf 131407143297191) (lf 6125039689778361270292) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 954848888546885643) (lf 1269899) (lf 1269899)) (node (lf 127005875364007) (lf 109955995090984) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 101166210785318) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 6051252716781923729434) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 126452897726516) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 7822320301741961707564) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 8781397851398063046664) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 999887084515426336) (lf 3293449) (lf 3293449))) (node (node (lf 101165808386184) (lf 1008918475777507404) (lf 101165808386184) (lf 101165808386184)) (node (lf 9076653868811560468630) (lf 1117019159478976564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 8781343810401557757964) (lf 14832853149) (lf 14832853149)) (node (lf 3391797) (lf 1044928579018358826) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 123705863954589) (lf 7822320292945868685340) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027628456416746422278) (lf 8486484164185122619456) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16712016103) (lf 909828289731313684) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046280383705464964) (lf 9060122664) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10920940892388331929636) (lf 1008916274136809512) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14027432077) (lf 8559919828922833928200) (lf 14027432077) (lf 14027432077)) (node (lf 2023655) (lf 792718202718519322) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 1008906378532012043) (lf 12013756563) (lf 12013756563)) (node (lf 4362477613) (lf 9150566939844758159404) (lf 4362477613) (lf 4362477613)) (node (lf 1531287650685304852) (lf 104462732165128) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3227925) (lf 792723700276658212) (lf 3227925) (lf 3227925))) (node (node (lf 981871590655615114) (lf 1117012563684425818) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691372703) (lf 7527172402059630149686) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195727) (lf 7674593209172499939340) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375425) (lf 936845485422542896) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 2885984291) (lf 9150593952646429409308) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 8486511190180933402696) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927727) (lf 855768601662275606) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187975) (lf 123154362794024) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 819749693805723692) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 5903651732698609958920) (lf 14966989007) (lf 14966989007)) (node (lf 140754200363192) (lf 936833390794637338) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10537312389) (lf 136347495383051) (lf 10537312389) (lf 10537312389)) (node (lf 3959857203) (lf 116553870164020) (lf 3959857203) (lf 3959857203)) (node (lf 135254024700054) (lf 6051198665889813790732) (lf 135254024700054) (lf 135254024700054)) (node (lf 3490077) (lf 7674638259462424887334) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 918820090991149084) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 8486484158687564480566) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401054597152) (lf 909828289194442764) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490121) (lf 1071965575314260038) (lf 3490121) (lf 3490121)))) (node (node (node (lf 40134926016521) (lf 85764591550475) (lf 40134926016521) (lf 40134926016521)) (node (lf 10773096719422698307588) (lf 112155286732840) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027399305) (lf 8486511196778003169364) (lf 14027399305) (lf 14027399305)) (node (lf 7047094321) (lf 104465953898518) (lf 7047094321) (lf 7047094321))) (node (node (lf 2214731789) (lf 1116987273641295883) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511141) (lf 9150404810258172526636) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750363153) (lf 6493992579054663139336) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227907) (lf 7674638256163890004000) (lf 3227907) (lf 3227907))) (node (node (lf 12282224791) (lf 1116998268757737483) (lf 12282224791) (lf 12282224791)) (node (lf 11437512780695877238806) (lf 1035937872303685684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558295504352788506) (lf 855766401967898636) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326247) (lf 8191246172719034187814) (lf 3326247) (lf 3326247))) (node (node (lf 2214846491) (lf 864776894657495068) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933327044768) (lf 1117002666804314170) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1908901) (lf 8781587004781436207116) (lf 1908901) (lf 1908901)) (node (lf 3424597) (lf 1044949475510779984) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 8781650092559614853200) (lf 548883)) (node (lf 35736342732817) (lf 954848888547131420) (lf 35736342732817) (lf 35736342732817)) (node (lf 1679561) (lf 8486403099391829803072) (lf 1679561) (lf 1679561)) (node (lf 1108013067185733798) (lf 720657310145576980) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 42334217805837) (lf 1008892084880637959) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035927981531652230) (lf 123151745237032) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928820162573) (lf 5460866824533992112136) (lf 59928820162573) (lf 59928820162573)) (node (lf 958549) (lf 7305631313796454940698) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 136348502523956) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 9150485875051465343020) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 7305703361494888349704) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 8781695102167609573408) (lf 3244301) (lf 3244301))) (node (node (lf 50029725442067) (lf 1117004865827602443) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711688377) (lf 954863182198292534) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 855771899526119436) (lf 14832804045) (lf 14832804045)) (node (lf 3522869) (lf 936849889374634032) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 7822338307344378200092) (lf 10805813393) (lf 10805813393)) (node (lf 12027736546106338197510) (lf 9150620994035402981440) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355080093896) (lf 891817189756682260) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 253969) (lf 100059182333963) (lf 253969) (lf 253969)) (node (lf 90067113590792198824411146) (lf 981896874993221672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 6493920521460625080328) (lf 5436465227) (lf 5436465227)) (node (lf 66528440295513) (lf 891813891624452122) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 29139004465171) (lf 105557411708939) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362477585) (lf 100059450884148) (lf 4362477585) (lf 4362477585)) (node (lf 14832803989) (lf 7674737322161552801800) (lf 14832803989) (lf 14832803989)) (node (lf 3227927) (lf 101166076330020) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 1117015861950873696) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935485086) (lf 8486403093894271664182) (lf 105565935485086) (lf 105565935485086)) (node (lf 14967070927) (lf 828755799320117260) (lf 14967070927) (lf 14967070927)) (node (lf 3506497) (lf 1071953475720118320) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1220741) (lf 3473789) (lf 1220741) (lf 1220741)) (node (lf 11208532131) (lf 864785690750451752) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 8265096220299510841420) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911055) (lf 720658409657204758) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302667) (lf 136348502523944) (lf 1302667) (lf 1302667)) (node (lf 11068262641749675245580) (lf 954857684640104492) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 855768600722751496) (lf 16040714443) (lf 16040714443)) (node (lf 1810621) (lf 1044919782925336602) (lf 1810621) (lf 1810621))) (node (node (lf 1237015) (lf 918839882200645643) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 136347495383092) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 828743704692031500) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 891813892429758502) (lf 3244321) (lf 3244321))) (node (node (lf 88521223348365) (lf 1035913683047612444) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 9150620988537844842550) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490593) (lf 909831587729326092) (lf 141302345490593) (lf 141302345490593)) (node (lf 3375437) (lf 1071971072872398928) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9740205152082650513412) (lf 819740897712504839) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 94569074278532) (lf 126450682724392) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 9150593986731289870426) (lf 1663051) (lf 1663051)) (node (lf 1657385142991847472) (lf 936853186164686870) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 3288473609) (lf 9328607284) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 981879282807029804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573321) (lf 7453223270889304653832) (lf 123709085573321) (lf 123709085573321)) (node (lf 3318163) (lf 104465953980448) (lf 3318163) (lf 3318163))) (node (node (lf 10805764233) (lf 954873081225707592) (lf 10805764233) (lf 10805764233)) (node (lf 105015777091735) (lf 1008918473160097844) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066955) (lf 6051225687487578062860) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 1044926379995103270) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 981870486713958428) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 1035940071326974010) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616103) (lf 8560289126291302236172) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211609) (lf 130854635290712) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 10625612834976808796176) (lf 7379562406379015110684) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1646725) (lf 8265060184905422045248) (lf 1646725) (lf 1646725)) (node (lf 7047274569) (lf 828753600833699860) (lf 7047274569) (lf 7047274569))) (node (node (lf 81000834017453136196747268) (lf 1116978477548142599) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 57727112241189) (lf 954868679756480552) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495254455082893324) (lf 6124949611188743929864) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8121147495) (lf 738675007189975066) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 100059450884107) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 8486421102795223040044) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 104465953783816) (lf 1728707) (lf 1728707)) (node (lf 3162383) (lf 747687704002871332) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 1035944471588290644) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 172627285327898) (lf 1116992771199549494) (lf 172627285327898) (lf 172627285327898)) (node (lf 1826911) (lf 8781370831999322030092) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 909831590145245232) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 123705863938193) (lf 8043735265026314502172) (lf 123705863938193) (lf 123705863938193)) (node (lf 13893181639) (lf 9150503904843137646664) (lf 13893181639) (lf 13893181639)) (node (lf 15973564586) (lf 891794095985967124) (lf 15973564586) (lf 15973564586))) (node (node (lf 253963) (lf 105562444922920) (lf 253963) (lf 253963)) (node (lf 11745468587) (lf 1008922871206674472) (lf 11745468587) (lf 11745468587)) (node (lf 5302214727) (lf 666607517547266056) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988130267224) (lf 999900282681540634) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 46732801187861) (lf 112155286781963) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446912544912) (lf 954863182198259764) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14161600663) (lf 909801897425715208) (lf 14161600663) (lf 14161600663)) (node (lf 3162395) (lf 7674737337554715590692) (lf 3162395) (lf 3162395))) (node (node (lf 10477894764999764770828) (lf 1117019159478976523) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 21475369008) (lf 8265060179407863906358) (lf 21475369008) (lf 21475369008)) (node (lf 53332690018385) (lf 8191120057635816423436) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211591) (lf 114361961480272) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 12013854883) (lf 981879282806915112) (lf 12013854883) (lf 12013854883)) (node (lf 12101532535098593321030) (lf 8486484170782192386124) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7449976913) (lf 738672808166719510) (lf 7449976913) (lf 7449976913))) (node (node (lf 1433735) (lf 819749693805658123) (lf 1433735) (lf 1433735)) (node (lf 11068532857727317475340) (lf 1116987273641361452) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1712209) (lf 6051252706886319079432) (lf 1712209) (lf 1712209)) (node (lf 25636552798) (lf 6493992592248802672672) (lf 25636552798) (lf 25636552798))) (node (node (lf 1252030385236402182) (lf 954868683447631936) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1387172460461703204) (lf 981890277923356724) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549304248956297300) (lf 7674512144379207122956) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3195173) (lf 999900283486847014) (lf 3195173) (lf 3195173))) (node (node (lf 103914386137229) (lf 7379472334386467536924) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288670369) (lf 981890277923356730) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976714698912) (lf 7674737324360576057356) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490125) (lf 1044957171689521246) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13490069641) (lf 85765799510027) (lf 13490069641) (lf 13490069641)) (node (lf 56628540137507) (lf 900819985864507432) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175256455500754599946) (lf 666609718516678668) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 958515) (lf 891795195497594902) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 116557292929076) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 7379562415175108132908) (lf 1433647) (lf 1433647)) (node (lf 123709085524113) (lf 8781388844198808289288) (lf 123709085524113) (lf 123709085524113)) (node (lf 3482023) (lf 936853186835775520) (lf 3482023) (lf 3482023))) (node (node (lf 12416458901) (lf 1035937872303685639) (lf 12416458901) (lf 12416458901)) (node (lf 105015642742935) (lf 1008922871206674484) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867210) (lf 828747003226963980) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3440941) (lf 891813892698193962) (lf 3440941) (lf 3440941))) (node (node (lf 12819112095) (lf 819740897981153308) (lf 12819112095) (lf 12819112095)) (node (lf 1663171) (lf 1035944469373550650) (lf 1663171) (lf 1663171)) (node (lf 108203214755541699262988326) (lf 675621313871790100) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359067) (lf 8191291226307494019142) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 8560289158177139441734) (lf 155653)) (node (lf 12819095703) (lf 8043600157037493141532) (lf 12819095703) (lf 12819095703)) (node (lf 13758963907) (lf 1035951066443415610) (lf 13758963907) (lf 13758963907)) (node (lf 128108608413863) (lf 7305604288900155785236) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 352267) (lf 900805696709787676) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 1035927976698888232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698520779) (lf 909811794976522266) (lf 14698520779) (lf 14698520779)) (node (lf 679987) (lf 999881586957287446) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 123154362794036) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 8486367059599694495788) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322158224) (lf 7674593206973476683784) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211529) (lf 936836689329520672) (lf 3211529) (lf 3211529))) (node (node (lf 101165808402580) (lf 954875276826345483) (lf 101165808402580) (lf 101165808402580)) (node (lf 9076653869361651925142) (lf 1117012562409111604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 693631314334793740) (lf 15101305051) (lf 15101305051)) (node (lf 3244337) (lf 104465013866538) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 10625756967207516209168) (lf 8486367050803601473564) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 954875284611940484) (lf 8486457142587358347328) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 8121032745) (lf 792714904183635988) (lf 8121032745) (lf 8121032745))) (node (node (lf 112711552966797) (lf 94567060045864) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128485) (lf 918844280247222312) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832738507) (lf 7305541231908302716936) (lf 14832738507) (lf 14832738507)) (node (lf 16712130791) (lf 765696604954247194) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 954863185621057590) (lf 10403111059) (lf 10403111059)) (node (lf 4362477615) (lf 9150539918246993887276) (lf 4362477615) (lf 4362477615)) (node (lf 48933972369429) (lf 1071957875511640072) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326223) (lf 855780697229885476) (lf 3326223) (lf 3326223))) (node (node (lf 120407194820755) (lf 1008926172627337306) (lf 120407194820755) (lf 120407194820755)) (node (lf 12684992669) (lf 8265006136212335362102) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 828753600296828940) (lf 6376087583) (lf 6376087583)) (node (lf 3506491) (lf 891809489148756016) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 8265006124671624773776) (lf 8486484144393913319452) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1646665) (lf 8265123239698251857992) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 1044916484390453268) (lf 7315497005) (lf 7315497005))) (node (node (lf 647215) (lf 116557292929064) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 1035951066443415592) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 7305586267904576503816) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315186360) (lf 104463940124698) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312403) (lf 123154631229498) (lf 10537312403) (lf 10537312403)) (node (lf 105564995944592) (lf 105557411708980) (lf 105564995944592) (lf 105564995944592)) (node (lf 135254830104774) (lf 5534689831825006821388) (lf 135254830104774) (lf 135254830104774)) (node (lf 3391773) (lf 828759099599880230) (lf 3391773) (lf 3391773))) (node (node (lf 88521223397517) (lf 85765799608348) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421873) (lf 8486457137089800208438) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457315872) (lf 8560081960708442816524) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408201) (lf 108863999901766) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1368199) (lf 3539327) (lf 1368199) (lf 1368199)) (node (lf 29140078370853) (lf 3892740136) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035271) (lf 8265123246295321624660) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315726417) (lf 855780696290361366) (lf 7315726417) (lf 7315726417))) (node (node (lf 7600842271574581133446) (lf 981879282806915083) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915460059301) (lf 7822239236948668891180) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388905489) (lf 8560009900915381501960) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303889002688) (lf 8560036935707285307424) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1499287) (lf 1035933474257109003) (lf 1499287) (lf 1499287)) (node (lf 30239992635415) (lf 954873077803057204) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275530) (lf 6051207673089068548108) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 1044939578295517222) (lf 3227943) (lf 3227943))) (node (node (lf 8117414155484147122316) (lf 9150359765465805717532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545776) (lf 954873077803057210) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913024067) (lf 936825694213242892) (lf 6913024067) (lf 6913024067)) (node (lf 3342673) (lf 111063425810506) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 1044949469739286608) (lf 286731)) (node (lf 35736342749213) (lf 864776894657544220) (lf 35736342749213) (lf 35736342749213)) (node (lf 1679555) (lf 7822320312737077985344) (lf 1679555) (lf 1679555)) (node (lf 135805189808295) (lf 828750302298767380) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1400971) (lf 954848892238331932) (lf 1400971) (lf 1400971)) (node (lf 819750800901554310) (lf 112155286781992) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 1044931878425788464) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 6125039693076896153626) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 126450682724363) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 8043681230626878980140) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 6494019600652427411464) (lf 6107586627) (lf 6107586627)) (node (lf 3326217) (lf 1044923081460219936) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 1008918473160097803) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 864791188308705334) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 6051252709085342334988) (lf 15101305045) (lf 15101305045)) (node (lf 3424565) (lf 1071950177185234986) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 12953329823) (lf 8265042150715703230492) (lf 12953329823) (lf 12953329823)) (node (lf 98531217785703672605851654) (lf 9150566950839874437184) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257865) (lf 936849887495585812) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046286980976582794) (lf 3489988619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10920940888539839889416) (lf 1035937872303685672) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14832738445) (lf 5682263782215928414216) (lf 14832738445) (lf 14832738445)) (node (lf 16577781943) (lf 8191147086930162090010) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 1035927978913873974) (lf 14161240211) (lf 14161240211)) (node (lf 3288702993) (lf 8486511174787770613804) (lf 3288702993) (lf 3288702993)) (node (lf 1531287650886656020) (lf 1044939576282251272) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 3326229) (lf 8560081973902582349860) (lf 3326229) (lf 3326229))) (node (node (lf 981870491076804746) (lf 1035951068658057312) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 864796144030826654) (lf 7822320307239519846454) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195679) (lf 747674509863337996) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408193) (lf 8191291214212866113584) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 6644080675) (lf 9150620974244193681436) (lf 6644080675) (lf 6644080675)) (node (lf 57730333745223) (lf 9150593976835685220424) (lf 57730333745223) (lf 57730333745223)) (node (lf 909391) (lf 7305604289999667413014) (lf 909391) (lf 909391))) (node (node (lf 1302673) (lf 123151745089547) (lf 1302673) (lf 1302673)) (node (lf 59926403964965) (lf 864785690750517292) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040730831) (lf 6051225685288554807304) (lf 16040730831) (lf 16040730831)) (node (lf 25502318700) (lf 8191291202118238208026) (lf 25502318700) (lf 25502318700))) (node (node (lf 14295474325) (lf 136348770959418) (lf 14295474325) (lf 14295474325)) (node (lf 3557187603) (lf 119852807700532) (lf 3557187603) (lf 3557187603)) (node (lf 135254830006422) (lf 6124985642184786214924) (lf 135254830006422) (lf 135254830006422)) (node (lf 3522845) (lf 792724799788285990) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186389) (lf 954848888546983964) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197744825) (lf 9150566945342316298294) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025212113) (lf 936849886958714892) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162443) (lf 1044946176573243466) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740061023700435124228) (lf 774704900767711243) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10773132748219717271556) (lf 116553870114856) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15638012041) (lf 9150593983432754987092) (lf 15638012041) (lf 15638012041)) (node (lf 1657385143260479568) (lf 101165136805910) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 3288473613) (lf 100064618266676) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 900814488306401324) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 828752500516749320) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3252619) (lf 792721501253402656) (lf 3252619) (lf 3252619))) (node (node (lf 10805764245) (lf 1116998270033264704) (lf 10805764245) (lf 10805764245)) (node (lf 105015777091763) (lf 1117002666804314164) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350219) (lf 7305586270103599759372) (lf 122610379350219) (lf 122610379350219)) (node (lf 3424553) (lf 8560181054193896308774) (lf 3424553) (lf 3424553))) (node (node (lf 2214846487) (lf 900805692213329948) (lf 2214846487) (lf 2214846487)) (node (lf 9445602263833815416992) (lf 954875276826345530) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1900708) (lf 999876089399148556) (lf 1900708) (lf 1900708)) (node (lf 3490133) (lf 1071971073275052112) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 1044957166320730200) (lf 548899)) (node (lf 53328528777233) (lf 981870486714007580) (lf 53328528777233) (lf 53328528777233)) (node (lf 13758963845) (lf 9150485886046581620800) (lf 13758963845) (lf 13758963845)) (node (lf 1108016365720617126) (lf 828752501322055700) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 80999653353768227677749252) (lf 1008892084880637963) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 136347495383080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495254455284244554) (lf 5682227753418909384712) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 958517) (lf 7674566195271317061658) (lf 958517) (lf 958517))) (node (node (lf 1543675923) (lf 136347495333899) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 7822338316140471222316) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 7674638242969750470664) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 6494001601647080685604) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 981901276059746388) (lf 50031738724379) (lf 50031738724379)) (node (lf 136352328261814) (lf 981884780365168694) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 7305631306099873546252) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 101166881636400) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (node (lf 12953329821) (lf 8043699236229295472668) (lf 12953329821) (lf 12953329821)) (node (lf 113812943986883) (lf 8043699260418551283784) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040681643) (lf 936853186030469140) (lf 16040681643) (lf 16040681643))) (node (node (lf 385041) (lf 3892641803) (lf 385041) (lf 385041)) (node (lf 10994466657705893576714) (lf 1008918473160097832) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465223) (lf 855765302187819016) (lf 5436465223) (lf 5436465223)) (node (lf 13872496543863466164312) (lf 909828290133966874) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46732801122323) (lf 105562444922938) (lf 46732801122323) (lf 46732801122323)) (node (lf 91880723694654925561987088) (lf 864791188308672564) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120960574963860) (lf 891787498916200456) (lf 120960574963860) (lf 120960574963860)) (node (lf 3277079) (lf 1044936279626416164) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 1117015860944044043) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 9150485880549023481910) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967070879) (lf 855777397084340236) (lf 14967070879) (lf 14967070879)) (node (lf 3522881) (lf 8560289146082511536176) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1351813) (lf 3506557) (lf 1351813) (lf 1351813)) (node (lf 11476967587) (lf 900814488306286632) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 8486457149184428113996) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911023) (lf 6272631657866327261206) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433739) (lf 136347495235595) (lf 1433739) (lf 1433739)) (node (lf 11068532859376786292772) (lf 981879282806980652) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972615) (lf 7305604282303086018568) (lf 14966972615) (lf 14966972615)) (node (lf 17181671612) (lf 1071941381092212762) (lf 17181671612) (lf 17181671612))) (node (node (lf 10256632915856606773254) (lf 954868679756480519) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 900825483422728244) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 855765302456254476) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 909828290939273254) (lf 3277089) (lf 3277089))) (node (node (lf 103914654638229) (lf 1116978477548240924) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171377) (lf 900825483422728250) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709890896033) (lf 936853185493598220) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391821) (lf 122058139484248) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205152083120300038) (lf 819740903148535836) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 30239724216359) (lf 136347495333928) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 9150621008329054142554) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657384043480219696) (lf 104463671689238) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 5435957257) (lf 105557411659787) (lf 5435957257) (lf 5435957257)) (node (lf 846773498580123788) (lf 1008900880973905964) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 123709085556937) (lf 7674584199774221926408) (lf 123709085556937) (lf 123709085556937)) (node (lf 3350935) (lf 936849888300892192) (lf 3350935) (lf 3350935))) (node (node (lf 12416458903) (lf 1008916274136809479) (lf 12416458903) (lf 12416458903)) (node (lf 105015642841255) (lf 1035940071326974004) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 6125012663782550487052) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 1071947978161979430) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 1008892084880834588) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 1117004865827602490) (lf 6644359235) (lf 6644359235)) (node (lf 57731273252903) (lf 8781650055176219508748) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227993) (lf 909835982286176326) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 10625756950164884652048) (lf 7527136358968959959068) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1745101) (lf 8486421113790339317824) (lf 1745101) (lf 1745101)) (node (lf 7047274537) (lf 855775198597922836) (lf 7047274537) (lf 7047274537))) (node (node (lf 95118293082253) (lf 1116978478555529244) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786663433) (lf 981890277923356712) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495254455284244492) (lf 6272523563778688778248) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 8121147447) (lf 8560027925209495666714) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 864791188308672523) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 9150503889449974857772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 891813890416492552) (lf 1728659) (lf 1728659)) (node (lf 3211535) (lf 8560036937906308562980) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 1035944469373550603) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 7379562420672666271798) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338139) (lf 7674584201973245181964) (lf 6510338139) (lf 6510338139)) (node (lf 3359035) (lf 936853187909517360) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454621) (lf 8265096193911231774748) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503794375) (lf 8043735289215570313288) (lf 15503794375) (lf 15503794375)) (node (lf 1654954) (lf 8191246162823429537812) (lf 1654954) (lf 1654954))) (node (node (lf 385035) (lf 109960223064104) (lf 385035) (lf 385035)) (node (lf 11611234467) (lf 1035944469373550632) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 8191020976244990836744) (lf 6375989323) (lf 6375989323)) (node (lf 141303956299961) (lf 1044936278955327514) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 46732801122309) (lf 116557292929082) (lf 46732801122309) (lf 46732801122309)) (node (lf 105564995961004) (lf 981884780365135924) (lf 105564995961004) (lf 105564995961004)) (node (lf 16577716423) (lf 936823495189987336) (lf 16577716423) (lf 16577716423)) (node (lf 3195163) (lf 891802892078989348) (lf 3195163) (lf 3195163))) (node (node (lf 1279039888305635348) (lf 1117019160754192486) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 21475368992) (lf 8486421108292781178934) (lf 21475368992) (lf 21475368992)) (node (lf 53332690018337) (lf 7305703363693911605260) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227975) (lf 12752191576) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (node (lf 12013887651) (lf 1008900880973791272) (lf 12013887651) (lf 12013887651)) (node (lf 12101532535098593320968) (lf 9150566957436944203852) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7449976881) (lf 828753600967917590) (lf 7449976881) (lf 7449976881))) (node (node (lf 1695879) (lf 94561892663307) (lf 1695879) (lf 1695879)) (node (lf 11068532859376786243596) (lf 819749694074175532) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750412361) (lf 6125039683181291503624) (lf 53331750412361) (lf 53331750412361)) (node (lf 25636487262) (lf 8560027928508030550048) (lf 25636487262) (lf 25636487262))) (node (node (lf 10256632915856606773254) (lf 981890277923356683) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387172460461703188) (lf 1008911876090232884) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1549304248956297288) (lf 666609716570521612) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3227941) (lf 1044936279760633894) (lf 3227941) (lf 3227941))) (node (node (lf 6936696433977169445004) (lf 7527046286976412385308) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197695665) (lf 1008911876090232890) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564941984) (lf 891789697939456012) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178833) (lf 936857586895552582) (lf 3178833) (lf 3178833)))) (node (node (node (lf 900799099506311300) (lf 85771235573788) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 56628540203047) (lf 918834384642424872) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416455883) (lf 936825696159399948) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 8191246163922941165590) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 116553870114827) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 7527136367765052981292) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322191048) (lf 6494001586253917896712) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3514795) (lf 104464342777888) (lf 3514795) (lf 3514795))) (node (node (lf 12416360585) (lf 1035937874518523976) (lf 12416360585) (lf 12416360585)) (node (lf 135802505322663) (lf 1035944469373550644) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253867162) (lf 855768600991186956) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3457325) (lf 909828291207708714) (lf 3457325) (lf 3457325))) (node (node (lf 14966595743) (lf 7084369465202851627036) (lf 14966595743) (lf 14966595743)) (node (lf 1728707) (lf 1117009263874179130) (lf 1728707) (lf 1728707)) (node (lf 135805726957799) (lf 6051225691885624573972) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391835) (lf 8560226107782356140102) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 936859779073704010) (lf 286725)) (node (lf 14966579351) (lf 8264961085922410414108) (lf 14966579351) (lf 14966579351)) (node (lf 14295834819) (lf 1117015860944044090) (lf 14295834819) (lf 14295834819)) (node (lf 135805726941383) (lf 693635712381304852) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 918820090991050763) (lf 614411) (lf 614411)) (node (lf 100617059360931) (lf 1116992771199516712) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698537163) (lf 104464343015456) (lf 14698537163) (lf 14698537163)) (node (lf 13651122103079349665842) (lf 1044917583902081046) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879456905) (lf 123151745187851) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 9150449846254446313516) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229187940496) (lf 747672310840082440) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227913) (lf 8560226086891635212320) (lf 3227913) (lf 3227913))) (node (node (lf 101165137297544) (lf 981896874993221643) (lf 101165137297544) (lf 101165137297544)) (node (lf 9076626847213796245654) (lf 1035951066443415604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 8191048000041778364428) (lf 14832853205) (lf 14832853205)) (node (lf 3309873) (lf 999903582290165802) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 10805829789) (lf 9150449837458353291292) (lf 10805829789) (lf 10805829789)) (node (lf 1630279) (lf 9150539929242110165056) (lf 1630279) (lf 1630279)) (node (lf 7047028777) (lf 8560081965106489327636) (lf 7047028777) (lf 7047028777))) (node (node (lf 6346382602072256233604) (lf 94560953106443) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57727112224777) (lf 954873077803057192) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980237) (lf 7453115184498247565320) (lf 13758980237) (lf 13758980237)) (node (lf 2040055) (lf 8191120065332397817882) (lf 2040055) (lf 2040055))) (node (node (lf 12013723795) (lf 981884783385329718) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605737) (lf 8265123224305089069100) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531287650886656082) (lf 891817188951375880) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 3178773) (lf 7305703376888051138596) (lf 3178773) (lf 3178773))) (node (node (lf 711654513434574986) (lf 1035947767908483083) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565801250972) (lf 8486367065097252634678) (lf 105565801250972) (lf 105565801250972)) (node (lf 12913153249393756454942) (lf 855775198061051916) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522875) (lf 8191246178216592326704) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 1335331) (lf 9150566931048665137180) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 8486484168583169130568) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 1071938082557329428) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 116553870016523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 1117015860944044072) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 7674521149379438624776) (lf 14027448523) (lf 14027448523)) (node (lf 140754200477880) (lf 999903581216423962) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14295408787) (lf 126450682773515) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 109955995090996) (lf 1466419) (lf 1466419)) (node (lf 122059885166742) (lf 5682263784414951669772) (lf 122059885166742) (lf 122059885166742)) (node (lf 3440925) (lf 855780697364103206) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638235) (lf 864776894657396764) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691421857) (lf 9150539923744552026166) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457250336) (lf 104465953816588) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424585) (lf 999907981276201030) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1630343) (lf 9060024331) (lf 1630343) (lf 1630343)) (node (lf 29139809902597) (lf 105557411659816) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595147913) (lf 8486484175180238897236) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726385) (lf 7674638250666331865110) (lf 7315726385) (lf 7315726385))) (node (node (lf 1187857) (lf 1008900880973791243) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 8043600165833586163756) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 6125057697579801018376) (lf 6510223437) (lf 6510223437)) (node (lf 3187075) (lf 8781397864592202580000) (lf 3187075) (lf 3187075))) (node (node (lf 10671546515) (lf 1035933476740448320) (lf 10671546515) (lf 10671546515)) (node (lf 1396180759362289702) (lf 981894675969933364) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1558297154224275482) (lf 6272568601973985820684) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 7674737338654227218470) (lf 3260711) (lf 3260711))) (node (node (lf 8117414157133615890572) (lf 819740897712701468) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 1008916274136809530) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913024035) (lf 8191291194421656813580) (lf 6913024035) (lf 6913024035)) (node (lf 3375445) (lf 114361960693840) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 1071971067906162768) (lf 548875)) (node (lf 53328528793629) (lf 900805692213379100) (lf 53328528793629) (lf 53328528793629)) (node (lf 1745091) (lf 8043681241621995257920) (lf 1745091) (lf 1745091)) (node (lf 1108016365787996358) (lf 855771900062990356) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1663115) (lf 981870486713761799) (lf 1663115) (lf 1663115)) (node (lf 1035923583015338118) (lf 116553870164008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 114361960931408) (lf 44535388921869) (lf 44535388921869)) (node (lf 16510501042) (lf 828750302701420570) (lf 16510501042) (lf 16510501042))) (node (node (lf 14027202705) (lf 126453166161972) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 8265042159511796252716) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 828759097586614280) (lf 6107586579) (lf 6107586579)) (node (lf 3178765) (lf 1071944679627096096) (lf 3178765) (lf 3178765))) (node (node (lf 50029859676187) (lf 1035940071326973963) (lf 50029859676187) (lf 50029859676187)) (node (lf 136902151184567) (lf 900819985864540214) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305037) (lf 6125039685380314759180) (lf 15101305037) (lf 15101305037)) (node (lf 3473717) (lf 104465954111536) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (node (lf 15100813471) (lf 8486403079600620503068) (lf 15100813471) (lf 15100813471)) (node (lf 12027736542807803314182) (lf 8486511185782886891584) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835915977) (lf 101165002588180) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7527046286980775231620) (lf 100059182333959) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10920940892388331929608) (lf 1117002666804314152) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 990906280989769868) (lf 5903624711100845686792) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023607) (lf 8560081968405024210970) (lf 2023607) (lf 2023607))) (node (node (lf 7748434236364146507923) (lf 1116992772206690358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477609) (lf 9150593961442522431532) (lf 4362477609) (lf 4362477609)) (node (lf 14832804051) (lf 1071961174046523400) (lf 14832804051) (lf 14832804051)) (node (lf 3162391) (lf 104465954013220) (lf 3162391) (lf 3162391))) (node (node (lf 981871590588432522) (lf 1035951066443415563) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105565935550638) (lf 8043681236124437119030) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101321423) (lf 8191102043237306908684) (lf 15101321423) (lf 15101321423)) (node (lf 3440961) (lf 999895880608448560) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155205) (lf 3416479) (lf 1155205) (lf 1155205)) (node (lf 2886000675) (lf 94561490010152) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 9150620998433449492552) (lf 48933166964745) (lf 48933166964745)) (node (lf 909359) (lf 693636811892932630) (lf 909359) (lf 909359))) (node (node (lf 1433745) (lf 126452897726504) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 900814488306352172) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 6272586614173472079880) (lf 13893198023) (lf 13893198023)) (node (lf 2105565) (lf 8560226083593100328986) (lf 2105565) (lf 2105565))) (node (node (lf 14295408773) (lf 900825487650652224) (lf 14295408773) (lf 14295408773)) (node (lf 3959873587) (lf 123151745237044) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568218308758) (lf 6272559594774731063308) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3178785) (lf 8560081975002093977638) (lf 3178785) (lf 3178785))) (node (node (lf 103914386186381) (lf 981870486713860124) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691323553) (lf 8486511180285328752694) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490641) (lf 101164465717260) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195211) (lf 114361558040656) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205138888510980100) (lf 85765396856843) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611185315) (lf 119852807651368) (lf 11611185315) (lf 11611185315)) (node (lf 128107132035209) (lf 9150621005030519259220) (lf 128107132035209) (lf 128107132035209)) (node (lf 1657385143260479536) (lf 999900282413105174) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 5435957261) (lf 100059182432267) (lf 5435957261) (lf 5435957261)) (node (lf 103915728511117) (lf 918828887084318764) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858317001) (lf 855774098280972296) (lf 114912858317001) (lf 114912858317001)) (node (lf 3260675) (lf 8560081971703559094304) (lf 3260675) (lf 3260675))) (node (node (lf 10134659209) (lf 918844284206678088) (lf 10134659209) (lf 10134659209)) (node (lf 101717107957927) (lf 954875276826345524) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 675616915825278988) (lf 122610379350171) (lf 122610379350171)) (node (lf 3457321) (lf 936839987864404006) (lf 3457321) (lf 3457321))) (node (node (lf 6375612447) (lf 918820090991247388) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 981896874993221690) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1044912086343942156) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 122058542137432) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 1071984262045827160) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 1008892084880883740) (lf 53330676293661) (lf 53330676293661)) (node (lf 1745097) (lf 7822338327135587500096) (lf 1745097) (lf 1745097)) (node (lf 1908841) (lf 7674584206371291693076) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 1008892087766876188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26940786663461) (lf 900825483422728232) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920104460) (lf 5903588682303826657288) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023543) (lf 720660608680460314) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 136348770959412) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 8043699245025388494892) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 792708307113869320) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 828753601907441700) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 1008922873824018516) (lf 50031738740763) (lf 50031738740763)) (node (lf 172627285393450) (lf 1008906378532044854) (lf 172627285393450) (lf 172627285393450)) (node (lf 14832738461) (lf 7453205258689818394636) (lf 14832738461) (lf 14832738461)) (node (lf 3408183) (lf 1044936280431722544) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 15100813469) (lf 8486421093999130017820) (lf 15100813469) (lf 15100813469)) (node (lf 13490512067) (lf 8265060189303468556360) (lf 13490512067) (lf 13490512067)) (node (lf 1949898) (lf 104463537471508) (lf 1949898) (lf 1949898))) (node (node (lf 647185) (lf 105562176487464) (lf 647185) (lf 647185)) (node (lf 10994520702001000833034) (lf 1117004865827602472) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6376005711) (lf 7305577260705321746440) (lf 6376005711) (lf 6376005711)) (node (lf 1693419988264583272) (lf 936849887898239002) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 29139004465157) (lf 109960223064122) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751783085) (lf 900819985864507444) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967005383) (lf 8191246156226359771144) (lf 14967005383) (lf 14967005383)) (node (lf 3293463) (lf 891817190830424100) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 1117015862219309152) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015575691422) (lf 7822338321638029361206) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926708908190) (lf 7453250294686092181516) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3547567) (lf 108864403341382) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 12013838499) (lf 918828887084204072) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 9150539935839179931724) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407076245678) (lf 6493992586751244533782) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 94561490010123) (lf 1695883) (lf 1695883)) (node (lf 90673421184014633310388236) (lf 1008900880973856812) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040714439) (lf 693629115311538184) (lf 16040714439) (lf 16040714439)) (node (lf 210014640652382) (lf 8781650062872800903194) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1252017190627065862) (lf 954868683179196480) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 100067571941522) (lf 918839882200645684) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769417) (lf 7305577262904345001996) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326241) (lf 936849888703545382) (lf 3326241) (lf 3326241))) (node (node (lf 103914654638221) (lf 6715389547731715719196) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171361) (lf 918839882200645690) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345375905) (lf 104463000600588) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440973) (lf 127555697705048) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9731907717) (lf 819740897712504843) (lf 9731907717) (lf 9731907717)) (node (lf 56628003282983) (lf 100059450884136) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175202411205714526218) (lf 9150621011627589025888) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974965) (lf 999903580947988502) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 109960223064116) (lf 3288604689) (lf 3288604689)) (node (lf 846771849111306380) (lf 1035922479140782124) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724066449) (lf 738665111585325064) (lf 114912724066449) (lf 114912724066449)) (node (lf 3416479) (lf 101165807894560) (lf 3416479) (lf 3416479))) (node (node (lf 12416376969) (lf 1008916276754251848) (lf 12416376969) (lf 12416376969)) (node (lf 105015642841239) (lf 1117004865827602484) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 6272586616372495335436) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 792726998811541546) (lf 3309867) (lf 3309867))) (node (node (lf 10805829787) (lf 1035913683047710748) (lf 10805829787) (lf 10805829787)) (node (lf 6644392003) (lf 981901273039798330) (lf 6644392003) (lf 6644392003)) (node (lf 61029808136231) (lf 828744804740546580) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277145) (lf 8560199086184591867974) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (node (lf 10625756967207516225564) (lf 7822284264148849655836) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14295867525) (lf 9150503900445091135552) (lf 14295867525) (lf 14295867525)) (node (lf 66527500755017) (lf 7674593213570546450452) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112710479126669) (lf 1116978477548142603) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727649128487) (lf 1008911876090232872) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027432139) (lf 6493884492663606050824) (lf 14027432139) (lf 14027432139)) (node (lf 974951) (lf 828753601236353050) (lf 974951) (lf 974951))) (node (node (lf 10403094675) (lf 864791193341919286) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 8043735273822407524396) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 936849886690279432) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 7305676355290286866468) (lf 3244303) (lf 3244303))) (node (node (lf 87421711769747) (lf 1117009264881107028) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414162721943142426) (lf 7527136373262611120182) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338127) (lf 738667310608580620) (lf 6510338127) (lf 6510338127)) (node (lf 3391803) (lf 104465416519728) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 12953329809) (lf 8486457122796149047324) (lf 12953329809) (lf 12953329809)) (node (lf 15503777987) (lf 8265096218100487585864) (lf 15503777987) (lf 15503777987)) (node (lf 15973564586) (lf 936830092259754004) (lf 15973564586) (lf 15973564586))) (node (node (lf 647179) (lf 109955994943499) (lf 647179) (lf 647179)) (node (lf 11745452195) (lf 1117009263874179112) (lf 11745452195) (lf 11745452195)) (node (lf 7449731147) (lf 8559955857719852957704) (lf 7449731147) (lf 7449731147)) (node (lf 136905775456441) (lf 891817190159335450) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182836931262867980292) (lf 116553870163979) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97318457409680) (lf 1008906378532012084) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966907031) (lf 8560226073697495678984) (lf 14966907031) (lf 14966907031)) (node (lf 3244315) (lf 936838888352776228) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305635340) (lf 774704900767809564) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926222913568) (lf 9150503894947532996662) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332689952801) (lf 7674638245168773726220) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260743) (lf 127556101013608) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (node (lf 801734203301724323) (lf 1035922479140667432) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14027399367) (lf 8486511192379956658252) (lf 14027399367) (lf 14027399367)) (node (lf 7449944145) (lf 7305658333195195957270) (lf 7449944145) (lf 7449944145))) (node (node (lf 1433759) (lf 864785690750451723) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 7084369473998944649260) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223439) (lf 6493974564656153624584) (lf 6510223439) (lf 6510223439)) (node (lf 17249018081) (lf 6494001599448057430048) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282159251) (lf 1008911878707740736) (lf 12282159251) (lf 12282159251)) (node (lf 11363716796102272647188) (lf 1035933474257109044) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 8191020978444014092300) (lf 1794139) (lf 1794139)) (node (lf 3309861) (lf 1071957877524906022) (lf 3309861) (lf 3309861))) (node (node (lf 8117288054694580748428) (lf 7822194192156302082076) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197695649) (lf 1035933474257109050) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397716005126304) (lf 8191246158425383026700) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211601) (lf 108864402554950) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138699) (lf 864776894657298439) (lf 1138699) (lf 1138699)) (node (lf 88858040197222780681601030) (lf 954863182198259752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893214411) (lf 909808496441638932) (lf 13893214411) (lf 13893214411)) (node (lf 974931) (lf 8560181045397803286550) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 119852807651339) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 7822284272944942678060) (lf 3288719399) (lf 3288719399)) (node (lf 8265082710607389065360) (lf 828753600028393480) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3547567) (lf 999903581619077152) (lf 3547567) (lf 3547567))) (node (node (lf 12416458889) (lf 1035937872303685643) (lf 12416458889) (lf 12416458889)) (node (lf 135802505322647) (lf 1117009263874179124) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253801626) (lf 7305604284502109274124) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3506477) (lf 101166478983210) (lf 3506477) (lf 3506477))) (node (node (lf 10671579287) (lf 7379517370382741323804) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 1008926169741606970) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 6125012668180596998164) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 999907975236354118) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p42260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7417f8768a1f30ee41a1476980b24474407876904fe004400390f8a23b016438587372239465e02c815aa32b033406f8342a3271ccc39f519181c614128c7c25505e91f0e3d487c28ec31d84063518d809a0b9c8c5c25504e51c7638e80c6a31345941e0518782020cea8c2d141043544461299110a3070164074809500de46063838712a1cb0194872517f840245f618683b285670214159517b855645e63b78840a2b31a448ac51778d021b6a26ec5a309ba170a8bac131030545ce42e879f909e1e7a8b8c7330ea545be18b83b2a2c704048b1516d82160d0a3bbc7e50f521c6238bc777101e1c5a8b5c10105da0cea8b4c30b0685453e1a5914ea25b022408082ed2259459e12185e2a2cb20f43d7516385da0cfa8b0c30b0519457e35b915d8d9a20ec427884ca2b71e3c3b7c82d0edd1bf637e87eca1cb0c2c87245078a0e17128acc6990d6d1ff642787fca2af1a7435b8367053e0eea8aac59b0a91430e19783ba8f3b430c3ce483d907e20f23f4c84f0fd1454e34a834b06b945461a58398a29f0e64863c3bb218e1e728a6c34b06b5452e10083b6a2930d3c1cc485b8d220d2c1cc879d10b620e435b5147899a03928a2c4d90b6d1bd607e86f4a2731a541a59138a20b0ad43b9c0c7220a1dca3b8c8470ee1450e12785f705091d9641b8764a2831d4c383c8370e0d44ce02e829d226544fe02d8156a27b016c0ae513b81f6031a89cc35b21620e6289bc85b0f3944d607083b6a26700e4036471190921c42898d0dd0db544be3488859a1ba434a380c70110b21b6a896c04d014d4486042805d049e448415a912b8ec644a64248772a22b017489047618e36211c38746f58112010c05346f38f86031c37a87248dcf1d843b486e70de61c0c3e09114a24f1c7c06346ed818e1c6c38f86e70dda1c0c3de9115a22a01c2892c8370f79448e3b4880f0f8144861278280a23f0fc4219511d80da00140aa511b808e419288cc08f222f131c0724733906e1cca0aec0c70e3e1bb4399815c8f0f1bcc3c35115801210b2397c8470e5d43f602d90fca227016c01d80f121db01b406390ed0e05444618b806506e20a323a0c8250e81443e3dc874ea1eb43d43b0510d83e20552885c317070d442642387608e7b212439e47b9908e1ee2883c0c70e3e1bb43de842aa20b212438e5103879e0eca880c6e721ff1d3c10e41ab811606aa87ec11921f7031c38f86ed0e66055a39ac735104a1d9a87cc15500da43de39790f5908e1c0a879c7510e53212439450f18de61da2391c769018e1bcc39141af811606ba877c24f04fd06be09281ae8f070cd4063878321db211c38d50eb819a43a606783b6a1cf019418b90e584a60a32415c66f0df71bec41550e38d321b6481886b4a1c300840188272a09b012482650df8db2437642c87011097212c3665035811606ba1d8c69920690ebe1d880df075d4256357838d02ca0d4c1c2479b8aae13a431190948dff1bfc3cd50b1a1621e7286bc25b0d1d1bf637e88428d731a4486b86b8a1b705941c350d9832a06f286bc59b21ab20e4380885921a71a6436d50d189d2170a850d0a10f39433e41d878b909e1e2a37cc83d0df21ebc1dd50bb8d9a171c85d884ca19b19fc36d50cb90321bf43d983bc8d731a6435c50c9a0e200ca863c7010f55431635086daa1871c043d583bca1830ef41b490bf8f561e5642d8794a17b170c3f490bb909e205285cc217077942de28890b58b2a053429a478d8f1a0ef437c87aea1672164858c85b0f1142be1ae90738d9a41cc3c6508f877a1eb437bc6f7109a423a856c6910d7142ae1a490a984f20d9a41ac8350d0d1fae41f87ea8ff71fec42d8742a14f04ac34750a59006206c3d250a390b61fea850c85b1071427e37c879906d142763a3909b907e1e3284cc3130581425e36b866d10b2216c41350958d6a424e2e18507907a20fc40b44fd89fa034428350918d420d9a847c6410d99423600e802f0849422e12a82e5058141561ff9054a10f421c69e84491a69422636f86caa10f41fc69f844d1a65421606680d10b6d420e35386c8a1030e8436a507f88a6111c69c507d80ce1aac22140018012001400084b5088e10ac0ab907b8f7e41e641287348c07110c301868ea0ef07f42db507581ae03740195073907e2142838c2570d1d151e355854700ce133c221506f8d4e1b0a836c4d901c941ae2c784aea0d31a943644807908e201a833c0cb01b20912832c06108de01f2831c5d120c3132c282505f80c2041c03e505d80c211b403e505b82160f6c1a1505989da1ee442387dca0af0c3c32b5055811e133c245454d8a9a1a242a345d58bae175436a50538b9e173436a50518a92151c355904ea097023c1fd904aa09f1324033845f07f2110a826c061021211ac03e504b893e131c24550498d9a0eec426884f0f59411e2cb9045874a1b52821c56520831b343fd885b109540fe12c82c0a07b0b5481dc6cd0efa20b442950398b1e1b5281bc60b204113ee27984fb01c940d635b90338db240c641c902f90b62162816c12d035140ae34486130c1e0c6414650298d2218a42ab86ba8a2f1a4434e86b88a2b145428b8032a04f1a4435c868106b54096321832b0ce9408e1a78396a04309641888294a03f190424a501d8656190c16a501b84f20aaa35ac6910d69406627184e918c1) (q (ReplayFast.packedGroup 6 0x1a3a937c30d07924982936d1df084949ae0ec926b07b30f841ec86d4a4d7075c2ea8343068a038c0528502a4d313242215267878a0f4436a43cf861a042c1e7833aa4cb142c2b252638492466487a827ea4c3043c1a1525f88c2110a92ec4b70f99496e031820501c949661ea86d4a4af460404b5255a17e0eea929c3c90759407e260901e901b018c4065251891a025a927c3cf061a45b2926c305224d492e2e88244a4930c3410491b6a48f082483651cf8496473a377c21d0eaa1bba922c5c109d9490e02a8424a3a7081403191d2a4831c443a85185806e06d48c2523f89b24852836c31b20d948f6395871285071cd4141523b88aa170403a9141043947a616591e8a4730d2c1cb50658212419238bc2c70e2d48de01b806ca46b1c0c3979200a4670d6c918c78b245f1eb41dd522d8b820872915d13f0e6a0a12914d13f20f21bba913c4c909fd447607f911c879b0f3436a5225869e0e64911d137109547b603a91ed0e0548861b18394a43b0fe421247258f9a1c9438187c32439487e22a8074a43b01c490dc0090855486689c813ea2e345c489f50ff8f9a43fa90bc1b102a1485618d8656a32744fc8c9819aa33f467c3935213804a09ca908c24f221209fc907c363075948368d68074a41703341db5209a1ea43ba903c70700e1481626b920387f2110a900c1f123ff046489f51fd8f6a1b328fdc4d701c9473e8e782b4a3f30c6c1d951f7a0f244fa8fac3b9075947ce04a91efa3de1c4a8f8c70700e947be383806ca3db1cbc0ab51eb820612ac05551e9807e092c38bc0950e2e0ad28f3c733227d479636691e38f6a0ef28f0c58f0489477e1fe868ea3bb07cc3e651db80da43dc88651c78d820e528dcc31b076946b6381919f8e5e44fa8c1c7950f11450e86e86d6a2472144890c8110b85447e3ed8850a23b175428251138d5e0e2a843d0ef07131d9c83c910c87030e043458388a0ff448c216501f83e643f23b0c0810ec11c8e02e872290b71a7442d460380ce180a376c0870dd91b9e02f86e690af07b488945478a8e152242ac0872359214e02f9142909f12f488f484d8102460a424c617210d211e0f691c6907f019c8dc415783da055a41bc1ed223920d6040919e90670c0c890482d80a209ca412c45520fd01c602c807080db0164036407380b201ca037c05900dd01d602c80748333020c0cc427f80ba09fa04cc0810131026e040809a856b021415a419b8106066a0cec083033910be02f842e885b017c21640958102025223bc08708ed10ae02f842a8867017c219443180be10c2142c05d05090a0602e828085070174141415980b605620adc05b02b5055602d815488eb021c23a4479810e11e204bc081012d208e273901e86bf1a541af435d8d2a0d721b0c69506c114b6349852c8a571a4c29545298d2614a21adc69506b50ae604282b888f7021c23d46b78d221ada35dc6910d75149e3498526856f021415b4821907e20d240dc83f10411f1e41f87c68f3320fc3cc476d907e1db240cc84f10991f5642787d48ef3213c3bc4745909e1d12375c8370dd51fd641b87f48ebb20dc3ae472b906e1caa3e6c84710651ede42387cc8f6b1edc3da47a78f6e1e9a3c9c7b70f251e063db87808e9b1edc3a6481190362062401c81b10051fb640d87ec8fb7206c3ed47cb90361f2a3a5c81b0e95203e41688228fb320b43ec47c9905a1f223d4c7a910211fe63d487f88fcb1ea43f245e9901e17a23afc80f0ebd1fde41287f68eab20943aa46e990921ba23adc8490eb51b3642b86cc90a32154366484d909a1b3240fc8530d991bc642886cc8bd3207c2f440178de2005a377c6ef002d1bae37580168dd31ba400b518581e201648c250ef80ba43ba886c11900b644328b0c06522c1453634a914ca3b31a9c3635099811a4262845c08d2115475e02a905ca0c70434831448b811e122a057c089015d02ae04480aaa06f019481b428d80ca0a3214ac06505290a460328290851f0194147429380ca0a4a160c08d058140fe046903e8887019c22140a9811202a2053c089014d02b604480ac80fb018403e502d811640b20d4c08b0351069e04581a6835b022c0d651d5808e417a88dc109223540860329020a3a70c6c8a35185a30a01b28e8c6e50da944ce3c7877d905a1df20efc0f3226507760ef86d303b9473e8808774a39b1b8c1d09038a397033c32b51c98b6e0fae28c858087cb1b3c36983e487c70fac36883e28e77211c39d513b810203b4167803f0129440641b875d04d51c6e07b808722761704880871aa38f04540aa51c585ee04041a151c3871a0d0a8e0c08b040646da406c1f901c91c8621e854a818f031c3908825101a169a8dfc061008e01f28dec61b212d46ee39080c6a27712cc89d51b9821e132407251b7821e46d626580e48ec31d8404c51b3861e0d0a8d8c7b90e0546be8b88222a35b0fc423d50ef860643ba8d5c10f234d46a63dd87cf90921f3a8d3c08d061203923dec059234d1c7e063871b0e3e211c41b87030f7a469e0378009085546961bd83b6a347019418580e4a3430344071833ea33f00dc04c519d81a20d0a376c0f309761bb28cdc059089610c2392c725018d055e02c81568ddb0aa422880590dd920ce38d80c68e471c8c1404687909e20cc343519980b20a6401d806c8f0b1c1c3c2511d81e2) (ReplayFast.packedGroup 6 0x374401e8e30a04f0ef43d687af0f1620f481353438a16159a9a0c53d0d1d4cd60319334a67f0cac824533d8cde4cee37d8840a6730fc425d844f266f4a24215533580ce1532999c10d01fe356a8dac4b5089646d42185331806e123c04b532f8c160a52996c24f0569479e8f38eaaa6574c9431c532990222142928c0e9006e492c2e884ff03624942993c0f5096643ea992c08d06260392990d04b1ab14c5e07a845500dd4c3e18b828ca61b16e42ac530b822a04646a352f5825640d2964c7ad077943ee02d90fa8567093c15951e78cc63b520ccc1f123ce1cfc0cc52c180aa00ca95fc6ad0d1d4af617e824b058a0ad295dc0e301a20a3c00f807ca553133c95f508b84020c4c1d64345820202aa19ec345019e0cf24ddd09b0f5d26be28b89a7a0621b6a4cec597014a079a474c8e907d9263e324861d0cdd25fe81786d6928f090c2c6897e91d349242f148d19022218a44cc7eb10bd20062c885dc8faf1b8436a4499823e069a24bd2c11376234424b86df100226ba24bc8d109321d2c04087d71132020c0df820b1006125c40089af257a178c27a92ba8933234440187db0e961f5c44c8083010e02040df820b092e20044d792bd0bc6136c27a8499131d20063a5808301021f5c44c81c10262200c043880125d2267498c89a691a323a44ce869310a2125c32088d090031f5c98788988faf1f5c4d792c113761b7c4a347d7892e1f5c4d38083010e4ba440087d90826208c4c74947892e2436318906e91d3105c24b48d18826263a3ebc8e911a204c40418085128e0e6c3eb87a091d3020c04283a511d224344a3834b073a1e8c3be86432591259618a908a91a3162c96089bb0106021436a86e1255225940f3820b128e0e6c3cf87ad11a20efa957c693103d4aa696089bb0106021436f89af25ea23a4052898f0c824aa43e99137255d4bd696089bb0dc2259436f89af01020214321832b05b21dfc3c087db0d9a1a4c986899ca5c7040c28152bf87fe110a951c74d038125fe2f185dd07da49241f347d7a5ea243224bd2a3262e4a8c98588e90fae04c44bf8497135e15449719321090a269a24bc497258226ec36f92bf0da94c2e4bf87d702624a8c20e899d0c864c944d78693258226ec98e852b0a164c2c4d353258d261544969d31d0a594a8e0408087131e190495150078d2a207a3ebc97f25a626743eb89af0aa2020480392cd09d2379424f84fca00f25fc969899d0fae26bc2a880872642263c27084fd200d234619788d0a647207c37d8674a643021c0408de3095613a4803531f820602aa966c04f094e4b161fd8424a56f0d243c9835a8faf25fc969899d092e4b044dd86df0daa1f5c95b92bf8106020496683a525891f5e96089bb12fe4b4c4ce808701061f5c94f89a7257e4c2c4c7531d8fda2142985c6a70a3216a493e8545090211f422152bf810e0204951c49b0fa644dc96647d7900a1e9c9664497892e26bc95e85850b221ffc4d388990fd6142c951852a892f020c04380810aa24c2c94f92bf134e22642c4898f09c2125c3eb87eb254614b2985c087010220043ec931d134e1624985531d8ffa20542a890d18b3a4342969c083010e020498c89a725fa164c2c6898f135e138497488010fb24b4a98dc59d0b894c662c385130a694c563488818a5834b0441d88390ffa40bc98a898f2632269c28c9302a633020c043929f262f10744ce5315a58220f434893138c821bc2988c64125514c3e041808125460702981c5890d3212142bd93030c6d4c360438081082e10744bf930b931e138424b530982ca4c1e357854ea60b1abc1c252c18d324b0435b53038c8e166c36b530186920da297fc5ed00aa0ff421252fd8a2214d297dc48524f94be62d4857ca5ef1e8497ad09b22a54bce357816507094bc611e83e6a5df1624242857aa5db20542e152eb8d5e05942a452e98b3a15a2973c7e90a594b963f6884321594b8e0418087253e4b8628592df8ffe4b763f58528a5b71a6485652d986260eca96bc815102e1fa441e85290cfe42b296ac4e725a7190424c52d18a2615ea967c5190af94b360418085255d4b2e8b283bc845708ec11580e4a593020404283a3074a259447492c786560b62962c7a5121a22643a592c382760702960c62511a14af604180870b0a163495e52bf8106021c2ca858b257b269c94f899ca57719044c752b9a26e1d0a95bc64311d14ad6401856aa567212c1a5913707394ac68ae86b4a55f251c48692ad86960e72954c08701024aa2955d15d21594aa62738498a54f020c04092a5842e06fa951c13b12194a8641e90ac873f0d3c1cf529f8a1615aa8a5c31322954a7602e87c1224a43c4893800d05014a6e04480ff01c94a6600e8272a52f16242c052418436490404a4ec7809e02a273bcec703e239da763ce4b03ea3b1a925c10d249539de0f98e76a52b1c443dd529387e21144948c42d236b46c4038507b83fa04348da484f80b6213c83d8154a51f00f402d80eb251a211c387c72f0e1d4a360dc8094a51716440f35289a36201ba943c04301514a162d985190af54a0e0ff8125034d17862ba902c8bb7178436785daa5030254920821ca4ff041c82ec04920b949f628c85850b5215ea93dc11f03ee070c0d35279834e06ac096857aa4ef0cfc93ac0e30a0149ce087833ea4e3181c34744018802))) (q (ReplayFast.packedGroup 6 0x38ea721c03b04920a648cc87050e121d6c3aa826b043a088c16181b107720e9a71ed2e71075385e0338cbd1c7a523c91e4cbd997a11442278e45197a0d942228e432866112ca4a85eb1c2d52560328e1f29270a644654e43997a113c2258e431c7e523e0308063291717440c14cbd80c232f4a4784452866522aa48c363076d523e031806103061744a45ccbb088e32e268cc7bf224a41e4893800b227d0d962dc836509d2111406e80cb00ce018468c85051a6534661b2844501ba032c282948a9a133464684548b89d2514406e80db00ca01846828d3d0aae523c4dc85f70cae3502a44c5770b6d5136214828086cb522430b84e9289a113ca40948a84db092401d80f1106e01b41b2870506ba1d6c136548ba89a113ca4484e9088a514406e80cb00ca14147b785eb1e7e0a64469544da8a25244a4585570aa226e44cf945912261a5c357892f276651343c4548b89d21114a45549189d21114a28948b291f155c2a8899f291b1aaca2c548b81ba032c033948ca91313a422280dd0196019ca44948b08b252362828ff8a917111406e80cb00ce14147fe5489889e1144274844501ba032ca43c505201952163c58360a907164c97e5481a1261aeaa3ed47d08b251fe2278fc8a8fb3f142288fd6a8f7018c0308188a47b1114a194e93837248f26cad47b1d2606dc6ca547b837206cc6bf54798d5650d2a3bc6990dad51d624286368de71bcc219547387e211d2a38c1f121f951be06c80232069332e06d80d9195f0f0c1da4c9790761e2c1ad4c95992a32bc64981b51959325664a8c97036e332a64ac1b90366325291ec097247a0502948c015000e4a42a36c7030f7210aa94ad295012d0e3e354838f0d8951ae1a49232a8d31e2c3d69467865e0f02a32c06700ca018468194639e320a8c7a4546180ce0194030844708aa340aa2fc2970532345aa2ec0d900ce3fe42fb8fe72372403aa2ac0dd01b2019c0319454a8b71a9ca2cc06700c614442a554578bee0a5c46754558a9614642db4fafa4c23ebaa29c929135a09e44655451a66a037406c806700c616dc35385190a95513e34f944e92ff25fc4095121a2421b6aa27c5c310265136817944b8c921b5a890d12110c551268629447877651163da88649a330a5c68c499d874a2672a21c78b06b9510608a90faa87f337414f8cdea87b036c0658342a8770a841548ede9c4f162c36a4cb39c4e32cc1508e18a8734e648a95437853a0a64791543580ce0194309543381ba032c28247bd8e121efc22587bca86318d430750f7a1ee056aa17c2ff0e451b9e3738280a85b42fc1de542b8d1a097aa14c12b02420782a13c58b03cd50961249423860e0a02903c4ed240e1f82a10d0750885507e26b8442a83b18149b44ee59dde0a7477251a5862e4692a0dc4a728330fec2455417822e06dc0cd45758aea40d2a0ad0d70519504e07f81c5014d504606580c907f6014c019540f8b1211f4942519383e204640d99192a81b03f403e540ba5961aeaa04c1cd0931501e1d281e32516501608f9034a807018c03094018486060a9ffc065051e00ac07247fb8ace1fec0df53fd8a224fee357868ea7f31b8c84053f78d5e15229cec67f0d024e729fac1fb2649259631e89650c6d4b162f6805525894fce15d8638a7e3191404993ef903e1f6424e53ed8d9e11fc25753eb8b3a159288fd11f10454fa61d280a505e94f9e204841b00654f9602780aea7c709849d5c69527554f8621e86128d8b1b8436253df8d22155c95553dd9f0237441638f96a7b7138c33653d9811e022c2c5857ea30b07ac8c253d7a65217129eac24303094f4e12183eca7a340bc36c53cf8b2e12ba9e6c19522914f2e32b863ea793190c40c53c78c8e1b629e2c81910761aea706ce0d1c0206d46a953c390761e2c8a953c1a2e2088a9dfc6e30da94ef62088504a7770d743c9884521594ee634c915ca76f1b8c9dac58d0da94ece1a4835ca7470e8c044808b27454ec62c692fca75f38240da8d4aa75b1a441d852a3a5461b329d5d07322994ea641d878b22994e9e34e915d8d2245749d2c6250d6d4e8e2c8823d03c54e8630b85eca73f142c2945397811e022c2c39396a73b14a49cdc35d27331e4c3f753978a2616029cac01b005609ca9c9c089011a0bda9c8c15306d14e3e2cd8566a71b166c8625379903e1bec336482b9056207a9bbc2f501aa03241a1529389764a4a9b9d3731d61364e6c993788bd317a400b4e0f9c6e06dc6eb4d93a6ee383c0db8d92a13f427c42f5379a6f23a429c5c79326f54e2637f8844a70f14142575385869642ba9c1c59d0acd460601b806f230220d28c1c69d069e0d748c18368a1831a741a790c0a703023c046863ca6ff1bec40f52dda5ba1bc298ed31d0a4d4ac634892b0a6fb1a9c37086c6a6f7211435b53799c0606e46be5377836606d46aa5375836e36629b9cdc7036a3bca9b8c31104b20a3a9b7c04f01554db612e868ea6d71ff440a85c4a6d3094c147531fa63e0e94054536789760fc421991a908f50ff61fe85110c5a109292fc3f924bd4d9608583db06754d8e25f83f10bee10ca9b0c5f708614d7e04384bd0f994d761548f5ca6b7040417180aaa6b308040d353578d3e1b629aac10b26a707ec072535182164d3e0fe80e4a69b0c2419f534b899214029a4c30905be4d1e12a82c0a68b) (q (ReplayFast.packedGroup 6 0x51444cbc9970aae267a7b8c03d036e05027b5c72b0e7d3cf606c80231e793d06030806700c6331406c802303e2335479ec1c7034d3c2e01380190b1a527a657c06100ce018c66281ed01b6036402b8f0b043a1d4c399884706c632bc6934f0b81b2019c0308023036206cca4d4e93807a03ac7494f018d56184a771c2ff06063432730c36302b5396e16780989c871ed41dd4d39a87a0f761ee92588dfb1bf435d4ccb8c924d5a65bc79306c124a6346868b0a9d09b613688b78b364cd2452c6b7219e0d72434c0f3053a0bfc3e2c7cd21f61c0c002806c8c3f1b8c36a83d70bb9175e033949d0b9f173c227844b1f9d173e7e285cd88aa3f0a1d8c06700c20d9442483b1088e34fa1b2c44f06c90ec603380611092350a1b2c44b08a24032136c44501b632dc30f83b10b9e09b4225844f29420d942e68fcf20b6178a2e6c445089e52842e7806300c21b542eb818901b652521b2c3b104da113c2258cb70c3e173c1b294a31f9d0f56127872286cb32dc30f83b104da113c1ea85d708a2019c032806306ca51f47868f731d0e3ec441b836319963fc21b2ccb70c3e0ec4136844f07aa175c032806306ca394c7348e610bd60a7417f8e5b00c6113c0328e61049203c406c80572812393c04181eb23321c0c884944d0f990d9665b861f076209b422785d706ca01942e68f4d1dda17ac07881ed1c863caa2e6ccb70c3e0ec4136844f0bae0d9403280f30b9a3b8c2f581ed1e3600ec151806d0e121d5411183b91ec6036c06c806528120eb4750836323b5175e2e8817b1fa917361d8826d089e21a4246849f0f8a12ac16185d70b9a021c6f147c5876221a43e283b1053a32dc49488b690d3111478147c5853a22922ebc2ff053a113c246849f0b9a36646f185eb0976215c6cf45cd853a03cc01b8d3887ab173c36a426d996e187c1d885cf088a019c13683d508aa52947e143d580ce1114a528fc484db32dc30f83b10bae173c06c806700ca018c2e685d110d23f1473d8f691e0203c413690010daa0f547d2883706c63f7c1e191b90cc2400a1eac067004a0f543e28f3d0076019c0328f690542036c065806d0e0a1d6c1a08249058609aa416c30322291f16175882c84db185c031806710d239ec30f8cb70762175c2e88f0103da03c40328f6909b60d9406d85eb08b63cf43e2829923321e2c384875504460ee4930826d1f4921a630f8cb70762175c2e8806300c221a40c44f0381ba032c28048698762116430f8cb70bae17442e685cf00ce21a47818f0b0daa332c7f04f0b80c6019c73f80651eda0d8c41b8fa901b6032c8e14ded8532498a434c0cb088a0374280848d0c3e32dc1d885d70ba217342e785eb09561b54434892918f237b41d28ee9914a22de19588b69cfb0cac4ab4ded996e008c00c948c9b5331e4079806700ca3c646d4803b059e34e68f7883498f30c7c14e94649253008c00c83a3291921a636a806710d20f0c1ea8f9890d3019c032943d1e923ba46de8f2701e200dc8cc87050e2220d404b82c303620e9a2ebc5cf088a019c7ff8fc708aa3fec494817b0bb9173e06d80670dc6175c4348c790b9e49847d34c7980ce50f47d184551f4921a637180db0896113c43485cf287a3eaa434cfaf2015175e22280dd01960194031805701e621a42258451089e31e414e8d3920163a1480a85eb0bae14047a08f0b091a12ac01d81ed292e37b269cc6e301b6036403185d30b9e3c14740883706c60ed47f34c799ee2173c7b7486980ce019463c88691ed6173c71d4c799f8a3f1c22a85cf1f8521a614e8c790dbe1b8c0338d3910d2488441b4d3988b21b7ca544c7980ce018c73d8e7d08aa173c73c48699ffe174c78043b18c3e32dc222806700c2521c424949d10d238ec6998d390bd633c4a5286e30dbe50f4689829700c2019ca1e8d1318f2234c33183b090d35274033806110924cd422294ab1a7a350c25a94a10bd633dca51806500c2341c12480631992036c06c80570dc61b7c2e9943d19c6345c0f680f905fe0a5c69583b506c609fc3b2912710d2198c87154aba93a019c0308849088a01942238d051a7e17ac67a94a50dc61b7ca1e8d15052e52a6a5388d2934f269c8ac54a7a1aa4562a52d4a1294705ec2f154a1804e0064299949f8b1e1092a4ec06700c2347469084471a3d521e22280dd0196521c280549b834e3352a4cc5a92095525e17f8249059e1d8404c84290e261d94140549587aa4982a49c297285d523e0f68222a91b10740a85487996e187c99a849f20a6107406d8023003200940a883a51ffb0b0431e4f3b85963432494c027003212a429984248c3f3cec1b29451136652344d6861f12513cee1b294511366265c2aa80611e7611140339433109238f435d4f3b86ca51444d989970aaa3cec22280dd0196112c228948701ba032c03285eb0a0a3dbc7fcd4931e7d3cee1b28ffd1e76107426d94511366019c03089970aaa3fe471d4f3b86ca037406584450a0a3ceaa30c68106b924a61b294511366516448286af22b224a4a29c83b25cf1e2c9d94f3b80ce01940308f671e7634ca7fec44501ba032c013801909fe109471d94590d5e1aaca294ff99a6a3cee65e85eb2926385a71dc06700ca3da4a308f669c2f3cf422a8f3a997b32f422a8457200132f67fc84591ff932de65e806700c232dc70b8e3908aa) (ReplayFast.packedGroup 6 0x112c740943300c6009c04d826d09ca113c030844b1d0204c445b948b1d09139603180610262332422384e5198d36f62cb81e69a8306e488a4d3d8e0601b269dd1010e2534e60e280a89a67142c2934d158a12149a67ac6d7206242b2657c2492925265e09893b093171be435d495fa1e20a02482d3290b95175e2bb81a889d71f3c23b415d83da05721d8c1ed2781077e0dc805781d64902013c26d013604c40328027089e112c02b84eb07623dbca01943d1f5603cc0ef829d05fe1c0c88485eb1e7e498c124836328ba0a02275c26d0262018c03084eb030517260dc81b31b0913ae7fd8057916e026c02b8fa7004e113c136844b0bae04c4031806128a2060c10585c9103a1ed491e84eb077a25a2275c0651ede0f6c7d5829d11a5015e22280dd01961414013809b08a2112c227806700c60ec42a6859b2902015a0e4c06300ce153406e80d91209015e0328f6f0bd63fe2013c26d0262015c275844501ba03640338063004e00642a681c9084a241698c85b689d7026c02b844709d60ec413685d7088a3c2c482895f0dbe178c03280611a0a037406d85eb19ea18ac82d86571a2a515c6a0495f80c204c40318183046e4ec444e899f0276244a482c09b00ae113403380630a9a166ca5344eb84da015c09884e59faa3fec22280dd019613fc0e4d48328a2265c2a885551365015e136813100c6018402b818282bb03dc87d40578bae026c136844500c2400469e84b51316139427581c9022a018402b815502ba1cc4040808700061ca46548d3b094e34ca275c06101b603ec27541c9888a01840e48f0b03e2335c79e8cae89cb03641b185d700c236f406d83b51a55072606c80610bae34ac6de80db241e175c04d900100c234f41368115096a36f427280d9019609146ed898b04160194683805702ba07c4274945119ae257c4d981c91a7224144658d17052e409a4c5c06500c2341c06d82ff09d7416c68b44e580c213ac27280fb1316345c7a08d389bb702040418ca9038a335a6dec061079634aa6d4c3c10b9620443d94d138d121a341c54caf995e1b522ebcd130bad35b625686d49a6317ac7984d13a002344a670c1ed18f3045489f45cf83ea44fa0ebd1650d75026e04d806703ae338422285cf1ff650ca0ebcce1013609b4098844501ba032c033802700323ebc0eb8fa508aa11647d18fa91b52019c88e8dbd01d201947a4848d18f21c148cc85eb1e4d31e607480670072008c3888097036206dc6988ea883af1114670826d013600e403380cb003203cc6b6811518f2376c88e8e3b053a0bfc0ef87050e521d6c2f58e170492498c1b18d33095a09ac16180a703ae1b541ef91c69a67032c0138019015210940d88d329bb7019c22280dd019600647718cbd09fe4c7c2ea4c799ada03cc098844501ba0364065806700ca015c63c8cbd1bb6397c73c84591eda3fdc17f81df0e061c143888fe10796494472c90049cf303cc06e80d90196019c03280571ed23f1c7fa82ff03be0f2c38187050e22494472c8ffe9cbf009c00c8ddd893e412c98c84249bb7378422c8ddc98f335b47d78039088a019c63c8e3b053a077c382875b0bd6385c72f8ddb08aa377272fc249059e09aa63cc13101ba032c013801918f236a627f93b1084931e66d485eb18f136a624f848d01e600e403687030e0a1c442f58da905fe39e48318e5e9cf3019c01280991cb60b0c1638f3721323c7a72fc06700ae377c6ec8e5983ea4d7a6b6c0f30072019c222806500c6397c73d829d08aa116473c806d1cfe1c14388911d1ada3c0c2468099059e17ac72c511d81ba032c00c911d09564c7a88ac2cf012943f60fa81549e6f019c79b500386560f02800d23d1ff7174499a4fc780ce3f7a7d7c3db28793d0606c80cb0b2e4782771c4ab197934de0eb86d49a6b018c0c14d338a460502698d3591f31344e136813100c601840c04c7998f2019ca328d0385323c9a670cfd504d9331600c9212932b49f40d4409b80ce01841368d1d013634d2471c1b901d6025a04dc44501b2032c013801911c6148c2a88555084a26547ea809b0b1e09141c989b28137026c36a83df20ce32be2e993348137018403380d900460f5c7a0949b00c2019c0318cc5022a44fc3988711004e0064212848d00ca340c06580830136329496684ab014e34c469982e905de12cc6898ee301f643f204dc03d036e026c16183a6932b11144718523004e00640338061084a12342aa855100c6331408a813101b606c42cb8995194a00f46578d3719aa07940f883a5227e1cc4388809701da3eba657c06100ce32940988ce103ce03ac6574d37838e1b5445b806700c234dc2e98fa7a8a226ca4cac445004e0064212859700ca019c0308d0300c6331496684ab014a34c46998087096634e468982ff01f643ec0f681f119c2504c66a48e380c2019c031813101b2008c7d38fc7194a238c66a81a9038a060a471c06100ce04c47d38fc7194a1114065801911c602a47fd9483132a065449e4ffba90622227eac06100c645d2471c06100ce018c662811503e244fc39887291f8e329409881b10282010467888e3030539f62ca92fc91c7018403380db004e00640ec81d70daa0f7c8b58d1325fa39f421280a511c53f1e030806700c6331408a946f19aa07c48cf8f709f5f4d946894fa780ce018c98c854d0b52)))) (q (q (ReplayFast.packedGroup 6 0x55d629c868ea5571b343c9835b0d024aaaab9c50b27054ac632192b0aae30ca4991556f8652550a16ac32905a955b635585b70a6e136430a481b8d42206aab5cbd10aa22ed2ab4c3490d3a0d9aab2d5651845559e19383baa3df47bc5b68b890aa22dfa8f7d56723de155c5b2556796d215545bd55658aae3032ab1cbc30aaa2ec29c3c089011e032406b9386a02b403478685bf2029558627384e916c5557e273866caabb498c347555b8c46189453455598c462da29e2c69127893bfeaac8fe90b823bfaaacc5bd0b763beaaabc5bf1f55555677e8fe70b7e3fbaaa9c08b01120792993c087264d42be34a90aeaaa30cac1dd50f3828243cc10e554f89ce448aaa6c3470d324eea365c3930d95552e9038566aa9318ac3645547a88e1b62aa2c26506b520be417866caa874cf48ac5541a88e52a2920c13b248154fe09d8cb6aa7b155c31193c4aa770994a7c55398d3a5352a9bc59d25da50f2a9ac7ad078154ce2889456aa630c043c1552f8b3a44c2a96c2170b8954ae09892fca6ab1a449aa55298d224aaaa93c4e10b8554961939516a827085ca0945078a0e42b2a8ec6910de2426ca8e93b2aa4704c40e0552182624eca9aad4d50de21a049aa551f81ee32baa8ec1310a69546e34a92b6aa331a5440c55178df21adaa7fc31f29fd54463c99510aa2b142c98e5513a1365446340835aaa1f0ac417b550d842e518a9cdd39b0a59542e34d8b40aa13154c5c35507987e18a455d55058d325352a81c2610bd94c76349931caa0304540ae54cfa99e145aa7fc20b078153f6355843d0a8953ee02680aea9f30d241ad4cb7996e1b3224dc09309350cee087833aa56f4adc36654f78a1214aa16dd03b05b553d604988510fb6126aa79c55329e304eca3e54ef804e2482a76c04d015153761a494dca9d7085c8f254e9863e0bc2a73c55328fb4e74a3e54e590a241cca71c35d0fda5386342852aa9bf040c05450cfa19e1ad2a6ec26106b5536e0c692cea9b304eca6bd2070a55535634a92aaa9a704ec96e4c97992e4562a68d1e310c9533e1a48c96a99b02040418d8b1afe183c0418081092e4dc42fb8d74a9971aac34754c982da1532a63d0cf0d75531607083b4a987127c2ed52a18f421a6495054c187421f5aa5fd27b0bb9260e0138982929f009c4a754bd842e4d82a5dc195255952e618994b784020eca976c7fd25d952d6084807ca96704c48a954b1831a4ab2a57c02d206952b6098835c89ef13dc07254ab8dbe1b528c4d189215952a635086d8844f089c07254a58d561512a51c6ab0c2952868589238a70b1a549c2549fa2b2428491c549da2a6433c8ac549b84aa17b2a4bc61928963e8e7d1885ea92b05942a65493a1661b62a46c6230d69522e324861921c552260ff9487824a06a2a42c6170d7551f6856921390761e2c3f49212a8cb043428254638f1a4ecaa30c4f50bb1517640c86f11076426ca3086b68c1f18ac307490589d22412a25c69f2895515e35385448c1f1a943075453a1360d82a26d485107550f628593eaa86704eca1948258a3a1a3a1b2c365104950ee2ce94a6a867085ca11d3b313760f02a09c3c122ca1adaa06c5530a59502619c82f8a3fb47f41df5407a55a42c48a653c18cd20f029bed0d521594dd63178610a6cb514c28b5361a596145a91dc6a124754d5684d835ca65f1a443498b7ea65307dc072531f903220ec8ac48f7804e23da948c5510aa628c2946c32f26454a1e353868ea5030c241a152638d5618ca928d09d06c1220e013888292e7009c4b9524b89d219d2920c217037948f608f8150a47709e440d5221a29245cc36c52138a52481e342835ca3e71a6495551ef8aa2154c5b651e181ea481a8e3c591280d26be35089aea38703ac940471781da1c5a8dcc0f52475350607b8d408f7b03d43de4ee5a8763b928dac51925d54696078821ca33f03d48da484f83ea213a1edc10b07b539fe0448e7e9ee3045c7b84e5b807e396a400c237100145ae2619360a23b0c349aa41998232066288ac03d2519215625d885490a70c14429484d806e21326edc2031bb5440610185d683934ec40e448e3807a238a836c2052349416e18c932ea07f08248dc503182064c7a813c1fd2495211e02d8846906b03a441a4575840615d2802c6df23b14006021940c9fff0e4c9be45e1840617827fdc311207d3fe62fb86e69fef020c04292ac9feb13647eac31501c93f1e12185dc9f5f04c41b04fa9907a1ada7d3c25305193e962ec85dd02da4142417c7db105d3e8e41e91589edb0c2c149471f8e3e000c007933687b70f6c1224f4984a60a427a0c40124d13cfe245863c9e7b19d499d86ba9e6f03cc3734f278d1a0e1a78fc70300dd1b9e94886e69e171364781c2090b6d3b8e02881509c1f383c76245c98b924dd474b4e858b1a14d269fc10f0216176a556c6ad0c1d212630c862515590d961b28848997b041c1a1482586ca34fc4128d4286cb0d9465e4e3b806e38ea2bac12d0ae939fe03080fd20d939ee07e92869cf3144c2be44998406126272fc553256139662ff941e9c7703a48f94579825a15e481a4e1786e6452a681d463053a340a6edc4d12911331e2418636916f1aac307481b8c921b6442f879910360d9c34185f889cb013c053426da24a10aa04dc5f72845009e031844504da026c01384e5089e) (q (ReplayFast.packedGroup 6 0x59c62d4966f038e1772b37c5a9259d59b6534855714e1591e1329646acd716a42ee5669856248e2412c6ab1049599e36881e6a95f52bc1604f7f9efe3e541638dceac7f023cb1f4f219e423ddc6e082cb1e553c8679082c5059e36e2790cd9f058e3c82b32c59b2c2d598eb1093faabe7068caf953fb8a324feab30d1c90afd597e184965d861e18e2b14c0cf0581555e2f680552c513bb6aab8eecab53095cad4565b831259660b28205076d595e1009034a53300b494c563f87f600cab1ad63517ce15545fc56358aa658d2201c4030915558eab185572c7d59563c6835aaca7191c31c45618f3e1a1c2b08398a65f1a549975651a8aa4cd2b27c16521b64c1418b828eac9b07140e5818aac97135422156498d424c02b23d56713764532b22c4890c6d590e08c815cac8306842be5501810e12fca80563f975a2ec42a98bb4ac7b1ab4b10868eac7700e403756398c8a0b72b1bc1152c0f07b487d5437ac0e33b4a1b8f168557099415556358aae2f92b19c265229904a61c381290d1d58c606780cd076558be22484571a3958b63578824ac572c3c2a98b0aac5318f48c585ecac4f34cc593562186a65882afec06501b657f28f5c04f23d558965898b2f0aa22c92b11c3950315585e28c9596ac0f585cb03423b847618e2b10c355006513fe26584fe9ecb3e84696829d1ec9587e01388bcac3b0c6414750338d3240ca67ac69919e921a602e8868ac3713842e556198db645cc1cd561785460a5c67f56159a463e5c14e8f5cac274f9cb08c6af0a3a0d5434741498b2a145401981490a69436e35790daac1f02949e7560d82ca0e02b05cd211c76373ab04c64125671a54959556baad62f1aab2d565182a309c2a88c30aacb55942aa85531821581e7a294371a1d58161ab91de8e3f017c38f5603872e45cc36e5601985a167461855ff8f32217aa55c591295557d63208becabdf0484091868e846718ac3528612844f08cc11355ed83f60ecaadad5ef1e8a0a8468755978b1615eaa14d4a122994f061a58349172d3fc69d491589ccb56d4a54482f84f2424211dd5ff0bda09bc13080550c7a0fec11d84d3011e11cc32383a52b2e12142c595ed0daa1b9435896030cae415c90a95f501b60c6417a80330122044c0d1857d0b361a9c347834702420d5409394292632082c9628445105e3994adb835b0f1e1e243ec902f1046512c5de4e65ab6e2f3c30e8a82905f3fc434a8e65105e0d6c3c887930f16204436687ad2782171a417c82f173e2a64b008c1c9ccb15743f8872f2c0a56dc5418159065e3992b02c695174a306c35086412261580e2c586a50caa50d43478033024250a409581e50afa07f494d55f584760e9431e95ff0bda015413795970b161b5437283fb2bda1214269808f08e6191c32b905701b60bd40198091034615f42cd86a70d1e0d54a14820b2bea580cb0285c709ce29ac30e8b74ac0b205440987d5205e4b54a548b38ac0720bc59c8a6b24762dd2b00c2791ec957d65388b3f16ba57ae1979448ab2f0fec269808f074a122ca0d859727d20c3c1a180cb021600cc4ce811f03c520be2738641105e4b5297cc4e32be146ce2ce9596847718f4269808f236609bc138823b2bd657fc1fd848b25f21ab432a94352be94be61fd84d3091657b42c892f8abff17ac8d955fd80c603641d98380abf71e4cafcc6410d9957d62c883a5045600ccafa81a32bef02740f155f58b2203940d085ad006657ce290857cabe3190499151c782ca152a11dc0a527d212141878343019a08ec8e351b3874a0bdc178809d236557ae1d2863d09a6023c13782710bd60fec24595eb2bdb134c04786890a4200cc06d94350cad57aeaf586550d5657b2af7c29f055233faaf6c5910d1e50d41ab822b285157ae2c884d325f3023c32b80db0066068c97c55e984f22ccaaf3c64122b9406e8ad901a986b13a42738c34abcb2d841978a74abc7166c7d1cfa328ed57862699418abbf16449fc55dd8d561842aedc2cf1c75576606780cd0769575e3568610abab164436f82370bc55666acc884aa88b511436c50dda1ba332aae9c85d0db1574627a85e289e313e427880e4ab83570429a55cf8d0a159a9bec69926f957361a486a11041572e3bc87acab931ddc27655c7a1464d0aa89d5130de157169cc852aab8756643c453d1a7a2209aae0c131215d56fe3499130ab7b06340f055bb8c5e41baadcc67f0acd25fe4bf85c4ab6f4314adad0b329f156ce34a91310d0242baad8c32b289156be1c886c6ab4f569c33a502586564094ad6d5a7077513de4dd835c89df13bc27b51fb80ce47eaad5c5490a9613542db449589c61252ad4c05504e540ce81990acab4f1bec3d8556f8c861864324956eab4b189454e51f38d2247caad1c32b06522a72ad0c3290cdd567e31283291e795676239929eab370cac4155599a146159aacbc4e10aa2565685e8d328d8b0e4c3624a5b865e296aabcd579009e0792ac6c6a92b19564e195866e9607563c581832f14b9563e195958eab230c9ca24558f86522a7aac6c3910d91562e40c885d0db9562628c868eab0f189453753e18d564f82ac2c2651585560e45b958186320a32abfc43d08e155f61a490aeaaf710f445b52e58d3a4b946995093a12642b2820d041268555e60f081e501fe02aa889c165222555de00f80310849) (ReplayFast.packedGroup 6 0x3afe1d181e29d674db41604ea989a215dca0c4e9b8abe3366268941899ab0964300828e87630ec49d84cd18abe06a21d8c58d0dc65c54b8281b1036a0ec410585dd09324edc1e18cd50a7e33646684e99a6da426266cc1b52dda113c7594cd5841606223c2c78506690ec6b8a84452e1a082c371858d07620f8c2ee84cb021e330620e85008763082c371858d0bba4ec40d884990dc6082c2c6970d2e2a1114b8281b5099649641f480530a620e8401383b90b72103c66083b119aa4a642f64cd59d3217b4838907d1d7d0ec62dc83b92e0a06d4b8a970d0b1a1b8c22284cb24b23304207805302e2009c66c83b120fa57bc66a8e9899b316e4b8281b52e2a16343719259077233042078053004e044c74c817119ab5c5422281b501d65c141dc85b919aa1d4ca478e4a99ab17ac207870719aa5b3472c8638998303ac2138cd90bd605c466083b103da001411187530e0e3a6c2278cd29d37335c7558e4d1d353a669c0803299b33a64227844d19b13a6666b84511da50ec607583b11981335666a8e991d5200dc726c2a300d933066608e4f089e3932b8bc75504455c56371858d01d606d410593b10bba06c424c86d5077216e429197152e261c243aa87f7044607b4b8b85592ddb06c4b765717878605c472557158dc61634b8281b504164ec42ee81b109321b5466983c319a15c4e01b806eae233874111570f819a0384280570d84161b8cb85c58d0bc55c2610181a6ae0f02140418d76ac0b00c40179604a35f07b48d78154ae0b082c371858d2e0741342f15701874a52aab7fc6df0bc548b607c922caaab3bfcaaa56fd8c5617b2b7dc25906220a328b4c10722d15be600780150e45511e665832f288d5bde187919d20ad49162239244adeb131425c85c2ade7121494b56f18c9a167c36b56ef86320a4ab76c1b9036a38bc24c8eb8add714a44ee56e982ca0622b73c6df20dd5b9621f8612adc70ac431d56e189a2122ab6fc68d0d161522404c5a703361cf440456dd8c9218649d650e38c8e438a1d5c3ab07c521864078860adb712242bd56d98a3a152ab6bc38d046a0f8ab6ac691263d5b4e02a963ea5c7128c97156d1a14a159a79bc2ff1e6d427e350909f2189445e0fb808b021a445ab67c1f7034d34de0ec8d36a20707ec88156cd8a7a14dc9b656cba1ae0a42b64c60524bd5b1e01c8117036603c40cd968500dd5b160fa8c78ad87023418880e4ad8312ec1f8842aad7f045c0f5819aad7b16f40f791a4908f049488043d387a60f1c36a470f91c61c3c42356bb8206131c25180a90042122a719ce330f5939e62c38e78ad7303cc03856b18e1201bab37d2f707314b9e320911ea0cf434c4cfd2e710b925be353896f133e419c357806300c20e540c4499f919659bcb5885530d5e4cd42cd96bb2d72267c47d56bba16e2492b5cd5b7294e5ade13093a0ad6359bc465806300c2244cb58820b0b7a060c09886af125e2524b5ad0c52d6742cc8a956b192de3b9c99a859b0d5e24bcb57d4d1218959be4b7945101b6036435783b526af0e547de4ee78d4e25a271ec4730c6d38ce3cf91508a5304ec9d9411b823604542944e1da28201ba685c18d2291266e06c80230daa0e8c0d3496f933625bc3538417130525be4cd899f004e105c35789210d1210744b7951d0a6607224b7c64112dd267e20b88f693371a9c46593350b36266c4898e1d11f5266e06e80d9266a16dc2cd86ab1196267c685899b1c3b154c9be4d0b9a161a5c0318061030604c470e85531c7a42b270ec8c50c42527449e4d0ba66a018c0308023003208d40a8818707ae082c2cd869707be141c46286211f46191cb3786d48a0f154c283499f8d4e267c68586a70d5e1aac4dc806300c2060c11a889d02763872685c6a70d5e24bc1a486ab13724cd42cd83b90d2e008c00c8151036208d446982791a1638cc1b586ff10ca512a685c9b901ba036c03280610cae19246854e33804e26e406e80db00ca38cc32b86491dcd38ce07881ed04361d4c383873300de001489f4e1d81b60364033806512920edc8a987891c3a38cc81785f726ad26b699d86b6919726b446549b3869e0d9a4d6d451136618944d696ad8c8e4eb2119c06700ca08cab37c56d0c6d550e31283290c86550a4d6d66f135a51444d9869b274a20e4b55d02f199559be03380652945350601e8d408f7b12d43de46cb8dc21b2a73fc2091cfd396e0768e5a90031b7c400511581d64452af9c5852cdd56be2c595f2a4d71aa436f95aea2af1a448ab49478dc6251a908c10324d541fe18192109a33016c68c409b8bee41fc04d56a98ece1c24036800705014cde3de844b20f2055c0098005266d5a9e0419470a5a71a4c969433786720cdc07256a5865e4122b51c13b22a55a860298424ad3f04348a3569d8cce0f0284ed09d22a55a6e96586b6ad330c3c9a844f789ee0ef2b4bc59d2189502604e9408ad2b022c0478580ad2705a4b48c54b2c961522b47d6212c595a363469304ad171a24345812ead1303f4055567d8b1659f2b43c6af0a955a1639e8704ad07142c29556818b361772b3fc209076559f6acb8581250a080c072556b8d5a184aab1d5632ad559ee96c81fb0402078ab3cc26f0bd959de7a882991a3559d6a4f9634ac173484799960b05323d62b39c6af23bd25dea49914c92e725cc013855312ed))) (q (ReplayFast.packedGroup 6 0x356abbac0fb060e0a742258e8eaee714fc6af57059aa64a260bb8e179926214e2278d5c8137026cbb947c18cc6358a04dc1e903d607bc6a38d5f1aaa14e42a0809b2e0a353204dc53f1c2e353c6ab817719263574227809b1ac60c6c1db409b813645ac00492888137130c2fb824f013610b414e87c11aa243c442983631aaa0f241d7577382ea3522bb8c1771aa55dbe1d29098aedb0bb48f5576b8bfa1a3abb4c4611cb15d9e1d2809d03cd26eeab389bb2a8938366788e0c9caf14dc29e90d69ad303c410d4d659aca0b2c1628d689acb35941638e56aecb154c5ae85530276288abb1cc27144e04ec5b05641ac424c120b5c16b27ed58562c59640a87f0084221518181d2460296fc04b02a13c5602981509dcb43ec68c8e21802610aa676cced1e6a3d7414c8d2299db3884150829b19d9388678b82a719fd386611785da9b4708bc2ee4cc19982368c64f829f1935368e15082a91b4533066e28cc1195533f6ada96148adf080c2b781aa99f33b94a1f8ce4997f364c4f14cb38a164b7c2b24cb1996632c465f829d1c4133ae09581a69963386414f8cb099cf33e467e8f1519ce33e467e8f1519d55d860da91c299fb33e415282a7053633f2673c29f19cd5d7e34a93f091332264699575d820e5d6e024807caeb312942b68cd8a9c304eca7090aeaeaf085c86c57558a22532a69dc13b215d145e28b90a1204517262e48d3aacc31a448fe40d781ae034c047808b2cc14ebe044808d0da20bda70cc2a10552386299fd0a50ad53a2e321933e9c13024c24e44f7869613da6fed3af1bf936366c68e8b036e382278ac2a105520a9c78a5753842e47f29c3d1252d81365620993869b1f06dc6c74d039b2a340a64ecc9d2ea632641628c9eaea70b1c1658ceaaea3098495b53cb81ae0354047808d27955d3e0da821c9a1b17bc2194ce987e212ec2194c9d993a33a41678d0cae9b51348ac574b805e147c94b97090af511f623e85ab0af55d2617b9747820202a2a22d44507795d161a6813306b95d0e3488619105538ce71983bcae830c6c31c573f8b364bbab9ec13b13855cee59b813b13fd5ce61e5903eae6f04540ac57358d3a4e2ca7c573381e201bab98c7b90fe15cbe8d896c0ae5b08f42ee572b84925ca617f8280987f30fc09d8a2cae4f46c40395059a0b25b02b92c4ab1d8d5c8e09d8b76a52b03bcb60848f25295c863888096ae3f08bc2d885dcae3b1a74b4d571b949604ec63657198c8e51dab8ac6ad0715456e35090de8557456c155570d86ea1a3ab82c31728295bb624c857a815f012c057569980a64bf2b47c4e30ce94e26b4780329e9f1364b4c4f2d8d3a1884705938922b13c7626c84d10c6d342628c840299f33c746848cf89e3b3c7414e82991e593c7678e82a31e9d5b361978a58ad3f0164079968985fa46ea3c2c87105461e12b2dc511238f1abc8e355b98b0e1b52ab8c59d28ed43ce08a81ed21e552662c28591035150160219688a76f05c497e52e58a224baa92cc55325c9431e02993b09e4b05940c34cf38d3a4e92678cf2519e233ca84bc2cf002a00243b1875b04d53fe6324869f212d3cee04683152d3d3c960dc8cf29e4306e40d98d749e333edc2fa8f509d1f130c7fc4e4d81d201c2708c6a31c1709e44d94e05a18e408a6ffc59d205e428cadc86d69b63176408685dc9b231a4c40c4d7b8dbe1b0a681cd031aad33ee67d8d4c9a77357470381b51c25340e70881b51c0933ee6ff81b51c1533ce6c881b31af533c60db8e8e935b26b433a4cef8c864c8a666c03f059e34ec72d4cc1853a36c2438c03b1c991d961548074878b00ec03743a9875233bc31e43b1853a5aa21d4c58d27f21b8c36a820b01d65c141d893b107520ee42dc82250ea61d443888cef082e21c42f185dd09961c1c666876500a606241e18ccf048e0f142f78cc10cae18da660c0cf1981333e16083150c6d33362c683dd0311330e01b809490e3082c371858d2762177404885b10b5221c4a028ebe90e3330c20b83f904161b8c2c693b10bc61774265907d0a62014c07583b1077216e411287510e2200dc04b868f068e57bc04a87530e0e01b40338cf1075204c4b828091031249646668ccf10e200ca667d6cd20e23c82666c645077208943a987f509b6148c22c855b0d2255c2438c645215e21c2661d3810b1a1b8c10593b10bba178c20b85a90b620ee42dc83b101d608943a887110ea61ccc1d485312e0a50140a3820b07f2132c83e806700a603ac0198cc303da3332661c3f900ce014c01984cb20fa5b348388cc30312496467d4ccda27e001408c80952d9a41c466782cb199933c61d884170752082c9d8970519e206240a68393146133c60988189071a05344e489ff13da1a749d2883b0f16454c5074cef8b1a1b8c10585dd2932178a1e2c0eb1ff6462c1e28f2519de339c78d8f19089e5c4a677c2ff05020a7467743c581d644ec688803f2e2601b48cc8d03089e3d321d4c58d0dc6082c9d885dd0bc60ec40759705077216e411287530ea24494383871102e25264371858d0bc617741d483e3021e132c20b8cc087531b8c2c685dd023a14fc031853100a602449db83a1078a150474c93812cb60ea418d83172c0a00cc8388cf1006e01b46819713012a113c7904cf199f633c46794cfb807e44ec79d809499e3339c67d936319e1) (q (ReplayFast.packedGroup 6 0x169a874c30f228d346618282b48e3735446b0829b8cc2358a102cd190855056e1fc964b02b6353430586051ac6358432f81e9a09a356a0adc53f1a8a14dcb258061033a41346ad815b285e07a46b085ff1ac60c1cb538d471aaa0124045807d2c7a43a20f4c15b209a356c26a97851a9206749c081e9040a0bec17f97a11aa10816b2585ef0a7e35140f68d55285e0f54b538d4f0e36351a0add04d1ab65e146a4853f1a8a07b4b2585ef033a031425c8d631cb235840f48d55063652440ad41e985360a7c6a591d51aa106760ce8c9303d21114066975a833b07a40ce8d5b08aa35720f4c19d1ab607a425b97d283d306746ad942f2f1e35340f497c71a925f7c6aa8205040208246a2930b1abe16fc6ae90fb227e0c1c39c87e50ff213b42ae85590c82364434c95d2af7717fc92f54718bd6352aa17c0f501f25f32391c085010e353c237c6351ab10676237819d08d6324a237c19d192603348df85ed033a324cbc28d492f1e35342378d5105fe03dc391446f88de038406680df067e498428291cd2e1d1c8e0ce8c9308de5f146af942f2fbe1c8aa17c4c128e2355a391c19d19265e3c6a6805d03d246ec83c97711a8a1c8cbee930a8e4707a489f419d9aaa07ec10282011a923514985819d20f2055a0cec19d1ac235541048d5f040207ec6a480f108d21c8c6ab94711a8e020cbc78d4d00ba07a438491991a9650bc8dd5471898a12f46b197bb1ab150bebc78d4d01be0c0c17f942e8e4735541008d47010607ec6a480f10412357c1028d4526165e3c6a681e901be13042e7886928e241e46a883030e12353c8cc87231a955eee1ff8e58af6b415c6b1542f9a9e3544391c2df24e506760ce80f12f910676bc78d4d054206746ab84512fa10676bf097db1ab2021cbc78d4d05425f146af97d703d206748cc806d1a96001c82785ef0e4650bc18197ba833b5e3c6a6805d03d2038406687030e121cbc39d935f0eaa0c0c17f8d5503f6081410097b51a9235146a385052616158c2dc819d1c0a088abf0d78f1a9a0a8422297d0afb7117cbed57df8106351cbeec2011aa95f6e07080cd2fb15f5ebc78d4d0542038406697c51abe12f46ac97d7088a5f6624f8500afaf02dcbe8d7d12fab1c0c03a57d3af8a357abe8c72f1aaa07ec10282011a9235149858156af9f03dc07997cd9a925e1464957bf81e621c2bdac20504025ed46a2578faf7e5e3cbe497cb8416060abe4cd492f8f07ec6aa57bb9aa24d246a7578faf0a0614bdd978f2f8b08246aa578f81be0a34bc781630a995f0e6a8904d05055f06bdd8d52af7f08146aa57bd867e3542bddc3711aa95ee639c87c308615ede39797b5a21a351abd9c363051934f639187cd000e34f2915c06727020394186922aae4f17c42289727086137b61828d6305fa354442b8deca5274a4c2f796eea52702d4bd98d5121ca4a4c6a557b385fa5ec6b7d8d4eaf5f042c40657738c6a353a915c6611aa10a0e3358d5a82b70a0c0ad400d80160034915438987120a128fac6550c71215e3008d6101a2033406780c910ae324c08497a1233f5e2c6ad48578c16355c3008d6101ce00ec22882a700e21c0c3b88857257a354242bc10f1ab6215c25a84b91aae182c6b14857821e356c01d85ef10ae467c6ab4857821635240738059010a182c6b1830510ae1f346a281ef2ee540fe0878d5b096a12dcbb98d569bdb041c649810b1a92043c6ad80e7019e37b46a691f5207e0a3a8fac0e7020e324c0878d5b021635246f68d4d019e5ebc6ab91f5051d5ebe0858d49020e324c0878d5b01ce4cda8fac0e7020e324c0878d5b0216352401881ed01a2110c2228d5d078a170438187090e5e1d540ad948f1aaa0d8c1dc95d8a07f12d425b8d571cae357a6f6c08506060a646f6885706c612dc25c8d531aaa357c6b183c9207d1e1617e82c523ea1e12bcdc1f503de35146a481732f36324abd6c317005a04ac347962d0d560a52b86c7b92efa40dc8108d570bde180421884511ac11c6e2ba80670412135499280e706261c6c6a881072692324c6a5970d1a9a37b4bd5c36324a6354ab86d6fb26e21ab4b8657a99aa644446a557a78212356c0838d5108ce5e7238dc57504121c6c6ac85770a7a429c81a471baf4e15d426a8209264a3574073805b0966021c8dd8755011a170438d822303620ee49ac908b003a00bcb1e57a780b64aa4b258d59005e35749ac81b10e355e960098015227e1cd414057a388ce181495d8442af43018408380e486f70d8c1bd910d1a895e7e0ba8d52a3570bfc1818d512356353a87ad0f500e94b068ef92c0af3b19ac6b050f9a1f2088a66ac2fb05fa0bfc1808d4f1a9a33546b1579baf06354407d82a3007601c438187b92f32358c26996c11ab15e663318d50af2f04149998c932f060a8c01d9788a5270a9c01d9292a2d3096412991692f2b0e8417b57938792354a8b4c25904a645a4179578f84a6352cbc7801f2f23118c03e578f84b2098406881050212041c6a882f308c609646a782c51aba356c6a485c10062110c72b86050bb635841528a5caf1b198c6ad578b8cd63542bc4c0f500e15e1e3fc855caf0b05fc6a95783888e3572bc0c4c308615dfe7d38d4aaefb0dc46a9577b88c65d6a1eac08507a95de66a7908b1a8d5dde3308d60a2370a7c14b829d1ac2352c64986632236) (ReplayFast.packedGroup 6 0x3552006c5372681001e0ce8029004600bc0038d57050a351c00684b10986130425d84b51ac6357c6ac8d5b0aee122c6ed910309e100361428d4702c235141bf8113004600a40ce800d1abe1dac1d88d630e461364072815b1ab64ccc8e08d4902ba35420adc71b02b6352238dc0071aae1c6c6a697830052008c1d88d63001a357c7a78d51109e5e146498f370bde48fc6aa484f8762358c38d8d4d001a357c011802902b63524bc28f4f19260a746a8415b8ed60ec46b18723001a357c0ad81611a8a0dfc0899606876300346af876b02b60a146a380071aae05846a2837f0226008c014819d076235448e08d5b109e35240f6933719265e842688d59010e43ea427c76b0762213c6a843b1800e355c38d8d4d0bee00346af876b02b605846a2837f004600a488d83b103da3524bc2907b19265dd46ad476b8e3635340038d5721fa440c6b185f71aaa0c341898d511a9e446c331882d1ab61dac3e19363264143f687e8d6322070c6c6aa50fd850a351c0068d5f0aee35642af871b1a9a001c6ab85f726cd20fe18b8d548e370a146a3812d2f5a355214ac5772095056e0118029033a039ca1780e50996356a006c02d001a35346aa83172f6600346a68d55062e05846a281f5000e355c1428d47025a04ac1bf8113005a43f439c87c302b644f400784330bde0a541be868e82b700b40ad85ef051d003600691031aa9003638d8d51000e355c41f8d630bee5f440b08d4503ea0dfc089815b001a44f2881c71b1aa25f440ce97aaa0b749bc6aa484f9aaa354c1e4916c907f1c6c6a881611a8a07d41bf8113061e440c41f471b82c235140fa837f02265f3c38d8d63107f1c8c87d471baf9e05846a281f5000e355c1bf83d58bee446c1d8d29d2df210ca142c161031a5a2c00396d882b7001c6ab81611a8a044c0118029033a039ca1780e51ab6132c2638d5f109e35620acd77d051902de1f88432800f056c64981590bde001c1b181611a8a0dfc017802300520ec46a68d551aa602dc05981f503da07c46af8d491a8e13541e5812b025a422c88e8d4f1aa2093c14e828122121c0c03a84450c060a1205bc007076235346a98d5502b6324c05b81590bde0d8c1bf819d07aa1c6c9298d508e3705846a2815b192605642f7837f02265f3c14e91f72d510f5618683131aa2353cbe7829d07a90ec60ac800706c600b4305860522c21c6a0adc159087a0584017801d02b601f4068907d0a3a152205bc0b71aa909feb7d8638816f02dc64984b1004600a40ce827f01ca4c94ba0427faf4e04240ad8d5b096e357a05bc0b7096205640038363005200b40ce827f019e0ec46b082a9054235448d18d4c876318142ff8d4d1ac60a7425c8d551aa249bc6ad427f833a0a346a682a1053a35846a885ff2d72358a05bc27f016e030c0ac85ef02c235141bf811300ea44fc83c96a91a9a1814142d7c91ac109fe06181611a8a044c8d64159805e0564221827f08be356a13fc15902c235140118029050a357c13f81ed1a92355488e8d510cc648fc6b1427f805e05640b083b1192650bc22184451a8a044c89f827f20f212e43848d6320b601d46a682a10c1b5da46b043b1805e05642318442850b50bc26d802f02b2110c28e81611a8a0dfc089859b03ea12dc13f8c932f0a119c6a48d611aba15242ed90fb0b7a1a9c24b8619136909fe0178159088611140b08d4506fe044c89f90fb20f2000cb58415982c235141bf81130962135426784c91abe35646ad81f5010e50bc87d400782c235141bf8113000e12c426a84cf0992357c6ac8d5b03ea021ca17913c800f007413f80071ab60564a5a8c9282b30a146a897cf005e09fc22185ef06fe35740ac90790e120ec46a686051ac211643b24285800e356c0118029033a043c87491a70c71001e017827f088617bc1bf942f0c1a357c6ae815b1926574c0ac84551aa21cdc83c883f21e21c246a6806f000e0a12ae9cd5d06fe056439b907921e2115438496c92ba63532306d42f005e09fc22185ef0a3a05846a2837f022607d425b913d010600346a38d4d0256183213fc44502b241e43848463192609fc6a6883f1aa25b26be787652d92358282dc4b920b6358a41fc02d033a20fc18597cc84ff118c649815920f21c2439b90f1088a0dfcae9827f1aa202dc41f427f888a0dfc13f82a12f8d09fe13f8070aba70a74ae9827f800e09fa0acc1611a8a044c0ac483f907e5f461868d54907f05846a2837f022600bc0118029033a039441f97a101ce042c6ad8c931a9207b40aa913d20f2020c00187091a8e01bc095812d088a115c3018d60af9b5ae46b1860b051d5f2622c8d5ca4df49bc6a951ab833a0a7c1508d512f42324a881c02300520674073942f01ca13346ad460d8c1a1a3a82dc02d2c22416a1bfd61106fe0bec016828c86ff353417f8d51033a00a417d837f1aaa008c07283031a9e00b484c83392c220eb21bfc0231a9a46ac6ad82ff1aa235541838d63016a0bec089819d09b2357c1db910307660d8c1aa8d4907720f242df812906fe46bc6a251ab860e358c0ce84cd23555f1604d83731aa95ed695497c51aa25ed4be3c4611ac15ed6267865f2f695f16267925f2f395e3e12c8638ad7312e426184bf1ab6355c6ac808f107d574e14e96b8a92313b4246914720a94c2e26b819d061e4e04bd051478abe))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc6af8d5d016e039c0868d4903de16f41118d53077235541b995d8850335441428d4d05fe07a4649829d06221c0c3dc91091c2e0f542378281002a10ba1eac1e9016e5e7c088431183d2324c6a882851a9a0a7405b80e72e0a01d2142c0b7019e05941428d570a76150ca0a428582ca354405b80e7019e07a464982850e0621c4bbf428582ca354405b80cf03d2324c3dc8d5325123e9cb608d4b1ab234d42f784310986358c42b9772816f02dc6ad83111aae215414240b7816e0c446ab8067099206749c0907e816f0c446ab8725016d0ae60f68d48816f18fc6ac83111aae13240ce80670dce1bb46aa93251a9e02dc6a6824f07aa0a1417f81e919260a74003882d0ec644a43e782b90a02123423c855f032e1c6a376c63f1ab2021c37683111aae1c962f7904e8ddb0f5414280b71a9a0bfc0f48c93053a5f3c02c8d3c8dcf358c1888d57050a1194bbb463f9ac635541888d57099206749158e571ac10f560ce83111aae019c1ea84b1265635521eac3d51abe35541888d5700ce4e0492343d59aaa0c446ab8067033a12dc26284bd1ab6358c6ac831b22310c4618880c307a90c4605b8d4d0622356c237828505fe07a4649829d2f9e214c373447b898e395a237c5f70bea0dec6b143d5850a02dc6a682ff2f9e11bc6b184c307a911be1888d5b050a02dc6a682ff03d2324c14e97cf06f617d422886ed1ab218d46a790f510590c462138285016e353417f81e919260a74be7819d2eea416c22584b51ac61b9c2f7846f1a9e023418a80e500c6351423d8867062111ee31f8d5488df02dc6a681e919260a1414e82ff096a5f3c22586e70bde5dd46b1842720b6093c6aa831b08de18fc6a2925b0116023c6a38d5907e234343ba87d10572065c23d463f83ea48fc6af446f816e353404284b503d2324c225828505fe0a74be7831180b21c9205bc285016e0c646b1978d016e0a1418883191ac619842348d60862302dc18c8d63050a5ddc05b8311063211bc6ab8605255218fa237c0b70632358c071828503d2324c3e085eb1a96385c23747c183d2324c15194708e4711cc31f40b780ca0a140f48c93033a1c8c6ad91191ab21f046ab80b70546352c6a991111aa91f063918d5b00ca067426487b6816f1c8c6ad8065033a02dc6af84cb0f6d02de0f48c9310a61c8c6ad8065050a5f3c3e08d6106f6358c0f48c931aaa02dcbea47c1850a5f3c0f48c93033a4e0407284cd1ac617c418086ed21d2354a391c285063e1c8cbc58d608e470a1439186010f811c8e3918d57050a0c7c0ce9799051e3cec9ff47238e4618140ce84d727fd43a6be281f51a890a161428d509caf11a4bec4e1783d2385a142c2852fa20d0a66ac44b2f111d7e269863c88930a64124803b2f1209ac3af870a850b5e4c6aa4283861e47ea0f4c2830bde43f40f482851aa107a60f48cd52f390a0e66a8d6121d20a0c6ab8cd51ac2440c6a685f52f860a161418d571cae358c66a8d6127025e146a48061033a0a14187907b0686356c0728d59077250bc25a844909b20fc46af842d03de16fcb8b87bea207395c6b18cd51ac24e04030819d0632587487e80e5099a356c8b4866b2f7943f666a8d6121d3041c084919e850733546b08e571ac64c2c6a890e902120a0a874ce571ac6135c9c08061033a41fe88180e4a0cb01f495d943e9caf395c0f44ee58602449a72bce5719ab41fc6b18cd51aae119c1fc8e5899ab49fc6a88cd52ee235148328d5b2f0a3524a178d5d040b12d40f68447040a003c772507fa4fe3544832978c840b111c10250658092419283dc4d3061e5e82102c1ed0409416e6ab8d4d05fe017ca1784b10cc6358c26984d91ab2357c04383f12f06441c0f78d492f0a324cb6087c30e1a01d279dc31f1ac6134c6ac84d91abe5e0c1f8808700be50bc258825304b2352c6a782fd2f36441a72bc65f1ac120fe72b883f051d3cdebe08f6c9a6b355406793691a96039c0ce837120421e146a740718076039cb9980711a920a8c0858d509a1b0a74be791f090ab0fe43358d610cc65da46b1484f889e355c264925e88df00ec18097cf1d1e01c46a6870300ca1dc40ce8301257a3a3c6a796c31a990dee237810919260dec6a88d61099a213c6a6829d05fe5f3c42a85ef0bd6352c124828122121c0c438485588de13348e5484f819e180432b446f9ac2354c1bd8d51209a11bc8818d35099a06743dbd38101c911be266819d2f0a0434649846f053a353418c860127fd11be6ae810d2f9e133423788551a9e1c0c3b8884f1a9a0c643db4855af0a324c2668075089e5eec6ab484f833a355418d83cb20fd11bebc28c93033a3cec03380271aae01d48d896c108dd1ede0ce80650c025b0c9b48d4f257a352a3b5c3f92ed10dee6b084cd021e0c3c234837b1aa60f74930437b8a02163c28241598616056205bc647062e02dc6a7837b1aae1c8e302978f051d02de25f93710f7217bc30280b71aad0dee18b83f10f721dc425f837b257a352c686936886f712fc3db83f110aa157c3dc8d511a1a1cbc003819d1eda40d41bd8d468e3740d46a343b183de4d7a1bfc15303050a1608790e882b73524649828502b6416c6a84285a7020674142830f236d056e881819d00ca056c6a642859aa235546a48c93050a35340ce91032efa0eda142d103033a056e41b8363076e) (q (ReplayFast.packedGroup 6 0x260a6a6c4b5266d352e0f6821c9a933afc1d94d478b1616447854d4584120c6c923808b07663afc9d1858b228934fe21096629a7b1804b774d35a1a6343642e8cdf8f3e1ff4ae7839899bb069c0d682030af5336e0488d651caa0b3c7314c9381fe02b263dc055231525fe26085bd08565cc42ac4979ad7a4504b9948718b5e176c264854c90d35bb41f54867823e06a2025c04b29bd215e08f81f70351215607f80a9809602a2429c59d12fd213e2ce936b0acd20fe31e82f709a6506a415c03105820c5466347c58f8a20ac66f82991dbd20ae151829719b91f1676d8cdb053a3b623e0c6412da91e1634a90488ebf18949d2917905591c961d281e08e371b44369971e8ddb014402381868dcf0dbc144962d258119bead6866e8c7f023c268934e8c1b183480886611f59183632f86631f691826b0e86388a871b8c1d192f084eb019413a446facc60e52217c13b287214b21eac64529e90b6e322809305b50ec685990c486ff41cca9d437d865e390a1bdc7930c861b32188c14513390ae6242863c8537040c05342858d264102140c649105507a64b79650833b0c6c9a9415b81ee3b920acc6cf2ccd055607c925c818b013cb1f40b78ebe195a04dc10105c64d32038c47f0c6d002e253936e800f001c1b1809b1a9a01c46a2800b016e03148728d4b1bda5ec2062c00706c6026c6a681e919260a0400580b71aa2044418082fd02b6358c6a78d5706f6408494986170c1250c46ac4007813635340388d4503d2324c140800b016e039c003819d018a3544088830105fa056c6b18d4f1aaa355c1bd825908a21d940aa97b70e05031604d8d4d001601c46a280b71aaa03146a78ded1a96094c0ac40c59aaa026c6a680c500e235140f48c93050202dc0738007033a09640aa8d4723b600d401d8d4b05be09ca0aad359213240d42c597668137354c05b800b05fe35446aa83c92bb201c46a281e9192602dc073809b1a964664381872f00160304730409b8016355417f8d5107920c0c04d8d4e818b002c0f48c93018a353417f8303053235446aa8d4f1a96354c1e4809a818b355400580c502a90a0600580b7021635446aa82fd1a9e0c046b182ff1a9a03140f48c9305025c343814281816e042c6a8815b1aae002c6aa82ff1a9a5e5cbd4415b8016355417e8d4f0602358c17f8d4d2efa40da005c0b70016056c1409333096e12e46af8d631aa65ce46aa428183d201c41bf8d4482b7002c0ad8d57018601c46a280b701ce034406780c903d2324c1b182811a9a0a1425c84b31ac635641ff876923561832142c0711a8a02dc0f48c931ab64ccc0878d49106e3542140c363018601c46a280b701ce07a464982811a960a146ad810f1aa243dc438428582b6355c25b84b91abe358c305883e850302dc067815b1aae50746b08253051e0a046a8860b0535056e0388d45016e07a425a84c30982356c9998d6302b6357a140c0b7019e067408796b91ab6358c25a860b1aad002e6aa83111a9a002c0aad77d00e2351405b80e7019e07a4649829321ce352c15182a71aa23584087810b0c0a356c6a493371aad002e0388d4502aa0ae40aa82850e061dc40388d4503e2351c6aa83111a9a002c1d88d51000e0a041ba837d07aa352c95e8d4f04b24d6484c976f05f10f5605b80cb0192001c13a4281816e05540388d4503e2351c6aa83111a9a002c1d88d5101ce033c0f48c93000e06741408d4f0f0a5ea2140d3590472422a0aacd550622353400580711a8a02dc07381e9192601648768005007644f46a583630501002e0388d45016e039c06781e91926001c0ce8085010e020c05d80030016353c6ac8d4700da09649ac8703213240d4397857102aa5d9c1e9920e86230c446aa80711a8a02dc07381e91926016463d83d51aa211bc1dc842f0e061c2438585430eaa1e1c6a4833503da35a432187cd01064a8a217c311016e039c0f48c9300da0a14001842e8a870f2c6a9446f9aaa02dc067819d07650a1605b80711a8a07b46a48285266510be1ea8d5100e235140f4886919250f561888d5500e2351405b80e703d2324c0858d4903da1da46a9836307920ec404280832ef10ec60388d45016e042c6a481ed01ce07a464980590f890c4605b80d1019e03240f48c9323560f52140c253016e09de067828c84eb094c960409b85be0cf2038c165050201c46a68f370d560c42038c0b70502042c6a4809b1aae14fc6af81ef021e356c25b8d5d0b8207a464984551a7e01c4073805904ee0ec421e8aab176225e413a43b1958a2f3c24b827584ea1f3213bc0b70502042c6a4810f1ab6026c6ab8d5d0b8214fc69f8d5f00e2039c0f48c9300b217bcbda8d59076209dc13e8a82813701c43dc80b70502042c0878d5b01ce07a4649844b096a45acb608d631ab218d46a783030e3e026c0c5431180e21ee405b8281021e356c06781e919263cdc2f794150a76355c81f919a80e3357405b81e919260a041888d4d1e6e1aac381810f1ab6032c064800708aa01c46a590e504a60de496043118e0607a4649831105420f5614c94711ac10c4605b8281021e356c142c0e703d2324c90f8d5c850335746a882851a9a0bfc0f48c93053a02dc073828108aa11646ad8d610622213c3aa85ef2d510a061408d5703d2324c6a882851a9a34343a9831110aa356a188c2811aae) (ReplayFast.packedGroup 6 0x2edc59c8a0117222eec09d85a90bba082c27b535f8da61b449b18b97167e2e94368935f0d4e1b0c3158bcf288e2a0a9b1c48124fa16a42ec84f50a8d4d7e97d84131786281cab1842ea6bb04ec9515353a50615229a7d0c522924d062cd94da9a17431487a885d16e61e7c68595f2a67b082cb355333856258627bcc455230121a635391d9276e152a416cb7714722fd460f92a318c111be28c86d32d2a0e9436884170846103c97e882d10d2009413785472cc611bc15e93330a8205bc86b83a1075e0b0c68d8f511ef23cbc14c83030076473a999d679057a18e43b5854b1dca1a2c999482d8a325a5497e882d25124cde4b794588a8f146496792830a8d4cce2f582bd04be5bbc31c446f8a321b4c20784230da220b41d288692642105cb4a83a1276e151c94e846ea6571a2c2a55321882e146435392fd20de4764207886902e218ac2a3964b0a954c2e1b683aea6035acc86952f184c244e2971c1b307794b46a788a0ca583080467552bfae1e069a95dd5f30b525b3c2ef52ab8bda4b144b252a3842e13da94ec96f28a946d6301854a9a8b1b4c1d083a50da24b3c941927b236a153423084631a8a0622416d5f30b5252fa39ad149072e480439a882ca52733742c05289828e053c019516d83d645b2937c6432b2549762c68fb4a4b7163ca3047218d561c82929c1eb2d8d081607c8204a32f07b48cb448189025d2a915c0852d3d1d960798764a44f0e8ca044fd58b223f5290fc29d26b9483e25d94729f5b1b8c7d650418dc6410283dc08f20f511f62c2847ca3ff03a4b894e4d806e39328fdc6ab2dc947de26392e2a3e306ccb5f51cb80ca5b0a8e0c58725a121560e9885490af070c42b51b781025c1a0d7c1ff035d46c60819724a35b1464ab651ab8a3259f2094c3550251466e34a92aaa0e71a4c8394fd58da259c27c2c6952b993dae321959e8e2f0bf438b4e6b8b1e574220fc353257d096629190b71cd6096420f8e372632467c6eb8f6b1d8a07dc0d54f6b83e63daa20fc17b1f7909662cd90b70a2210442c99483083e05e4205816d2992051c69585471cea15248288fe50af61aac7f384bd10ae5084a0f80f51d8a3fccb538307060a3d8c12c8f849cd710748d590b702f6466c7354e778c6e18f426b8fd49cd7166c288854d1cd6161c1fc92d1082e151a735c59b0a9a215c82a8e771d6239ac7dc91ff097a1ce43d485a70b7641447dd51ab8a22466c2cd854d0a924c643559055082e468e9028636a33742dc288852302c605d40b6948326323a14a43919b14863ac471481b71b8e467e07f8ec6a33705d40b194871d6216ec0ba816d1f7607cc0868ec71b8e3dac71451798d221a545c24f7188be489a7b5d4171ed63dc269cc0ff1a71432602890c8a2db03acba7516b86164d42661c2c7198545a6aee8442a2bf131cbec513d84024c92793c6891e4d448610b8da8a23f1e641b3511b8c924de2883c79f22914416349911ea20716748904d678c92359a307c6a50c1e184c7d3c5ed06323e9a87ec77d05b943de3238fa2a1eb085cb5750e98c82557a474c28904bd1a0e34183668a871b8c2c883a311d2150a873c1952b3142ce99e86b6a12f04c4ade508b8d3241fe37c93a4a0b7190cb6a50418b225cb281fc65d077540de32186f09f6b4ec42888fa49f5b16347e3438f8c560e3a16ac64305a93cee09d852c9e6f04ec0de434d96d609a65aa944714d104ce2f1904d030500fe14b824900ba0b3c01f80810ec6425c388875b0dd244ec72d8269069a190409990ae9dcb1aac2a54edfacfa121c0728edb8b6a585276cc6a71a121a3a70bc12706ad35a631e8637062a195a6b3d3d10cd93596042910499b7336c6b28d669ac74a647714861865e48ba2fcc649199621842fc435f86960d7a6afc69325b90a066af82811c2e35a46b14e63a17e0d9a6b4c62b0c62511c5884d61a88e2b62140cd5f1ad2154c58582810c82104c58a42819ad2357c2a98b0b0d22358430b82810c5a2c8a730c69d1caf1a448af4e5589ce57c2721d32310321704a9a4d698b7258943168b250b72589430b8e551ad135866af8d611c86154c2dc96251caa185c3168d698aa635a45984e558c82104c58e47bb89d61eea6b4c6490d2635a2721cd63065e385a6b4c81926f221746b44e178c6229526f6c51925dd35a62dd944a9ac73ffc3188afa9ac35b3457f8fff14b2185c5928d6116462b4c6b18ae516461a6c35b8839205e19247d195710b3646d458f4d63964a1a6c35b88390f2a09e4ab44d619abe18b45854d5f8b7211142a885572c4a3ffc57f96cd0aa216e42ab84452c4a13a430b8d5f0c562c8a6afc69f0c924f443394d5d8d2a206489795050f5a16f41de47018d320d2c8a68d512caa1e242de87008cfb19f46add3c70c7135661a586d32b81354e84f885d10ca1e2c3cf87b51aa6454a6abc6a106921a5440c86cd226242bc3cb87ad0f4e16749808d53877a464c1cc4d51a7524b6a6a4cc271a8f0e448ec4d45a0de0e521bac31b04120edc18d82091a8e35246a883a303ce047cb2b8d5301161abc6a2923f27f60dd4b72814b2cc5351618d82091a8e35246a883a303ce047cb2b85770aea354c6a2923f2ed60d4c31e90990bd650226a9c31b0412354c1db86af28a935561c690da9aa73544371831b0412351c4cd8d489aa30c6cb3f4d4fa75a))) (q (ReplayFast.packedGroup 6 0x1b4c12c8b89180e30c45e893c11aa6166c96792fd031a04c4b374259875e157c3698259134e321c5f0834b2a5642ba643d4eb1aad269e4fc94eb16c1096634a89f916c22d0c10b90f504b2321a0c8c8590d5e1a5c08d83a1074a11bc920932f134e06446ae8a271aaf28646ab8a0a9abb35742a991f29abb357450f41918da6206442587ad226e53ac898859b259e06340c8915123e6154c5ec49a7a65e4b74a7589f9134e154c4f852dd96c247cc2a98b58a483046c42c86ab24822e24955d6dd170d490642c86af074a11bc9e09241142e34ec5fc524190b21abc9e0811b074a11bc35592411a76292c5248a071e5a2742920c8590d5e046c3558c6d18d62f0c7968aba91370a9435b48598da6146442c857d0b360fac08d83a1074a11bc2af924111364aac94e93c725ba4f5ca0b8b431ab22e6aa0bc59b21e94f5e50c89f91aa6282a9e3d29d0b36157c5c48c071aa62f4496ed3190a321b4c02983fb2d2a598a955cbe116c247f634a86f1213652cc98c489b8da614642be811b07420e94237932f0de2426c44d93c717c1226e1d2846f0236166c99792ab113629048fe958a91370e841d2851908de046c2cd855f11364aac997881910ba4314ac591310d3e47f45268a0b2522059439051fda65e085c85d866323f94aae99786f1213631b45c48c072d46292a44dd32f109644dc95594172812562c898867f0d020e5c182889b18da2e24a698a4a9137020c40c881527ae54b4b7a82110432226c52091bb25ba1d048f85417a65e1bc49b1d09b278d4906369851910b215f42cd846f225d216623792410d224d8c2cd8858a2e7434c8b99150a4830e949b184990b36063408d83a108de4902a04c84b226244dc3408398a4834c6492052ab980e2f8450c8b53042e4aaa920d32f1032212c428885d226e1d2c8bb8c0717c228645a9924117f945de8bb8398a78f5d8c8a98b60a6c70e9494193538a321522990d2d905e5464e0758098934f47cc4fc4191832245445cd4191a2922f8485c8a1882370e9408d86a70a3257cc2d4935282371b4436983a5134e4c8423783a1023606445a289e916962d3c6c882170f5a0f041978a6483230e841d2846f134e046c368819123261a541d286d10da64c8423786cd0f6a0e845ec90b917f14d0632490e8a3271b4408d819122b71a5433dc8510fda53820c8c695141a21ec50b884b205e1e546a389fb06924314a8d9091138a167c2d0878523ca09e4a8f411b8da21b4c9909193032227d443789f113d61a4c6c891e52092212c428879710ba44dc3f68d4713ce0d3c86286a12952408c1b4859f0b7a0c1408d815c83234d8c33d86931b221e5c3d6885d109644dc1dd83bd042e241c6a38b3f069e43148ad91490d42408c1b484c5060a06440ae467b96f6085c1de91e50f5a1eac33b867b0f3e40bc36d934107314d8e5ab8b5d16b24b4c4868b54a5a7364440a869309c2154496985cb03724fba8c9d3210d4e1a541a591930d8624346a393ab10961b34857902f0f2a44dc3da93c71a764d8c3158ccb18494f1e1a5940926ce4f1c50389d107760a5c84853c78aa2355c4ff5367943615445115193921a0d2c34a85191a8e4f1ca04884b0d9a21448578795226e1ed44089193143a286c51195270b364d9a8c9c55f22a20ef40c691930afa59242cd8a072e76549c5005409943e28f46ab8a02a78f0d2c34a8d3b10961b3442890af226e1ed44089363182e2e846068c23229206ccb0d5363877a06cc8a849a78da2269c83752ab8d2a4f5a778cef11dd619847844ef18cd6197c77851b58d261a545ac49a7874a269a733cfbb1f1e198c7e049a7934e503c36984810d4e14642a385b52de64a0c67591b48a8f14642a34dbf82764e125ebc6930d2a29b24d3d40f0d4e1b44add92ab20dd20b6324915a88df1b445eb8d471b7e16a42cd83a508de19041d093631cce20b434c8617134d4ea65f6855317e1399e7338dbf0b522f5c28c86d32d2a59e494e93fb26d70d549f35363874a2f5c6df85b526d54aae28c96f32506497c2a54e6797ae1abc28c81650a961b4c1d083a508de36fc9b183eb25524aac2ff86170b521b446a386412de618e41588e6723de59d46308c570aa230ea955cbd70a320e942378dbf26c65bcc95553638b6a4d8a9b5c51926c65bca733c5a90d7220b651c8c5716ee04ec4164dbf97ae146436983a5259e4a0c9fb470f9cce388c6df870f1dd54a869509150a6d3085c84e536399d64fea9aed2db2ec54cf681f94a8a13b4b2c96d4d0ba13a3cda5ebc46f0c820e941d086d30da24d746858bd726c62d245f68a1102765434a31933d17e12f5e28c8bd7281e121497796f31ad216d467594ca9a174d741d086d3074a11bc3208d0b26d2305c5ab8a1d26ce04ec2cd96b48a8f151c2bd4d0b874a1b4c9ae8d0b0abe4d9c2cd8d53869e354c86253678a324b3c2bd818d250644e42a4854d04c20ffc267907d220f11842f64d0ba6ba1b4c1d2864126ce4da44f78d0b042e166c1de92cf0f5a06348835369a6ba4cce28c9332a6cf14649b393338d424bbcb7982b90b36063499953678a321b4c3688b732be616a42ec928320a14d7e0959292a6bb0e841d2864108de4d7c9ae93638a324bbca0785190b6a1214b79863712ca35a4675976b0bd94d765cf8bb7167228049ae8b90a6bf1b4c368935f173e) (q (ReplayFast.packedGroup 6 0xa1c185803304e2013c17943858e360e8496c974080f31c6c36886d305ca17642f185af0482063c1b8801b02ca1abc0c383850042010e2a5968d062e3c9a010c043004210dc03e404382ca0e8417786ed00f2010cb25828b0702493c990438584821eda1b8c1650d5e090486393b128b2596c0bd83f905de1eda0ccc18f02ca1b446a386af0da60b942f182410bb216bc38d83a1033204c40bd95fd0036431cb2d83f905de0ecc072838511e655344a642ef81aa0aceb108e2e80370e840bd95fd074a006c92783b325b20c5c86d835525be3b8c179401b82f60e94b0696112396054496f8ee3003645ac1794199831e05943688d4706c6046c36982e50bc617642cd83a50e3606ac1d082c327620dc415982ef0c8e06647f342ef85de33d45a98c8782762ff2177ccf51431066664382ef1d8a39d47078198990f321c7558e69033206dc6e082e90c71321e3318ff28567493c1d992d905f60c5c18d82b323ce3b2a159c11705663a047d58f891ede0cbc84342b3856639a43318e888567020c0f892010e6244a464384b921f603ec7a682b31eed321e7c682b31ee90dc60b28e071bf638fc71b924f0766389417d831b01f65a9c25c8e46831f1b4c36882e50bc6090410585d90b5e166c08d83a50e3606ac1d083af06e25b9c802817b02ea05fc9d8818f190e38dcb578ca9966627ec09d8b92990f166c0c9ce37077a3b147f38e751a561eb43d58083022e321c07a879f205e1b7436d84b90d0243ec1828396831f06ac0c7819313fa2cd45d18ba1027609620c9cec51fce34ac350834f213e1b6c900885d20f21e7c3de83971fbe0ac43b58638831f06ac5ec8a0d126224d45a28bdb027603947038cbb1bf638fc65982fb0326063c99343718da21c6c1d786d30bc6082c2ec859b03560dc4654937d17c132a6b578b3317361a6467a91890cba53521b8c20b06e25abc9be8a0b179a0654762437186e24df45d443719f7a05ec9d889af2ec638da172c37102360e9438d81ab05ca0e848be8ec4906f1cc489482b48ed305440c3437182360e9438d81ab05ca32a47558eb90ed20bfc76283711d411da608d83a50e3606ac1728ca902ca393c1b186d30da20b0c3b48cd702fe05f42ee8e971c0e4a3c7628d852d7639fc4d3476982360e9438d81ab05ca32a40b28e4f06c63aac1d080f31d8a0dc47508837053a3a5c3b4902703ea3b42654c11b074a1c6c0d582e507420ebc76242e58da21b4c1728da3266a17746d8811b074232a4671854d09921cdc9fa863c99c705941d74cc988e618f2654c6d10da60b946d193350bba36c42dc811b1fde07cc6548e750a9a480439b87391fca1ea42b184bd0b4d32a60ba8fbc8e6f1b4488c83ff20aa496c15d86390caa49a2172cd5705ca373c6a285d105ca0e943688e130312062c0b092de85cb355c2e883a505ca46c46cc42e58b6217446ab8ca919c60e840788e53199235bc900873720f243c438482e51b820bac6cf91991b5a375c18583b285cb0e84bdf8d9f1bae0b9488883af1b7236b41b1829d21dd39b639992009ca70e840b28171075e38da671c069074a0e84098818302ca0ebc8d88dd699930e948d84ca9995217446ab83a10ea61ccc9008cc902ca05dc1d78d2a99930e943688cc91c2635ba654c5b90ba2355c6548ec919c607ac0d9821d01ee39b40bb8d6f05de39a2671cce302ee394a764c1311aae17442d885b9074a1b440a981f10306384c0c683a11b32172410e80f71b8245f46eb4e139cf639ac8004ca99d92480439987531daa3b240f88ca902fa384c77b80f7043932a61d291b119513bde0c683a52362172276ace6d02fa001c1778e249cdb32a41778d169aaf17446a285b9074a0e8436986d10586355c73681b503d645b48e18753007a00dc39992011d933b240b8817d19913b266fd8177197539b62e88e6d1a8e0ebc77e4e6d872a059472992010e6241e43888709026605f4671883523fe12342228d59a11a3c526abcd591aad38be357910b2c8135661d282c302c23bdc0da81eb238600d401e81511c5d35161d283a10da61b441618511276249740a384990ba246c46a2806302ca4edc0b785412702581494490c921ae3ae477b8dcf036a582a6a2c6d124ba17449d884990b7235140be8eb90b724ec4368925d0ba235140be91b11b9e1b449d8817d24ba17442dc8d579cda4804399875322da3bda6a2d1b10a221b4c36881891aae35646a24d5d81d248da6acc5110a7a1a3c0c4930b1bae321c6ac8cc91ca600dcbb04d59a4021ccc3a9916d1df9355e0c484990da61b446ab904f2eaa4c2c7624d578a223516434965b0729321e0f88e74934f3a5c7278ec91d56540476a41bd837a1d1c3a1909b2146552a42cc51120a11bbe1059680832303dc0c843518f3e0e641cd8351056911be31193c484b350e49cf419187320e5c0cb824b0ddd046e36886d302360e94af992830b52146482885d882370e841d2811b08de146436988590d5e064412c89a7190e35146ab8d592a3a27ea6abc69129d5351634891f30aae53ac20b89ec990f269c1d083a508de046c42c86af032209643488697190e4f7c8988b552632166c6a24c878a321b4c8fe951d1719269e1d083a508de046c42c86af032209644d383a1074a11bc08d88590d5e064412c86ab2555269e369851923fa54745cb42598abe) (ReplayFast.packedGroup 6 0x4cd409b82e50a990086357804280371abc1d283a10e3605944a884010ed21cdc34683552dbe152c5ab85af0036039401081868ed3006401180610ed12d5e0b281852dd201140a849518da61b4412085e302125ba239bd2f322de436a200c6af218e51643a340d58742035439b896d0da21b4c1d2811b08024ec4098895106ba1e243c99137108a2d5c3f98a2712aa30b25abd15917c125b61a3834906964ff45c64955832a45423a3d3fd0e8e58824a8d3810c2e0e8406a93b1082e59e4207894f2511203632090ae8fe71a64452473787421b4436980d508021cdc5b0474787f2596a39bc7370c46105c5aa47378f8210745ab44018a221a9cb73900510d24edc23083f90a9218acb25413782ea177206ac3a1026e2f6408d8c21074a287c0ca80d50da61b442ee871b035610042a6817519c63ac2200c3a1026e035436886d30bb236c499a811b12b61c6c172c7371ced04de08d80d50da61b442ee85d9266a36c438d81370d4e5b9c80281750a9a065eb6f846508021cdc72c8636826f0e841d2811b00f2035409b86d30da21774105819705ca1fcc5f08b612ec643643a3909b2d451fce2aa8bd516aa1ba60ca813b1a15124e0ca813b1c05065e08d80d50da61b442ee8db10bb2496c27981972702203424994fd0806143e32a863689271b4436985d909e6046c8258d68850b59e49f341978da21b4c2ec84f30a9a10f482a8d68826f1b4c36885dd14422f6c5ad834b026e30b42aa8c0f24b6143a09bc13b17b61a9c80281752d4615243c88509092503561d0807901aa1b446a3813702360e940cb8285185a28846108b5b0aaa0d2c60784f50a1f30643208d3a850b065c2cd83a507420a14342850b143e0654287856908e60e8436880d51a8e309c0cb859b0ff60e743d38865070a51da287c3a116b21b4406a8d47184e065c2cd850e850b065c36880d51a8e166c1d283a1050a309c5ac8a1f032a159c287c80510061e9c43192ad28ee0db61589652850b065c36880d51a8e4cbc1d085b1032605943578285026d0b96513855514350a162d8859b00f20e941d0828505ca1554513896d032a439c2b386411006307c43184f127e6512c32a8c3285cb0e941d08951143630540ca90e70ace19044018c0b10c613c4b8c93f2850b046c2d785b109ea0c5c9c082e509f5065e36880d51a8e0e8403c85b10326059435781370b5e046c5f0893517b215545ea84f506da13ea06ac1370236166c03c83a5074203540cb8285141a2e345ed8bd90dda1a842858789205e428c2b286d70a1b11cc1c2c6470c6d0a162dc8385050a2cd45d18ba10276065428595c322a50a163588cb3184225645ac89551536156c0ca87f3050a44e4287850d04ce098c3744cb391e62d6c09d96b491e706542858284870b28844fe8a1f0a161a8436d885d0f3e1ff481187fb0ac9065e1d0839481ab166c36885b1075e17440d585b923b2065c5f08a0d171a2d145ec86ed0d320d2409d90af0f1203544524197832e0e146168c2117462d6c09d9066870b06547584197944227f47588ef3069e065c10f909f031f39b43a941378da20e840c783af0da6178c105811b074a0e14479900502f605d40bf8137141a2d145ed8bd90dda21fe09d850b2b89124e3f6852a826f0b0c1d083a5023601e436986d10bc6082c47985b1075e06ac2cd85b9026e288444089fd13d621fc50f89c71966142c3508135027a124c81187fb0aca1ffc84d8799229a382c13096fd14491fee23985e9856218f2249c6a10f421e9484d87991f0a200c8a68e0b0aca098c1fb85e8850b5b448a44137850a30845ac855b196606543fb81371d86334c3849316850b32cc292813b16b6065414287fb1d86334c2498f789967380c71a8df9196a480422a97870e7123ce5f08a2716c230b46138ba9032a3cdc95c9148870b166c1c294a68ddb2e342948b44870b0e142cd8fbb0cca44ba1c2c3a1037b1ac41ca418f8da61b442f1820b0236166c1d283a11a8e06f4a538385031e189454443858c4a271a0c7c18f16b60dc60ca8d34831f434c42e879f22a2063c0ca8c20837b2f845138b61185a5d8c0ca81bc86db0c5c172c2bb0c790ace18c9112831f0d2c09d8d3b22a652743c480d5a05e1964a3b4079874a0e8436986d10e360b942ec85e30b5e09040c78d47032601e43db836d17c22d1406a92d117b1035606a8165218e4ec4b2d817b07f20aca1b6c3a1074a046c38d82e50da21b4c2ec85e30b5e09040c78d47032601e43db859b06e2066467a864727e50c5e82a84030a9506666a48b61185a5d8c12c419382ca1abc032806701b6152c1d9868d222501e638d86d10da60b942ec85e30b5e09040c783a102360e940d5819906e2006c0b2820b0b3601e40bf83170766064a18bc18f033201e436986d105ca178c0bf871b0bb216bc12083a102360e940d58371003605941b1820b0b360c5c1b682e125b21bb21b6c71b05ca1b4c36885d90b3616bc2f1820b0482063c0b281990742046c1d28371003601e40bf8385062e597436986d10bc605fc38d81ab02ca0d8c1b691f90ddb3b147f38e371cea3e7c69586ed1ec50db636886d30bb214dc357831d06da1a3a376c0f500720a748ed431782360e940d5831703250e1606a818f02ca1b4435786d305ca178c12085d90b5e1c6c2a596110d1a146c1c291132396)))) (q (q (ReplayFast.packedGroup 6 0x4e4bb2811b0d3a42b441d87e9032e04ec6998b5a832f0e941d08d33144104e600d811b07420e9406a81310da64bf46118c21143e16741b840d5869e1a741d082c301aa1e7c811914902720ef486087af24021e6439883672252064e181932c82730d3c34e80d50d222064358813906d21bfc3cc88450f5e065c35b413984160d8c0988153072a061206ac34f0d3a1a443cb87ad1076455c1b3836907761adc30c866724461cd203ccb7b0b3a2de200dc11b074a0e8416180d50036064c03c82e5092604c49d8932f0e3604e2391c72f19c11c6e4cf86d30da220640c8820b0bba166c671944883231a740c894448ddf166c6ab43bf89a6122a09cc13127624cbc36886d3075e1c6c0d586ef170a27e44888b7f0d4204e40ca88f32292166c2d285a30f4e1e7c2ec85dd209646c443286cd0f5a082c7608d7d0db20efc24880ed06021d82377d32f069e1a8437783bd1c665abc3d687ab19a61e7c8178a472046158433ec2b10cf91bbe1a785b9041617742cd90c52892427c42e80f703da33843cf873322921d4c669821c892701e406a82e5069e1b44369819302360e9424986ef06ba1e243c5902f0f2a44dc3d6902322923fdc35084f70db24314b2483bb098a0c14b2146ef970a27e40ca91490f4a1e9c3a5886519661bbc862449380f20354172811b0da21b4c0c983a50e6e1c8c249820b196a43042cd81530bb2117c2a644938d3a0d3c2ee859b21a6217c432883d0f321ed48ab86190925267e36986d10f5a21741de86ef21a51cde34e971d0d6e082c41c85dd205e166c869472381aa01e417283f72ab5124e1a7885d10be1e7c3cc83670e6a0da21fbc69d069e460c1ae88a50f121e4c3c58795226e21143d6956922ae186439a42e580f21b44369819301aa0fdc4cf82e5276214447d2859b21a6529c42e878b0c46105c9d98b4685cb1b44369811b09261cdc38d87230b3617646d885dd02da15349c082e490e716bc2ee47238da21b4c06a819300f20fdc4cf932f294e21cc391499f96a6249ea3193b304161e242ee902f271921ce3308659209120864cf90c48e6f064c1fb83a100360ebc1ca8e288e473e8cac5866728910fde06a819300f20e9409893b1265e1a842b283f70db24eb4127c85d10ca093c40c43f787ee166ca248661294d0fde36986d10bba0fdc10591e48acb2d4c6438a1887ef1b4c36885dd0416064632c971c80f3064c00d80d500f2046c1d2819107ee04c49d88ca887ef035400d83a5023601e40c9819116662e6c36886d30d321a542b285dd04160fdc65d91e50cb21b622b2c0d500360e9408d8079032606445998b9b172a166c1fb94770e4620ec3c592070ac91c8e34c93a514ed1596323859b0ffa38f42b243f790ba217c3c5883d06c25adc8ac424f8f6a065e33383ba8323065c2cd824f03224c045058bcd032a34d48a84191849e16e409893b10321093e59e89e706e22d0a0c8c19102761c8c5e381b322e506461a5932f140a21dc4398a0b14061a64869850b026a04f442e885f10ca20843c5879f0ffa1ed41ad8565077a0eec1fb8190832f1b4436985dd0416065c09893b1265e093c3918a0b19761a64a22865923c91c8e09d8bc105ff0654719424f82624ec499786d30da217741058b431676155459b925b211e2ce20cbc4f7167a279c5a1819521b21a643a1902f214644dc36c83990736191c34282b10e4615aa0c9d0052dce1a9c249811b0da61b44127859b0bb236c40c981370e36065a127c01b200a5b9c35386d30da2093c28893b11f6a4edc2a584612c0a16bc3b5860302420d5c9b68638849f03541d282c30e6e4314350944910ba217c3cf8799124e0d3c4d990232292427c17f824f106e4802493d0c510ba1e2ca24832f151e27142948a6492331fa429547378036035403c811b074a249c39b8b951726142c48c87e70a551cde39b8d989b3f0cbc5404d99967a279c59d81950a16159c3ff87eb0a55249e6548927167a279c59d81950a16159c6a2c80510061e9c4319176924f0d2c4938a03178206541cc8d358f4a1e9c4018865219a159a493c525027628144e18927205e428c89b86dd0aca48e432384732dc5249e3d590c2923340bc85186dd0a1a1592249c01b01aa046c1d283a10032008ca3783af1a6a516c0a88d4510ea24644768927092624926a2c0230032516c0a893350b36018c03097cb2d5d34d699a859b003603546a28d351a8a35be0318061030d34d60318061026234d40c48d5784165aba6a2c3a100360e5269ac91911da4c044974d0b804e5abc4904cf5a09a5ba2671c667294d335e19789d499a70654634813b170932ee1de916522b132d627b83bd0f5a1eac3a2902f21a632ce5c290d913f1254633388a48e6f454c3c4878b205e1eb436e83bb0cba56ca200c2b10c710d56536944716f90ace4868a0e832704dc2a6401ba70205941d0871b0036064c36986d10566178c2d783550306042407286d30da2178c08481650d5e046c1d282bb2cbe18f4b5d831705e639ac8df4355874a0e8438d819306aa584478a4355a18e1d1a159c71b0742064c120871b0742006c2d780e502ca1abc1aa854b0d1a4fcc8fc82b286ab006c29b871b0b5e0594357811b0d1e0d5473b86af062e0ffc95484152c410d5600d871b0b5e0394021c2bb23e9006e08d871b00361b4c36885d91b62) (q (ReplayFast.packedGroup 6 0xd462ab83510da64bf42ab801b266e014c10880d521721eb43c593b3082e1d1c5c74351882e24e2108c0d50036046c1d0821106a22d3c5a28b4d06e22d2c2488557082e2d1a248c217077a4d843d98b3310224b942cd952c86e3085c2a992d726350d46108801b02360e9406a86d305860d441b88b8116f6142c0ca86b10d2214ac3f387ef0fda428c3a68851253e159c0e084730922166c0488b73095e1cdc3b081ad1c0e47bc2aa918108d632b23b0c51d02c2414239bcf150a3a047482843718422006c08d83511702065448483a116ba232c369851125fa053c1b887970f5a20ec3a38b3f069e455c53843718f3e1ff48a48399167e1a149c792ea86a3084408d83a507421ac406a837116b6085c1a887370b3632d239bd2e5167a4d842ab841716cd0d46108811b07420dc45ad821700360d4484e43718b3a0dc410847018aa64e7a108c01b074a27d410885570aa627b420b89f084230e9408d89f300361cda0cbc105237d035610880d500361ac417291ef02360e941d08761032e1c045bd476196b6213c5c0419780361ac4172821101aa47bc1d281970e6f1d844fa419780361ac4172821101aa47bc0cb8b6914e218a439b4197832e065400d86b105ca084406a91ef2ab61aec41d82138ffa55ca06ac0d505ca006c08d83a504220e840cb82c3111e084c1a847738d024e921a8cb810aa62de2109c2130aa627c403c837084272d7448389f514e2240c0ca83710b3616942d19495087a2e1c31093ad22b232ec328883b04261dcc1a8488f81aa059417283a1003608440cb811b074a223c5bd8b5d13ea2e040ca909d26fa4b6c819820b0b3620ec422864725d61e7c3fe87b50a3a0e6c94f83bb035a0c14239831f134d223e108811b074a0e843b08b5b109f4da44f947018ec22de206ac21101aa0e944f382e51676046c59e83a100362cd459f8217032e06542a9850b109d124eb1093fc85cb1b4ca95421182621b4c97e801b02360e841d28211032e0d2c06a86b105ca308c610895712b6287c5d08195092655942928a9b184a188434d86b710761e7c3fe8561873a1fec97444938742084406a82e517421abc0cb811b18420e9450f819512b6255c24985090cfe158434783fb2c421084b7090552611158631e89650bda0ac430b92ad21421ad2249c3a104220e9417281970236308450f81950036308c249883b0d620e941d0935c89271ff49c142e58742046c1d282110276288400d976505ca09842f686170e6d0b961d083a50422006cbb28d51032d0846108813b00361b4c098849325fa03543488561103220ec172888f17850b96249819702361b4c09892fd0ac24eac130866504221a4440c883b02765d4c172819518ce1a6c44d8ab88ac3084409d801b0da604c424992fd032e03542b08261229a1e4c3c588450f5a1c0485c888f8036232c4cc8abb0a4a31ac38dc69b0c421ada380c13b178629fc33ec21728cd158624985610ccb18b42f64561842204ec098849327421b4c97e801b0c8215842098ab08ac319042b087af107a1adc34d841318a9167e15e863c8ac3519c32082170826314a292c62d0b3d09367998f95052e3d62108c21102621b4c97e819702360e9412685530e022734292859d1475149686994a710ca1ed415283ba849b1a640cb801b074a04c436992fd09260d2c06a86911196281c44b8a3d0a4a09348ac86170b3d093641d88390f3e1a1c817867d072d08460cb834b0d22006c08d83a50586084433288930d3242749be92db0b46354495081eb107621143cf85610f6a0e5c12683bb05fa03dc6b24665874a046c00d81970ec208422cfd6792c2508461a5888f1122290c84e937d25b6167c9508211043220ec42281171222066a249c1970696046c1d284930cca1c6c09d8135213a4df496d859f25421d84108821910762114041819b111e24463cf87b50e820e5cb4483ba903b18cc2f6471b8cca124c369813125fa046c1d2871b14761d862ce937c8e37199424993688ccb1b4c09892fd032e006c08d83a50cca1c6c632819514791c6e00d86d302624bf41d28c3f0926046c09d8a430e361cde35d883b0e6b1fa4699471b8c522742332c4932542065a249c6d302624bf40cb801b02360e942498c3f0aaa319451e819522a21e7c3d683bb065e2aea249c6d302624bf408d83a5032e154c2ab8a2b187a0bce10b82fe85cb5d4c9d586cd25660c7c130874d05620bcc04892a483af19a42e5419782621b4c97e81970da60e841d281390236006c0eb8b4f13d22d345a582170a16149c3f488152635075e1d281970236075c09d8a150a16271431286bb10761fa429341d7874a1b4c1d08139032e0e94509801b17f2085c547862503ae519a0cbc6d307420e9409c801b02624bf42498bf91426085c5478197065e59820cbc3a502621b4c97e801b092658d420995f481ab006c1d280d5032e0b94249c553142e04ec5a742e5832e1b4c1d083a501aa04e400d82e5027652f45a742e582360e9400d8a1724b228520cbc6d3074a0354098819725fa284a0cbc6d307420e9406a81390d3a04c400d811b25fa2fe45fb8217032e1adc2ce86d307420e9406a81390d220b942e390bb103a1ed4b4e42e58cd61994b30419781aa006c1d083a50da604e45fc8217259504e60988a0d168a04ec97e8bd881ab0e841d2801b01aa) (ReplayFast.packedGroup 6 0x105c60a861b09d21e74959859f86da4de2295c6d10da60e8406a82e102720ba46a486d10da60e841d280d505c204e40cc82e917b20654612807917421a8c8a887a10f32382c54d4199944e0ba450f413980360e841d280790da204e42a881990a560d7c48693668a5724345ea435f832a1ba4b5185bd2b8e1e220ccc52301aa006c08d83a507422f8451381952c024d0c9b187fe827301e417080d502360e941d0819902722f840ca8a2682730e841d2811b01aa0b8403c81990da21b4c09c8195121a286c27482e59a661fa440a82138b3a170a09ccd470271066629186d30da2084c3cb82e51a8e06645f042e582720d2c12c813b144a27f435190a9138d04e650681390dda4e649cf407985c2006c08d83a507421b4c36882e505d201e45ac8b5b16ba167c4868b5509d215441af92ed26850d7e2ce8b5a80f31b4436983a505c20b94174801b02360e8403c888285d30d7c83740798da201e46a38a6314e229bc5328217032a0ba203cc6d11a8e01e21afcd470d4e1444434852b2c0a221203cc32f111a48bc3cf807917024f3459f4079865e085c1e087b3102224341af84e910fa171c2a8807886bf2d9c0ca835e911b2d3c5a58217121a2d1c444c55110f92216230964a91070e944f482e113ee0b9436889c1065e351c4f38879a4aa38423b0d42d1c21167e5ad89eb032a2d121afc9ed042e0d7a295c6a70a22167a1afcb4716aa0ba459b42e58036046c1d280d507421b4c17289f916c22e2410b835f102a171c27484e716da104c5bb435f96a627e45c2819516c22e2410b87450ffa32cc9a1813125fa2dfa172c01b01aa046c5c2859d17110b8606a801b02361d841728b89170a167406a876105ca2d4c170811b170a06541d08b6100362e2410b8cdf259106ae10181aa85cb006c06a83a502361d8417083a105ca2f8461681950a565d8c613960126861ffc84d87eb06be4e7c13086652ac914ae1d080d50ec20b945f082e1023630b40ca801b186214ac3cec641083a307a3c1d0a525d114ae1d08be10d2a4acc42582b12ca637fa172c01b01aa1d8417082e50f06301c2958565aa1a2e6a295c76101aa1e0c4a689490a5615923c1c56505ca006c06a811b0ec20b8495188cb136e31cc0ca87370a562f4239bd3b3216245222b2c2e50036035408d876105c215946038c0317fa085c39b87ad07820cbc54a47378a1624622b2d1530f121e2c89b87ad22a2065485c8c7285cb006c06a83a502361d8417086d3026204ec387821705ca15946698e328e1f4bf4636459fa3b24edc2a4452586025bd43c142e98f3a4522170c11b074a0b8406a8761148d0b8606a801b074a1b4443c82e11a8e292a170c6d1074a035443c82e12b76228444e852485c31b441d083a501aa046c39b8879110a1a5444188891432228451884e902ca14ac520929104b204c44ea8cd72c22189c43e93230416190451c842105d20b84206904b0b3e00ca175d65f24c10b8621083630da61c3c25782e105d61034b1f963d051250aa174c2e9259a18f2444c6d11a8e21e2295c6d30a5522166a389f890fb0cbc2748da890f31b441d2801b01aa21e42b08a4a90f31b441d280d510f215844fc48798da20e841d280d50e6e1d8450588791416335ca81946a90f30e9406a86170da20e8439b8a1919ae38141dd82b10f6218b431c86fb1462191c27486728ec31b442b04737944e1586315906e87ef4f0c81442118d3a22920ebd65b06e24b9206ac21103ae0354a4e86230422075c06a83a50da61cdc2b083f710f24a8c20b8760880f4cdc203841909251d862888883110a1d844ff4879842203540eb856122a61e443a5873702360e9443e975710f121f606a82110e6e15841d294e703ae0fdc8a98793108a22344448a2b1406149451f871b139921e6a7391530f161eb485c8a3a909f139c33a4761acb64b9424883f9083e592a390c165030a2d5c016851d02421c84b27456182360e841d287370422075c1a580d5215e158420b841d0c82302a2b0d4e722a61e2489b90a30696308450f81950ac11cde10881d701aa006c08d83a10e6e3044614841718461d1e28595c522a51cde00d88cb0422075c06a811b22a61e4c42287370e8e065462289a507ee2f242928c710e362b023a3c21101aa075c8a98793108a006c46583a5145a225c1fb8a070a4a292438d89d08e6f084406a81d722a61e2489b915086a318a454941d786a2084400d81d701aa105c5f386230cf6190420e8bf08cf71a44a2e43518422006c0eb83a5142e03545fc947d2c6a0d44320841317e10d46348867a83af0e9410880d506a21cdc0eb85531426085c3a38b930d3a0d24a118951215d1d1e39b83a506a2035410881d70aa6284c3a38bfb0d362a3c310832f28251d1e1a880d50422006c39b81d70aa624f44a085252c69075e1d2947d1426085c0eb473786a2084406a83a129ce2f621b8c3f92c950d4610880d507420d441b8873726ca2e3239bc0d504220e841a883710e6e2f7c34d896d27751cde36983a106a224d4498852b8a22107c248d2fd2cb60fe494443718aae105c5ea4351874a084406a86d306a20dc42ab8417141d0dc643c887d25fa053c96d883b0f160d741a3834913f61abc8ef849286a3084406a821706a2075e0eb83c123121eb4340944283af4d54333821726aa1aec421881103ad))) (q (ReplayFast.packedGroup 6 0x232c06c820b02f64cd40e4859b124a514449785070aa61a6c2e2892d102e51e441e94848467019c031968681b3258c06c88cb04661da41da806700ca018c030854d28f635bc2cd820b026223ec4b7854b1e4e249434e8349276622943c88617102211c426d85c681b30364065806300c235bc0c4814d0489258e4b18417076908ce0308063031235bc1198913041604c44a795fd28c624ba4d2c1ef0439258e031806112c51da6291806300c24cd40c48769046e4a724b1c96303110ed6a3d95fd04160ed44a74963846e1da21dad3350b36342a119d5fd01b603641da894f01ba032c11983430cae009c033806500c23e3c7e08fb71a363d44197832506663a3a4a7c94f266a166ca2a89631dcd25a61518d06929f253c99a859b12c625a44cfc6312dcd258e4cf949712c5267e033806528f2528c30b90f692db08e4afb49658d361a7454249578c6e18f418a8eb292a319049ed494dabde14c4864494984a617b24a0c48f106924f6022807c926324c46fe49398cbe19ac7d9493581164ca2498cd8d037206cc6b949199ba206e477c49119e221704808490d9dfe32fa45bc46704ee17b2146c01b05f109de030804704a60a3403e8277019222dc1fc9388920f0e4483449038c824eaa45bc28d008e01f41298277019201840b288968ae702040438d80880715cc2688402913b5ee489f489b9dde37140da8eae912f1abc2a5868d1119224e1298608911f12cc24784ed0eee0262446d67327112226041901e910b06c488048838d1e21a6290886890ff08dc2c8872490d3147c01943199fb2198c7ca428da702094c030828d2c263d22146c25300c24e04b098463051a094c236806110d10a36236938108c6094c030887f051a3d2418c88b690ff057c9f3487d94c20cac5514869a0563b92304d3710c1120de93080e309c904de2c286df0a32401435385a9026e1522417c50f1ad11ffe2568ec68fdf47c4b42856e8f6f0af431c479d8f3a07c40f68e908f3b392c0f58e508f1b1a54a9f47618c62420a39bc521025d119e23397a30c0a00c483280cf051d1cd60468ff48e1f020c8ee46ed81d23a3a374c0cd01c214121f2c6d307ca0fb411f819c8d0f15542a98b0e8bcf179c78385bb202909de13b807c8bcf16f480a41fb831a07ec189974083f704140fd80610f6e146424385b30b05179680786611f5515962b281dc8adf00e4078806c8acb509c0d7452b810a0bf489344e5821e1412203d07306b90bfe1408b2085d3483c8d496c085c3534466542598aea12642b7853482731394257413584c2453208dc641109503560c68e3280f30af412f401b874a1b4c161801b01aa0b8403c813504b228644508a4d0696046c52092fd0262454c3c48795226e0ba450586a32292408c1b489b3240209ec13e883682370bfc09a83a501aa096450c807927c604d41d280d504b2006c08d80790d2a04e452582ff148e54542f6861719ae390a17fc11b026a0e9406a8259148e142c00d8a4b05fe1fb43208a3908264a4429342ff8f2201e409a83a501aa096450c834b05c2190451c835b04c20bce2f682b3882618ca12cc01b01aa046c09a807905c2096460386d3056631b417981310e1d0bce6398195136e1cdc1748bd085670664639425981aa046c09a813900f2085c12c82f3056651a456142f380f204e412c813b042e5a0c8f187ee85675a8c601425984b20acc36992fd026204d406a894d0272006c03c82e105d21592159c01b05c204d409c821701aa046c03c834b056631d44d58ac305d2179c5e642e9880e075a159c07905e604e212cc139042e035408d813500f231a417f8bfc826b04e403c82e10da61b44174852b0bca04d410b825905662fec5478d4717260d242f3c6a304f2137673183bc856701e409c852b0bca0bcc09a4259842e1ba409d850b2b8a04ec10b93b31a8e29dc4868889171d04d609c83a50da20b846a3813504b224344ff425984b213742f382b289bb24345174259921a272209ac6d11a8e179409c852b074a1b4c17082e900f21a1c4e2886b139a274c4e1834b0aa21bb435182590f2e1eb440a89b306d204d41dd83bd04fa13740ae46878da2351c2f281390a560e9436982e105d21a1c2a886ed102a4342376c52b0aa21cd42f24687947e284c2f38a028bcb04e408d83a50da20b842f28a15148a273c6a38a050bcf38443cc87af2185179629586d10da60b841748139023617945fb8c671572085c3688d470ec22f022f2c52b0272085c08d86d100f2351c2f2878d2d4517965ca8a91065e50ca295c11b00360e9436886d305c20ba409c80790a5631c45ff8ac114863194b5187890f2a38446a38bc88a571b4436982e90a56285c5fc8c050276351c9e08b9706ba1e245498795105d14ae368852b147a292428585e51a8e281c8a989d10f121e5470845e5912a224c1a58695027a04d46a38a070d46274470887970f321e2c3cf86870f5e53e481185e70bca1bac3ba92bd077514ae3688195033231ac6a38bc322a21e8455d87991c2104e603c82e101aa006c08d83a507421b4c368813917ba30a45118c3105d2308c0ccc87f2d4504e609c811b07421b4436983a505c2035461682e918422f6c6158a2100f22a746a38ba30d465a8c3c487951c1504e636886d307420e9406a82e1027206642958be1032a309c61980790d2a) (q (ReplayFast.packedGroup 6 0x1ace356894900ca135c309424f8c2e17b4127938121c20154476842511ee1b9c78192e4849f185c2f692992702185c2f68055081a366420e803300ca191c358869120661accab2824f0db136669c086170bda0154476838d19cf339c1394d8d92de3a126c0c5ad0bbd352609d8d489ae7305c3228afe9adf4e0446c4d098d5e4e0430b9611050a1a3c20d955723163424269863882bf057c1c382771aaf57bc0c34d4f8d5e5a4a6a4c9db0c8a28a269fd4ed05e934d621184929a1b16746234d0bab5217b2673c94921b5338e06880e104891b9e0b286ad25e61b9c1c54cdf8b0a1b5266dc5531579334e28c8eda998b42541474cbf830a062402294b4996b090cb854cb38746509a656c5130d1d0de634683790a9d327600d82f6990f5d6c0c14c558d3216748494c458a7655aa61fc20901c930f626c830f01c92e4e120819c89f705a444b428ba702185c21e94952ad616c42d7828b01ca13ec03d957e96cf48c48a64b57851255aa5a2c1a30e6d2c3e96d88450f6a40cc55cc661077528fe476888c9457146ca6549ad863e26b2506c4e7187127ee130950e93db199c32c954093d75a5c2ce81951a1927a62d4935293cf163c2f149b9874a26de052859703c526be8179137218a166c8a4818d1cf1269e0ca92248a871b8c9e9423d847a4e8c2a19040933f194c32a80e49337133c31b4991819e49d24c1c99d29fe205a203c3a5080d25f68e282f0929b49c4a0f40ad820202b200cc01912991cd600c8734926b006449a48978032225a441c019110521a600c8868911b006444643e580320f92248c0190921124e00c849292e70064864496f80324a22177c01905dd0a1600c828492c700649b5494f80323b7a4a3c0192279150e00c85428c7f006431f46e780321b9a49bc0191a7d24be00c9118818b0064062492d80325b4a0cec0190339249600c963c866f006419b49218032445a489c0191e9d089e00c8226921700648d548fb803258fa47bc0192cc5052600c814889e3006427848ed80325882277c01909dd236600c93e691a700649fa48cb8032469a462c01926a1230e00c9324917b006488e48b18032251a455c019253508ae00c822a90eb006492347d780324922072c01901c913ee00c84fa8067006401945158032145239fd2790afd1bb61dd82b1063e4fa235cd31d0cfe54a22e2c3a30b2e1f5a27ac73f0e5604fa203c0a505ed0f5e0ca809303810ed600d86d4860f597c8c34225803221a4b6d803283d30cac52a40dd865e41fa06dc5890da9036686585ca80cf042c94040658512575a030d48d0c464cec4a8401981b23ffc00c4027860e1bb200cc019004e03640f488cb28060e34b0f88ab116213d41a488c30c82105c4558131080e2312013c02700ce01842388019004e019422285c501b9019600c88d280c71a349954027ac3e006600c898301b2009c37180db04860ed41d185910da9009e06d801901b2019c0328063004e25cc1128921071a3c9c35c9308844b25cc99a859b135d036e99b801901b2232c06d838d0d3a53ba06dc0d911964ec41c68131004e23dc49083490c4a229200cc01903d1009613c861d1035006606c8019071a232a00cc8bd003221d406c80238b220e8c9df4019804a03641d081b10dc6008c00c8225276a0542065c6412789009606d80cb00ca018419f8cc5286e019403080db01960cfc66280190362029c45e80d90dc616e42228063004a23b436a899b07ae0f0c16087c50f3a236406c83b900c6018464e8cdb01e246bc11180051c39236606c838d11b123b601180190b1a0544112d40301b1087e34e89ac81670894059821e917b23b42cd80d920823eb445e48ed81b21b8c12194031cd604c447690d519e523b64898991119f0d2440648cb81b2018c0308243031122f606c802300320544a0146f99af61a24742461599f206e466041c9896a10aa0dec55f09150376467862d117903660de86af1196037430a80d9037a0e444dc9447129d037646580dd0c2e18544a7806300c21be4485832f0392456441d88450f6a519c105878b22ea0d7237cc94f11960cbc37c871a9197185406c81bd0722234c46785c580ce018c2a6859b292d08ce30c87c081bb17b400c802504e6019403181bd04660e2c2e280dd00ce018434784130a9a146400d8d0908e2414c7858636846708cc0de46158b8a06f4356862d286908ce34682328b8b03640de839100ce01942e295030c2e232c35686150c8e353a465c0d9037a0e442e286332a05171606c81bd11ee0e444c18027117a1714465897d0e3620ec3c5914d126d232e03380652ad5171630b894f01b206f447b83911306009c45e832f246607263409516837b009c0de8921004e22f44a793350b3657aa0dec1c904c217140de894f082e2314197946b11f507262e280db01960d0c0e4806500c2339c20b88c484230d241084817874a205a2e2c5c5039318c40e44817814a0be22e2c817063e17140328061003200940e481e92e0209cc6738ee8902f019c031854d0b3606f4a24894e8b8b17140de4769816601ba2e2c769041617123b4c523076b018c030802300320ed22e2c94f00ce018c2a6859b2d5d141e91a91fe876b05440c141c9872a03620dec1c9037a267c49741bd837a03620e4c1c91196018c030818328a204c44979337124a154ca3e88ec8393) (ReplayFast.packedGroup 6 0x459686a86430c82155458441398b1204e28b0c6bb107240bc41d87e922c234cc8b286430d7145966658b28a2c31aec41c902f107a1a4481b915682731214a3a8d69202e133409c515799962c8a40ec6b11039432e2f686b12195208e411850d21d125f69b8828712f9451615e823aa27b17fc82a8636870b166c2b683851f4544d668d8f511f763cbc2e68448a25f1904b52512b8daa079c11b86e4a23f4dc477b50e3a1c618e288ec6e319bd44665478a8b1522445e2aa8d32a2230a5c4d9510b8bda11b419e9436a1ef315c0498b24a1e359dc7974da38c7218dc16080e3283108be321864115dd04ce1178da3040e04ca7a6c2a11e99434e15e883e90fb434c43e50ed82f211c20c9d0ef2256064a873c17f2e0518ee954941f0c7540b681694890a9143664ea8ab701262982869c32f21a50b5e19482d6a167190c8594345809a0d1286ac6430c822c526c0d3c51b02395a869c329160d434646c863285230a447908948a19b17b4865c4170c6542ce19490b2a193190c3208b1c94af190c3208a56a183190cacd50bb89e241aa856c31b215942c61408b2e99ab0af47da404b90aa012c2f14a138076335228bca030a2e284a856d4b72cfe15f2046c639011a591401950a989b235a26c0c69b0d3a3602852c5192e7d42866998b16a13b155c58c509384be3c0a847d40f090a35a22d7c5af1e9d421e2068032a0ff191ca3a507384564a2a833c6391ff61842828c10f20a1419695491a2a0bf11a42f15051acbe0d027b4cf690bb941069ec902b90d215f2813c5a90449407e07194c4a033146c943482b90563dda80bc0cf01a2195a7fac27708a13fbe35086d9223e217a7f2c64121b910d61ff84351ad13ed6ba482f09f6716a42a34ccf999e18f267dd01919f53eae36f86c69f4b00bc2c384892525035e240858901ae00ca75dc1f51d75359e34f8d669f1b4f2c4464f89890e4a12022c04520bd3e1629d83869ef348141b24f77890618f27bad38114553dae2da854689cb46842724f119e222eaa7b4c4cb0a0132560499638926324c464a4cb187f241f230ac615196128ae4128a2b00653d8e954941f0c6d3d3ea0c8d689e6f07f48a24f2b89d2138c55a4ed39a863c346f791851da533ee61d84e7189924c6498829919f533e667c8fd69e435bec78dcd3d0c713c462738bb09dfb3bf467f4f0b8b1a4fe22f8c5f10be617d47e545f19ea617c47af4f0391f618f277ecf5308963d5a18ac31505813bde05b863899ef458498783e892d325a4a2f8cf7053a3caa4b4cf4d12d23c6a165cf171b4a0b2c7a14ef39a0e3da42258f6e9dd31d4c76f4ee7807200dc0034edf81e2088a67cd47f1a45330667c83a919813b56087927688a3114476a45cd8b9a347c2238d1c8b9b113c2e64edb883a13f22f2c5e5202e3ec4331900c9dab348c7e8844b1f913b4607191348de705944f443f380be0fcc3794ec9a2a24b8c8a94ec58c864f12760c31f1e793afe5d5855717753ae6046808926ed3abe73d919f2c453aae8008cfe9d430984b9a4e258c5a389249cc01b12713a5e35886329d2303d40374e8fa00249fc17c4e8d8cba5b52744c2b120453a062748f6a9cff54ec54d4e77933a39d640b8067080d37fe3168dfe9cdb09e45af4e698c8a1ae2118c58504610de6345837892db0e844b64cc381d2330a723c0f91c8d35360788d4c9cc718b4abd4e538c5a4f8265ac6e3196938662d88e18890316242404573810615ca41fc83f0c71394602c90ec9c9f130cb93480983e62022725c6912a79183e315860e929f14644a7415583de0552723c4b52489390e31096d49c7b1a1cb124e37a99a46da343d62b0d0e155c5904e2f8d1e477c29896a092731b94adc46198c32189452f45e592721792712d3e12b0255ea70ec1a32be50d1617683449c2729641958a9a93a7186431289d29c231b8c8b34e0b8a3216a4a7e4e078dc6090c7354e038486062a6ffc43d2cf2560c9f04d8f831604740c44cfb99f63c846c78e8c9bfb1a74a854dfbaa122df26c0cbcf0aa62f12118c2311b0137e62d4925c9a7f34fc1784dd782764e6a228d62f1a3e11447e14dc59f8a11446904db992de4bf26d8c6990db136a60c680911d7d366643481a5252d36367458a4e86174dc41854d4f814212ba113c22703cd34263128da8968b18946cc49638a3a353a145c6430c822c6a127c1451689057e127828b02bd1ace28a8d8c85174e0420b8511218e1b9c207892482bf0a2c9d0815f0dce104c68443e78a860f9c2ee87d70bc50a2e0af86e727020d4c4b1415f82be0a2c127415fa7421ab49c0861700aa057c359908d084a0fe4309836f04e91ace30b824f27421accb3c80552702339e2068a3e8d67185c02a86ad27024384ad4918b04e610944a480650d66184c889863d172649c429b94c282bf4e8430b80550d5a093c673967902be10941fc861304ee36c20afd38100aa103447686ad02be00ca673c0552b52339a6d8c1652dd2061c11b8d589b53186453948978062225a66dc6250c32336c5624d998c322a82127d3a1049e1b9c9c0841b0812104c4768d08912f00bc6b7430b851e0c2c1784849819e038c28146e78c462122127c24f0d5a4e0430b843d0c260a241e6d61111b1093e0b2824f0c2e17b413896792702225c21f8a3e87870f0c1e6424f8c2e17b402a824f04e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ec3cf8127041d085698a883a841f0e842118fb5056208542ab84e0824f049c32093a6819702b404683a108463ed4b7d853109fa083c09393a10d7620ec42088430f161f2440880cb049a2eec5d58a0109d22e441fb83392299093606580ad011a0e842118fb52df614c41078127049a4e8435d883b0f3e0e842118fb505621124270d02317c511269d086bb10761e2ca7c88410f9213f4274845b08ba109c03482991de50ce62e5845d03720a8c14c8dab2e8e3d2a126c0cb27421aec41d879f015a02341d084231f6a14c410ac2b120462fc2107c127011a02b41d08531042a2ce459f8b372052155c270883b0faa4e84320820f1e790856298808d015a0e849d0869d0d6e20ec3ea833908924e8412686410429083e18f820e867302b404683a108463ed49d0869d0d6e20ec3cf80cb043f0ac48118b4881974e840654215935a083e17c80910939049e056821f058614c404683b927420ce42ab8f2b0d76049c420884314fa22cc4e188af0df62044320961b2a4e43a433a820f042a1314a984339954a19044e64127a7421a7435b88410df602b4093821f0a620234292831f06721cfc5b1924b15492d8e9d0869d0d6e210437d884e8e7f4e8434e86b71086204441d878b09fa148c9d98641154a272c27497450b963a4c7638de48a4b4e8434e86b7024e02b410f808d07420bc415895391086204441d879f0f160d249d98641154a272c27485cb151a06cc1ce421f8a624e843488a83156a1a7435b86f71075049e29880ad058602341dc93a12cda29c445488ad14d227045318a6b0d761a7442188112c36083c10a86bb1086204427086411e7a149403040dba1fa1e3a056c5310e7e036c18f93a10d2202b42ab812717563c44af84127824e3982056c53109fa2d8c39f80db015a0c7c9d0821f1e522ba45dd8a071762099427180931b393ca634e86b710761e2ca9d8eb11e51087e2248df9167e093410f473fa7421cfc79780cb15c53cbe9d0869d0d6a20ec3c58e29276604c406d86b1234217b4b2f93190c66506431e86370bfa1444759473f9c522d8c3218f2e8b931a74867953a81b72d8c29893a101b617249e2873f1e513eee9c5953a9e533ca42ab8e6115c13ca67308ae88e7f14c427e93a106520994794873f0aae3984788473f8e7e39845d8473f89c61cfa2e4d3a10d2238a4224824d26460ca4567855715ad0936271956116d1036e298812716c62b442f6842327ca3c849d089690d76093403e817f02fa20ec06780cd01a24c643c594190c7a52bc11785c92c66036a797c26523353ac63208643163138a69d093c515a319043218ad09bf319045b94b638a62295c9d089cda78a3984541855714f514c620b808d196a3eb4265850127625c3c067810f139a05c437186b10bda14c43198df9161344f477249cd84860edc1f14835a9162dd23aed4c70a511cfe7308bba88932dcc2ab8b6285674354320864313ba3cec56841278c82190c84e8b0881b719044ee408d8d6217b404682c3024e123420983951e42006c74780db05660ebc7978f511a3643c4124803b04d61d7438988351b8e46c47dd84550891036e00d92fb0dca036a159c6b1011a049c1ca85ed0826006c7478f21084210749c093a1107e434c1d782b1056628ac1a386bb10761e7c3f490f1072e4462159c5ed0d620aca28bc48528ea16246b484d901c21cfa093c08d058617b49c086b1075e145c09383951e422734230846908da44d24e6c395075e0b0cabb8d59211a0d5c31986ab14561a3c024804f0a3243c40d68e291b8e3ac468d81b71c75049e046801b0bda4e043588423081e3ed415e8033081e105c09385871399145e04685ed0d6204e428b851922e645d6abb908d06ae55728b9c08d0036145c35881390bda4e04211840f2b723ed415e803322e61b9228bc6b1072a023409c9175211a06b400d90d306ae356441f82b10bda4e049d086330d7628ac355883b009e1a3c3f482f90a12019c2938e0d0a2d45d6046801b21a61ac409c85ed2702108c2078033024f1444319913d2eaa049c7725173a762498caf7452f8da60be209cc2c30bda1114234846d072a3c847998f591f9e1124690408d8bda04e4297808d22df1214a3a85fd0a32255a046c1390bda3c84297833d0d620e543169381274245bcabb908d22c250dc024842510d202341fc86472bc652928b7c1390bda14bc358862d081e161c1d389cdab723ecc372452f827217b419e8f210d620e5431693a10a5e10744e694372eb65764865cf2f1ea20a5c7c749cd939a432c2aa8a5922ce29fa865d05b14a9273634886bb107620f43f486f1139a432c3218a58a2cf190c730452f827217b419e8f210d620e5431693a122c250dcbad80d12832459c372824d0a5e45ae8b296d48a5f17b431b85fd074e255c29786d4a2cf17b409c862d1e421ac41ca833d27424584a1b975b01a2506431b8647209a0904af185daa2c3295cb6a50cb9a663cec53749cd939e34cc4e64d498d6e20ec3c587e92daa432c8b085551a92535a6ebd0cb0a4e1a148b08dd7139619144df516194d6191452750cb94b219145584965aeb604140c24139a742432c4b284130272459c8b0496592ca20728b3c6991cae1a6435b8839205e20ec3c5864322ae15544edc9db15c214a456749658bda4e8435883951e42442c52b89651cad) (q (ReplayFast.packedGroup 6 0x499c357911f0705149604680430bda49fc10786650a49083e6ac838d1e49023604d85ed0086083c04683a105f23b1c06890851e9e44f4a4a408d841e1ac402185ed011a199420d8409270223b47a780e31dee3fec6aa420f8086083c1d082f91cf6467c298c38d2dd1083e02185ed0a4a18b4abb908d1ab20e341074525a7021ac4319841b081223da1f9c8ed21a622321d5c2871ded08a691383a127020be49668637133e08a41d543c78c0218da159d6d7041e42640a58f02841f17b4107823f20ba3c92107c3e3031642640248f028137010c24980230dc64e042f680430566026c1d083f3223a49fc869820f0c5a3564701420f8d620f34319409b85661ac402180230dc617b4292809b0c5a083a04dc6e30daa4e0435886330836102404d905f11da0f1c35795752609149615986b10bda161404686650b0a1b4c7a791a10a851386021849388464e04207849287e70e8417c919f07d90ace1c68042841f023484695f3257e4aea046c6332aee368c329865528323ff2021c08d216e4e84021820f0566456434c883b0fd214945db8bb91776154c69942b3841e0234358858b05660fcc37290448567023402193812742087c270420f808602349d086b1041e0fcc1d2883f05660ac4298420f811a008c1f9823b0562010c9d0820f0a6329dca4f8a62841f083c1f9d3a109c2010e9d0869d0d6e0fcc021883b0f3e0f84549812715190fce298808d07e6164434e93a10d624fe435b85c9107240bc1d785ed05860e5479086d90c8e18dc82a94192096034482e91348b934e84298808d0b224fe411d82bb228a4e0434e86b7107240bc1d285910db2529c323859b0c6e56bc1128487018a014c8394531a742010c8b043f3811a008c1d786b126ad0f869d683df86da408a04dc4690bb1019e2748c548087019c021809b011a0e94358883f05620acc1ef869d274a20ec3cf90230d3a4e949d093a92c6a049c332923b18090f7e9d0869d0d6a20ec3cf80430d62023404d82b3074a20fc158902310761fa417f812717de34cc5f642ff97fe34cc5fc42b3874a20fc15d85ed1e4216449fc83950a6219942368f4f233a50da10fccd30565010e046809b0bda3c849d0869d074a389c35b820f10761e2c2c580430d621b94913905d043e0bfca90872485ff4ebc0d082b3a44e162c1d28f89129e0cdc15d82f0843f0f841ef9436841f02341d28e27275e162c35893f9072a45142f68f210a62387446c409b8d6217b4790809b072a087a04dc6b1011a026c2f680430d3a4e84159820f1f760bfc2a98eb122b90ace1d1869d0b161adc41d878b0f3e1fa4a9d82b3162a2c64577940d026245240c6957885671a7435b81271d625b52107c69d0d6a172441d87e90272049c8508b148273589c590409b80460aca021c04300cf42dc04640438d62010c34e93a100ce083c35b883b0fd2026c2a991ef0cca2e1c7968b4e81371ac42f685270a1238a409c917480cf1ac41ca85ed1e4202342c883f3074a08ec298866508d211b4a1b96f700ce026c31b85db1d52078a298c3af1d1e43c21f9c6b1011a16441ca85ed1e424e04885833d0c664234abb9437046e012482690010bc60ff4813815902de2c22159c3950bda3c8410fd10b067a4234abb943700925d6cb148f0280871a7404693a10046010c85b820f96de2dec09393a480874e8402196d4824f210437d883b0faa208a021c08d0a46008c9d08df90aa62b449138ad10d3a1adc41d87e92702190441a821f0086253a056c13b273a484c35a408d815a049c2f6820f0c5a11b479093a1056602341f985311386281c500855309ce190476089688a6304eca79867b0c822eea1f9cbb70c823602046c2b3015a049c2f6820f0c5a02349d083f309c20e8488e853102762824500869b0a4914c633d864117721d1c5c844e1adaa1126321864115c50fce3e08bb68567049c159424d827657142944127815a4e842f6820f0c5a106c046812707e60e847da82b11cc24e8434e86b710761e7c3c5864109c209321f9c69d27421adc09380ad10761e2c1f993a12da9049e056812727421a7435b883b0fd21e7c2f6820f0c5a11b420d8f21011a1a4422483a11f6a20641588df90c822dbc53589ef16ea2d242a9940d12d209e41a7839d013606dc6d64449a7420fde56896d4824f4e8434e86b70bda083c316841b015a023409383f707423ed488e82b1089214963208e56889320ec3cf878b0892138629496dd146d11266288bed297628ca1fbc12727421a7435b883b0f1602b473083f3a1aa190c32096ea841f0fcc056820f27425b543208bb7175615545db8a01085e2e421f9c20f05674e843e08b38841f1ac42f68633015a42346ac9577011a0acc10783a11d1e0d5c1d095770d563dd4347804f0a320be42cc83dd07b2062a19cc4c107e50ace9d080ad011a049c10783a1223a20fc158869d0d6e20ec1598e570f3e1e2c320824d0a52155451442b38d3a1adc41d8e570fd21e7c3c58641049a14a46998a34849b408c5f6420fa7421a74056820f22ca395a107d3a10d3a1adc41d87e9015a0acc7304127a7421a7435b883b0f3e023434881270742447441f820f1031087e5b78d3316e1083e320821e824f4e8435b883b15a24c52065c641109d02b620b85312742032c05687c11d7d02b606580ad011a14c49d0869d0d6e) (ReplayFast.packedGroup 6 0x36b48ac88450f6a3a341dd507381e243fa820d381133d146e36f91d920821b7c2ed851b2dcd410681885da86e70dcc2a6503182ea1532814ca0b02762f1a28dce5923b21a9c28d902782ea15227fecab716ee099458e4fc78aee5b8261fc4cb187d3f065ae832b15ad3eee042924c9f57045c7d2c56310113d960da8dd09e97512c631449189222b6a7a3ca010af53cf620680429e5f1ac47924f298d22544c8ae4f25a16e47ba790c20911853c4e35295489e23190cad04f038d9a544472b4c9fa942454a1b3c6a106ce57fc8624c9b8c565b9a155c61d065209e4155953a8de7190c85986f32b411a26197946a87171a34344838a83ab07541d34c999932327c14b8c9a9d931ed43c987a71d913bce4fc897714313bc6138826f00653b9e773806e9c2f095c70b4eef80aa4dbca76826f08713b0654b90f513913afe07880749a033d9468082a905423d1a680cd11053e340275dc0ff29d93ac602f80870976449a74cc11d23be25ca01fc249007e0a5cb944dc78a96153428c908491971b4419e919511960bda013cf511a363edc6e380271f813a5e29b86029d2733d41b6903c9cdf18f440e93469c97189cb474e49865e2d9a714c6e3207132de34a8cb69c4f14e42a090708a7b14f429b9070935b013481890528c1320ec41c87fd205e26b2076c0ed0a550eae9b883ab0c11388669d8aa69c3b1cbc3dc84c11c42173a250c4a10da937e6071919c9a2f0a7c68b448ba3be122a6f2c6a91f55133626686569baf3d4c2608f5a9b5b057c9d64dab9de23c1c78986631ddd05a620d840902d223624b7c4d10b6d0c462068311051d0bbe207896e851f59e401982710bd905a60b4812905de0a3a6d4c28900f1367621185149b33167485e939e961341c45844c938b125302094c6af025117e634f85f88d67103c3594bff9e2a2592022c243047a0112270c61b09c11bd637a8c9317fd36063218ada9ae7190c5304d598b121214949485b82764b8442d4d55883a010a6a7c6431c95107e20f81d69a9301540194c9199224de2659c4e91965338e321861d0c92338a6a2c6312b1933d63218ce3a6fe56825b2c6930d2a2d92662c649237932fe354802d0c1204a2659c61b223523a665688e9084623b2628c40d084223b25ffc0af031501160228cf519692f8e2ce885b032a35125ddc09119652dbe637813b14991e3e09d8abe89232c9409d89e4883f144420f849085bb1e3c3c4877d226e0b746d4915096c706545c24b15a7a249ba14dc04d05352c269b68fb495fb4bbc2428a0095c70af421c496592ca061a51fc1fd2b5528d6663803288fb163cb4a847d01c928ce3c5879f13d128a64cf957a940f0af42034a01a15218da241c4830065208e05283a50b2e39d42038817133a078c15d82bd24c2047c1a19411279d10e62c595af104510d621c843493df27bc75d8e4893df07c40f98e6e93d3454c84b915090b70654ab9482f832a216a277d07f295110562c48415090a1204287863705720af4019882f133e13bc6a749adaae214349f547018e0226b4ab949cd97ee14a450a49ad83664c6a4bec83b108a1e2c3cf87b51d91258e00d83a68b93157c82a4543998a5832022c24302ca172465f80451c221b4c2a14951821214021e3c163078d24362c5904091d3144c7d2482f803a20ba457c02f12c508c63718230911f0ebc48648358c82553a113d553044d0f9636783e4905f034c6cc4823870a089240ec0e3105d179e2cd85e68f930d241a58a768e7f19149d543e9847e0fa2390c0cf24160fa2379c68110521e2caa246b582be5b52270c64912a10f1e2da854c870b022c047857e82731b8c7e3408d8746389a021c13909c202342f6804300360e1441f913d057605948e3854d0d1a100c1e3873e870b4e8435686b102ca006c37993530dca0e1436a4599874a389a270c4e1027219949d0916b278a435435d883b0f3e1fa429386850b3208ba09cc08d0d6a04e4021881d0812106c390473f82ca1534b3f91128e434e048a28a3e8d6b023440e841b0812010c9c088ed27f63d3c07180e11dee0ecc7fd9112861725f4185467b81de223a2d7c6430c822bf22d5c5ab090e470209cc043092604e22ccc3970562438a143c13b143504e609c808d00861ac41439611270217b400d86e50daa16649fd835321a10a1eb0893810bda059400d86af13d2434c86841398b5e4e0404680430272195420d840911ee58440b28f4f1e2a338c0c14139850e16bc0468043274241949c086af02ca04e434693071d3258c443a863882731ac435793fb0d1e142409c86991a925594a928e3c82731a4435d883b108a20f43f487b50de2149c6eb8d732ace502c09c821713bd0a1e2d793810bda02340218e970caa118420d840911da58440b2888d292a444c47b8f15030642140fe828719c64ffa2d7d381103a106c021840911da17b423093fb0b5e52521c5c2890715195623685ec8b9705440c545c9871a090c3904229abde3c52022c24302ca08a402281888a630d4c4744525945600cc346843f0a9d0ace1c685428453090c107c165030902360219381011a026e2078d34811b17b4021808d013649fc107409b8d6202342f68043013611b4107c2350a61026e2f69577211a18cc1c682290565023604d93810bda010c046965f24fe083c332841b081223b4292859907ba))) (q (ReplayFast.packedGroup 6 0x3d72604c453066a3d5c07384ed091e36940808f4506023022063c0c712eb369408089751e8930ce02c87e10fba1c1c0aa800300dd25d619a8f570cc619ac7af8f5d0bfe405a063c3351eae3d6c25b845301ce02044ba8e5d00b607d40634975866a3d5c06880cf019225d477097af1e8a198c604c66b1ebe1dac7ae4ac98ed63d7a4a6ccff006e3d1419a8f57096e114c067848f0cf6478416182c7129a50da4bacf5b03de020419a8f57096e114c0738975018f1f3406387dd0abe13b4246848f159125d61058453066a016467f807b0bb625d2229c3351eae3d6422a844708a633fc7a98f5d020e1dac7a28bd38cc63d7a5c5ce1b16df175c7aa4b31820e2b8e3358f44959341547aa4a4d866a281e3318f569133198c7a243758c6a3d0c2f592bd1e2d0cd6087810302123d146d28cff066a5efc6ae88991e2d0cd619a8f5f021233fc1ba89371eb126f69ac8e9e926f11642278f5d0ed63d4a1bac3351ebe040c0868ee1126e07bc0f581ed1eb63d4474f8e5d06ea4a0a49bc7050e22042467f810d1dc2040c6d2810f1e8a033c49b8e1b0372350488a8cc31e2e0b0c4a6d3471e85175e0d881b51d3e047c2eb4937929a24da4dbd181058e265631a8f42929b1c1438883351ebe042467f810d1dc2040c6d2810f1e8a033431a8f43198606c40da8e9f1b1e069a49bcf552e5e3d4c22f8f552e5e3d4c19a8f5f126e00bc0908123129924de3848755066a3d7c0848cff021a3b840818da5021e3d1406689b7126e16e48b691a51d3e06c44ca49b78ed6487a49bc109021a3d647708189155614fc2de8f5a901b5b043c3c6351ea91c2e8ff8cfe898757bc4b94335821e3d14180810919fe01640818da5006e02040868ee101ce20347a984c31eb2113cb9987030e0a1c2c3dc87cd0e221e1c0f781eb03da3d6c74f8e5d126e3c5c89d82cf041a50dc19a4937821204340c581250192150429c842b07de25ca44cc5eb243d205e4718e1a901b117c06883f920fa043c7a28301021233fc0818da5006e02040868ee1101a14fc72e8817097e3d5424f904b0b5213f240bc1ed07f2039c0648e5102ba50dc089853d1a9120360848cff021a3b847ac810f1e8a0c0402c81031b4a020407380cd1eb616f426281ef21fe031c0d881b50abe40b474f46ed8d461924aa34593890a39ba2a1c1e5056252c21ecd6790c6255da188c3a505f20bc40518ae285a30ae415e9303084221a2166c6a918a25622115c3a5045626744db811f05a108ae16682d12bde0b241158597074a1b5435386e485a3103421093811de2281c01942cd881a0e942cb822b0daa0b2416686e484574e042cb83a50daa0b2405285d504764fb415d822a859b0e942cb80a503ca4e04166812d02564a1a166c2c91de239d2164d381059210849c083a5059a26744db811f0bd6101c15e9086859b165c1ec85eb102d0b2611a8310843f597c69f4135826a30220ebc6950c82046c8f286cd226e082c2a140d581aa04c48a987890f1644dc3d686ed247103562cb80a5074a26740f2820b01a904d65c581d718660b2418f82cd229a50a43c9878b21360ac43d6813518ee2264631858f043e4fa440642cd8592075c61982cd2472164c168880d86562cc22c9c7a70f3e1eb409a8c770f42426c8a9821f0b1a2dba168c2cd24720b2489b8261063e1a5440b811b18c50b3613082c9063e0ac41628b31059a0e9417842c983ae30cc1dd87b505910b360eb8c33149a087c76486d329d20b2634a81d718660eec5b387ad04c21e2c3cf915324720ac436682cd16620b24203821f0b262dba09ac1d718661a541dd90b9149a1b3409a942905a22cc41d2880d05931904631413583ae30cc1dd831f05620b2459883a505e204d40eb8c3317161a543c487930f1644dc3d6923907760ac436682c904762cc244ccb8b0d2a4c4a10fc1d718662e2c526889922a613dc3c48217226e087c63b489982624bf45b7480d877a0eec105831f136e205c0c692f08e8f1a4ca7245438f2627a210fd151031a0654af98c7483af30242a181d717a61a8410f823da1be1b3432387a71d1218e210fc21f149a08f41d081d717a61904631851718ea27ac7148c76843f2e2c10f90b718dd087e11e874718ea075c5e986a10d2a26f44068c630c8256fc86f859b0c8e56bc10f96451de12036242960f28ea2074266474783ae2f4c3a38c772d2e21743cf87fd20461feca1e4747abbe08f2272c6a12a5d08f611e8a4d1662075c5e984e518c6024c5c58ac901b7190c194953b04ca036a272c41d09c9150e34a8b8a89cb2e2c11e8b6f1662190c0eb957d17a508f60118b3117161a5411e8c630c8a075c5e986f1213654ec56442dd91325a5a11ecb310c862e2c34a8c7703ae2f4c350952f226231d42cd84852c2d075e11e86cf1812075c5c5834b0d2a08d41d18ac909ca0b745988543031a44e41cc82610f4e205cafc8c628a8707840f18131014a203463142dd86960994aa283290c860b72272d65f047a0f441c68542847b075c1c6823507460fb46048b8b047a31dc18f869509ca104c631864109ce4eacb5b932289cb2b2463b8c4f0c6613a43138fd109ca411c27e423d83ae0e3411e41d78e8e318c3208c0917160d2c8578b6f082e075a3a3cc09171626f420e840d18de2dbc49b874718e933261588cc90ad541fe13282d49d1b) (q (ReplayFast.packedGroup 6 0x3d6c3df855f099616dc83c820306eb480474f43359eb212ac24f8da51eaa05e417eccff0583113c11cc3f1097651b48ff422182f23b820abc48f20b103b632f8f5e81870b0c33d4099897212dc7af89131eb500ee24784ec801b055c6d280fd19fe01640808f4500763d6c04c8ee103de0cd47ab85bf018612dc006845301ce03341108f4301da0b9ca1b8ebf0e061c243aa92f504463a7c192870e844301640f785bf096e48ac29587550e0e088c1978ebe81db003406780ec82af00ec7ad80991dc207bc19a8f570b7e12dc22980e702ae13b43f18755043a088470d80991dc2030c06681b1036a0bf2110c3351eae00ec7ad80991dc216fc25b845301ce00f40dc81572b92025a0abc0c3066a3d5c068848d091e50647aa4099801a034406680cf1156042c6d28f4501320b0c1638f4301db0974160409981da1c4c06680cf01a222ac6d2810519fe00dc06183351eae039c4a080991eaa1234a0c40ed819a033c06888ab1b4a04144ba8cfe818f17ac67e40c38abe030c0638e9f01da36940db8e1b00a600342af80c3018e3a7c0768da5036e386c090803b1cf2485a076c03b001a157c0638e791d3e030c0d880ff1dc206cc70d812125bd031e06181b1001a033467540c381da36940618ee102163d140828cff08a6031c42640c3866a3d5c01d8f5b096e039c06140ed866a3d5c01d8f5b096e039c07f8ee1018716fc0f785a70f521d5c10e40c1a4a63a7a01dc3351eae00ec06184b9096a12cc7af8f531eaa1dac29f8f5d1eb23974060833516623d5a060cf5d066a3d5c06880cf0192030477088c515c5030667f83351eae170406087030e121cbc3aa81572402469408988851d3d030667f845323fe3afc6d2810119f900ee7ac8f5100760034345868d01920124060854b07f223b487540c18182003201dcf51001a33fc01d8e5d01830ddc875403b866a3d5c01d8ee10b82114c0738c8b03da030439c873320f21f943a9870909da088c8978ebe818300ec77081ed08a60cd47ab80e7232e055c1b18005075e0ee400a403b801a114c06880cd019e22ac6d291ff0e061cbc01d8e5d24023a7c9608239296d00ee0068377047e576200ac5c12e21003619a8f57002a003401d8f50801b12d40068f52807703b46d2804f1eb2030467f80ff1dc20cd47ab85c102023d1400a845301ce00ecb99870d0cc619ac3f28f5f1eba13b491f848d07fa5daa01dc0ed1b4a03fc77080c119fe005419a8f570192001401c803b1c363c5c1108f5f06ea3d4c6a68e5d0a8214e474c437581da369407f8ee10202030467f801508a6039c29f876b1cba33f48f6422181da369419a8f5702022262076c2210192034400a80cf01da3b844628f45018233fc2299181018f0b3c78b85eb018d09b62598f54844303240688015019e03b477088c51e8a0cd47ab8bd3091a005419a8f57091e3d5466c84032eb203b47708f5107a642b2076c0c119fe00dc7ac801508a60cd47ab85c12e661c14384870d0e221d543f2916d1d3e03b4246848f04d903b622983351eae039c06688e3012e13b470d84b316dd03060768f53020e3d1400a83351eae03441fc84631d2e0302076c0fd1b4a02040828ee1020e3d147ac8015066a3d5c07380ed091a123c7aa83fb080633647e3855f1d3e06d40f582210336046434785411cb9088625a805f0b821d0439d91bb0e9e0c9411040ed866a3d5c25a81051dc23d6400a84531c8e1f843ef91250f9e1c4490d80fd1b4a041477088e31c36039c066809701da06c40da855f05fb219c74f42b59d3e09b67548f5481db039c06688e3012e483c5c54015866a3d5c7ad80150b763d62063c3351eae03063358f5c802b3d6c0608f53018e36941ba8ee1020a042c00a894d1ea900563b2810b1e8a041467f83351eae12dc22986351e86005440b8774802b0b1c17e805f056a4af412380151e2e24b413680ed03e607d474f81251cb90dd63b2808100be0cd47ab84b708a6039c0f7878702aa449c38e87dd12ea44a42768cff091e041c7aa8f450cd60dd47ae47878eca0cd47ab84b708a6202c67f81071e8a0bf47a187870fc24494406478788a60cd47ab80e709da123c3c3480b83de0cd47ab84b708a6039c06889750fc2202c276848d091e3d548a3941892eb114c40bc70723fd1d967af8a4d1e8a041c085805f0c9e33fc7708081066a3d5c22981550e0647fa063c0c11ea63d6c0638f5b1eaa0fc407f8ee103de04047a2805f066a3d5c25b845301ce1d947a1826d0a551d967aa810101fa0cd47ab8765102e0b9c737481799fe50dc5098f168ecb0fc419a8f57096e114ca3640c781fe3b840f781011e8a017c19a8f57096e039c06387070a56198c3b240c781fe3b840f781011e8a017c19a8f57096e039c3318f5f0c6a3d0c2958817224a031a40bc0ff1dc203f467f84530e170024b9940c788a60cd47ab84b7085503064ba8f5b018e1c2c7aa80c119fe041c7a2830105fa1d964ca8f5e81831c2c7aa80c1066a3d5c25b845301ce1d94381870d100e1f94a48476588a647fa385c3351eae12dc2298c090fc21f7c38387110eca3d1408081070e1636923b2c453066a3d5c18082fd1ebe3d0c3b28da5091e396c78b82550ed601545648cff020a313c40b8ee0989f034406483f908c600cc83e95ee9593487c726476588a603f467f8ac90eca) (ReplayFast.packedGroup 6 0x3a7c0e682fd1dc2070c67f80151eb2022c0d8800d006e10ac7a9844f23fe1c1438487110eaa5af47ad8f510996251c3eb84539e86330c7a2442b88be4d2a01bc03701d2123404b90530e2a3d6c3aa96bc87a70bf477081c319fe00dc0748091002a16440d885b9001a06348b681e30ea61d4436887070e2247fc04b8445091a3da42c885e285fb08dc00a42e99eae33fc110c4551eb1070e11082e91eae00540e1800d1eb206c42dc820b0bb60bf47a98447096a0dde19a816f1cb90cd60f68d4b02aa1d3a17ec4630a7e0bf2174c00d08d605bc0bc82fc838703ac11b8ee0837747fc0749256829b1d3c190822280770bec0724015802a06ec222846b08be33fc7a9803b1cba05347aa82392d8236943df91b120f2072c1ba414d99fe3d4c7ac8787066900ee00a800d0076127c1e9403b8376005422f8f5308d633fc2228f550076070c0e5814c80773d540dd801508be3d4c2358cff088a00ec0e1d1b1029b08e46d2403b801a06ec00a938102da3b8474f81eb08be3d4c7aa84bb08d633fc0788f59088a06c401d8f5b0996081c07282fb0e3d00ee3b296bc802b3d5c7ac803b0b823b840b68e5d1eae3d6401d85c11dc200547ad81bb088a05347a981c308da33fc2a087bd0abe41e49008e9f0aee3d541748239091a0dda0e1ce5d1eb205340dd8f57007617048768ee0829b3d5c01d8f590b823b8426f845280773d5c0dd803b02da39740a684b509663d4c7aa8461011e3d7404c8ae2829b00ec029814d08a63d4c21581f11d3e070c91e45d7891e3692229c0151eb607f47ab81bb001a118c26a8cff270203d407282fb2d4e49ec74f442b9eb23d5c0dd844500020554381842b1d2233fa215c17900773d647ab81bb088a3b8407c803b08c611b40b78f531eba397425a820503da0bec0aa874f291e19ac1dc8427997a3d120aac7b90e5e10ac009913e80773d5c77080f9002a3d6c0dd844519fe05542138da523fe0ad40c4870d040e1f942eb8f55096600ea213c0f9001a02a424684a71eaa12cc27687e10fbe1c1c3e7973307fb002423b415599fe3d5c77080151eb63d640dd844503620ad46d281cb1d3e07ac91687530e6605541fe42b581f200dc8ff87050e121c443aa8097266245b424682b482ab06c467f80151eb63d647ab81cb1d3e07ac91687550a7e1ef47a940159eb23d5c0dd80150362055472e816f19fe109c1a18ee0884f05543d443438b7611140f796bd23721d4c3aa87f50f7a15747a986250b4d055600a81b11eae12dc7ac85bb037611140fa815519fe0d0c3978453227e3b84002897882ab054c2cd8155037500567ab84b71eb216ec2cd81bb002a3b840b68e5d08a60d0c0aa8cfe868711141a184271ea6169e2308f5c88a707d439788072402169c74f855f10ad109e07a85bb0e061fc403a86250ab90d0e07a81f50002387478f401583760054105859b03120556231854c802b07bc7ab80f9096e3d642dd81bb088a00340b78cff00b2109c276848d1d8e3694040803723fe005438183b906860552213c1ef01f21f843f18c330e0e1d548ff8075078a3b7c6d283211e2e44b47a24403a2c633b21a1c2fb064a0d0c7a241bb884e3d4c7ac867b19fe1dd4246845320f21e1c7ab870b1dc205340dd84028f5305b472e470b896a113c72387e1224a1c1c385842a8f0f12ac24f8da505823d523bac4271ea6113c0a6800d2d420fec7aa82c12d8236943df88551d8e072c3aa8ee103623a7cb5e81eb1eb648b427f8f568ecb443cb6044538e12113c3de91ff1eae12ac6d24427829a109c78a8121104a4192213c14d00a60fe421285971b2a05140a6805307f21094006803300fa08ac21385ed0ed63d7c12384530933003419f830d1ea1114e78b848d1e8a50dc6668da50956281a213cf5907f200342f58f5d2eb633fc22c842719fa2a9c555855321062aba213c33f01c60c3c8b442fdaeb606220ddc11f03863c520a6c1310a460bf47ab8f59082e114c72e852b0eca33fc07a8427029a06245b48a2d041615643f887f70e5e1c2490091ff078a49440dd4427884e3d4c1fc853305fa3d5c3b28cff01ea3d6420b84531cba14ac2e085bb1dc23d6c24c8e9f240241e438491ff078a369478b80890a7a36e23b2c4170cf7003449e452b801a115449e8cfe88a705bc67f8f5905fa3d5c22a80f5084e3d4c20b85230a7e3d6c2dd855902da05943fa87f716d23b845d887530e1207bc75f83c50d123b7a213cf5905fa3d5c229852b0a223d6417e8f57088e109c20b8e5d0a9a152c2cd86af0a8233fc0bc8ee10b822da45d8834906cd15063de8d4d20f23b8490088571d3d14ae7ac82fd1eae12d4213800d272e14ac72e854d0b6a16cc07282fb040a3b840bc8cff01ea5a9c74f849983861262295cf5905fa3d5c229c4530b8205b477044539eb20bf47ab84470a4615640b787f70f7a33fa201ce9f02da0ff69008e5c866b00341e942fd85fa003419a83d3898e140a19ac33508d633fc22282fd001a3dc47a98f590a463d541e98f5b0996140a1e9c3f112fe0b04770837790aa369219ac4fd05fb003417e8f5309924ef217ecf590956127c6d28f55066a05bc17e4335893e3d542558da5066a3b847ac848d0a4639741bb844d1eba39740068147029a06248eb927f1e2e3d1472d87130e6648044de8f5086ef0fc44bf96c105d2)))) (q (q (ReplayFast.packedGroup 6 0x10c431f812308da3d7433585f1061e3d121bac44704623d4a1a1cf591eae005470d803d001a3d54247834319fe0dd4222975a86eb005470d803d1eae3d647aa848f068633fc00692952ef63d4a1a1c4550375076604780151c3600f48ff81bb091a41547e3855f03e63a7a0c5ccff1e2e3d14a1b95da818b003400a83d31eae0dd47ac84a71d8e06c406281d90b165d6477095e11eb60d0c31c8cff231a1952062c00d002a0dd425383fb011e3b1c9b783fd03164154af0854d0f6e0584062418b802a1464ad7857d1de2071432a818a87fb0034253936f07f63b1c04780151f8e3364392894f057608d411d43d386ea129c263904b08d217b428189ad1ddd0ad600a8e1b037216fc15a4375894e3b1c73e92cc82474b346d283fb1ea6005470d8049084a12347ac812302e63b8447187771c8d048e0478015001a15340c284d11ea2234c0914335888e3d62118c445001a0cd4bad8230866b11141fd800d066a41542b8837522be3d5a1bac4db088a005417492fd0092109219ac445001a127cbad82e88507020400a8e1b001a04540fa90fb18f20bec39889350e22238c770423199fe08c42228283093e0ba2141d2a907f6003482a95f31cf23dc42128f5700aa5bf40218cfa846311140068f5908aa3d5c825849f0aee57cc27f41f3802a386c0db81170e061c1439d87110336005470d81b7001a07cc7ad8f5109a2234c45e8452840306c40dc81d3a36236920e1c7510e7a031c0cd4157802a386c0d98f5902ae33fc0cec3fb009211ac6ee4157802a386c0f5922d1eae0544b5e8f5b0a7e412c7a9855f089e494a0a8c20b002a061208fc4c70b72023c006811f1dc224d47a883130247067431c411f8102130402f80151c3600340f780eb037243fc10e82fb0ea624bc39981ff18f2397208cc0151c3616e40db80151c36045c2608809018f157c8254099891a123c212804f1b4900de9c0800d0cd6197c7a282831ebd005601b8015001a02643ff858f0b0a36940638f530246047c7aa904b2eb257847ab8f5b0bb6375c7af80ef10ae05b474f89ef1cba222408c864b1139048e0638f531eb2111c22783771ead031e04c8533006e031c78a411f806e003404c87ff1b4a00542c285b90976047c67f816f1cba05e477080eb066a06d474f886704023d4208fc037001a02643ff8da501530b047ac409981523d5c04c8f531eb2413467f844f01523d5c8268cff006e46c46d2805323fe1c0c384872f0fee048c2918151023a047c1ba8e5c82473d649868014815302647a98f59006e003425a844702461f843ee870703863d540548da523fe33fc0b781791cba3b840f681548153129c054412381323d4c0ab81d31eb2111c25a84db002a16e41188cff01ea048c2768da5091a47fcb50870908e21fdc2f583c580861572118c0991ea63d6422384b509b600542dc816f02f239747088ee1040a07b407c82fb02aa1d3ca478325084d074e7ac8447096a00dc00683fb1eaa070c3f081d319fe5d6c0bc84051dc23b1c2eb8e4683a700542dc80f50246175c27641c39eb2111c9c341579ea63d6422384b5006e00542dc800d03860fec2058f551d8e369407781568387148c7a98f59088e12d426d80150b7215643f887f50f721f84b608f5503a616a40e141d3a992176a0e1c4d12dc2506c2468da501de13b204ccf59006e00542dc80c7013233fc23181791e2a05bc2918e5d03863d5c2ed852b0ab21fc470c85a90e5e219c1ba41c3813233fc0b780c7006e3c5400a81c31b4a05e477083a910b2258c8294099818e00dc04c8f571e2a107422f84c9001a140204cc1c31b4a031c1fc8037002a0264246848f1eaa023c267905503a63d7c32f8f5d08c23eca0e9c4db001a1dac7ae866b1e8a0c3c0728231232902667ac845523fe1c343f287090eaa03a401b80150b7213b425b84b909663d6c7af8f552202023c4db8e9f1e8a45b404c8ee083873d6401b800d015246c4253848d1eae3d5425981c319fe03d422a81230fc21f7c38387cf07fa01ba0e1c053001a5e42063c037002a16e40068113023a047c72e8e9f00b6020c0f880c71b4a02a48d88f5700ea44fc39c87e502465d6c67f4123806e46c47ab800d01523d6400a85b901ea11541364075894e3d54259844508c6118467f8f5d01ea09b43f087dd0e0e1f3403a82fb080656d2063c11d1cba047c74f83f9018e1114231850719fd031e08e8e5d023e3a7c0f881230242044c7ac80150b7244fc39990790ea61c248b68ee102f233fc8ff845508b23d5c7ae84c90c0500de01b8da503a63b840e58e9f03d606c400a800d018e12ac21581c306ef413467f41c39ea616e4078821d0ea61d5438381c31e2e0f1417ec44f1eb1070e8f584ab2eda0b9c4d68f451e86375c91540c7806e36940e98ee103963a7c0f58083036200542dc8f5701f208743a987570e0e1f940638f5300be12d487f81c319fe3bf475f83c504da0c8c78b83451e89070e7ab80c71ea612d401b8da503a63b8400a85b9036203e47ac844706ed031e00680c72ef633fa063c0371b4a074c77081cb1d3e07ac00a85b903623d5c07c821d0eae1f943a9870700d2070c75f83c51e2e09b41a280c684db1234253826d09d9070e1108f56806f00540d885b9038633fc17e8ee1006e3d5c11082b581d247fc15a87091eb61d544d2403787a6) (q (ReplayFast.packedGroup 6 0x1b47aa8011097a07bc04380151c364a0ca208e5c811300ec0098da500ea0224008859b001a0bec04a8e5d014e02d40558f5f0602025c7a240b580763d5c7a9833500da3d541f89125007607247ab40aba40a1dac26b86ab01ca14ec347816b02ce17b412b8356814f00ec0098da5009e02240088f570b7e03e40f7859b00da005470d800d0ea6087411181b103660c9405387ff1d3e3d1417182ed024a5224112942b0af5025617d803b00223d5c2df80f903de003404a8f4501561ccc3a990f8815700546708e1a812f0bec01d80131b4a013c00683051ea23d0c9ad82e3095a499c1a04095802a386c08a801100763d5c2df80f903de0c9411187530e66173a03ac0951ea6111401d80131b4a00447ab85bf03de01b47aa8087002a386c006846319fe016408f8075012d0256222803b002636940088f570b7e03e40f7806d1eaa00341f88f5903921efc89287550fc20254916409783623b1a01dc01103de005470d80ab00763974670873320f21d4c384809705f602d410d83b9209a33fc0ab856e812f004401d8e5d002a386c08a8151088a01b47aa84bd03de021c87d815d01e23d14bae8cfe807702ac8268cff030e3a7c04581ff1eb203c402c806d1eaa004425e81ef010e00342de8097007641ca0c3ccff01e2005470d8059015601b47aa8011097a07bc04385630fde47c43a0873b23761d3c17d821b0772055e19092611e8905467ac80ab002207bc00a8e1b0b7a0ddc08fc0392e6645048d240ab802a080470d40119eb601b47aa801109763d4c29f8150802300447a84095836209b4763401181560ddc7ad8209001a02ac26588c31e863d640368f55010e005470d80f10022113c49b8f531ebe14fc18296371cb9004607880151c3600e47ad8209001a02ac26588c31e865ccc3828711002236940dc809519860b0c7a2830d24e5004638287290e061dc438380f1002a386c01c80590412003426588c31e8602248f591b110ea30fc3eb82c303623d7c17d8f451a323eec15b92bd002207ac90c40ab9eb23d6c00a8e1b001a3d5c00980f90b82369404488751ebe047c67f803908aa5ccc381870d0cc6013c3b887e51e8a09b4055935b068a0b0c7a18f170496346208fcf57001a3d6c0098da5011221d47af865f1eba11b400990011b49004e00a8e1b0372004a077d07919c103b69c0800d0cd6197c7a28c3d1ebd031e7a88f5d1eae0c6c07640c58a7e061a060c17319fd01b603680c51b4901b600a8e1b00da3b840dc80c100263d6c06382951d3d031e0368ee1002a386c0dc8013022e07ac0e1815680db3d6404780151c3603bc67f818b1ea6113c8ff806d1d3e06dc0f980c7002501b6077847300da3d6c2bb904b08e603bc0368f5b0aee33fc7ac818b1ea6113c26880e91eae004c0d8884720ee047c72e418b88e603bc0368f5b19fe00540c58e9f033a004c0d88847030d06762e88dda83170ffc00a8e1b036e08c40ec40ef823203ba091c3ff099e41f4091910126a606a2091d2a9011e00b400e812b14550466006977a81df3d6400a8f53033a3d5c2238f531eb2005470d8f57002603bc0d881b71d3e05cc72e811f02463d6c2dd8118824715dc2689076823f005470d85b902323d6c2bb81aa8233045425a81f51c3a22743ee87f109da08cc2ae40c188e601b400a8e1b03720674009406d99fe03a47ac8f55002a386c67f803900da3d5c22a806f0e0603043dc8f55099e134c7a98f5f0c925e02060cf5900da3d5c2dd8cff08aa12dc00a8e1b007201bc38687e509da1234381872f2d8a397438487f7011e016400694190abe4c6406080e505f61c3c74f8125018655dc49683c4818733fc7ac8f5708aa005470d803900de1c0c39796c51cba03043dc84b701863d4c2388617039210c41fa85f8818700dc2d340c1802a386c0fc81ff01823b82036c00d098e01b424f850280db127c00a8e1b19fe00e4061806d0e061cbcb628e5d19fe023c00a8e1b0072003423d915f1eba117c7a98e4f1ebe474c7a840c3801a11ec8af8cfd19da117c1a28f531b4a047c08c8e9e812f005470d8039098e13247aa93391ea50246b97806e8027004c02a809119fe025c7a280c319fa38ec161818a818717ac009409781220ba404881fb058633fc00a8e1b012e045c74f8f57007a06ec246848f1eaa0fec7e38f5b056a3b841e78f508123004c02a80151c36025c08a8e5d022e3a7c0ff8f57007a00348eb8f5d00fa05cc2228ee11eb2170432f866b1ebe3d1483d830f1eaa030c19f40138122003478b801305860b2c167934d1e89004e7ab80ef002a386c01e80950e2644941638f5d0246012404b81171d3e022c08a8e5d0026003403e8173088a118c7708f591ea617048e184b5085a07bc2f88f5110ea3d6a163c123001a4172091c12303f733fc174884c812f3d5c7ac834306ea025c67f884d0586048c02a84991e8a062e163918b1e85048e1618091001a062c9a682ca812f0034bbd8f571eb20d0c1ba80151c3600f404b848d02460504393872d0e761fe40fd8f5b0b7615620fdc3fb002a386c7e38cd91d3e157c8f88ee103f63d42091cf5706860fec04b848d0092148c212846d1eba197c3358f5f1e8a57841e3907a812f3d5c7a984b51eb20d0c1ba80ef002a386c01e800d012e1c4c38c91250e561f940a084ed1c8e148c2dd8ee11eb6) (ReplayFast.packedGroup 6 0x17c2cd86470d3201b42248a57051609e43af406da65e450a02fc54d0b36191c997813521921a7c8a1404f802200ec46c8277082e0034204932f00f6104c778936f08c611ac729804f219204d412a8647016e1a7cb2f83e302e615342cd9142809f095432380b701c6597c1f283e31c2205cc2a6859b1f46336c7bf8618802309dc323807b0826102401d8ef126de236412a8247082e118c2358e53008e098400695572bc2134c1e3851911ee485483883950d2e017c03686d10da6013c2cd85a91f7a004466d8fa28023004409a404f867a15342ec816f02e601d4037813510fa013a03ace31268a37447c08f9712321c5a037ccdb1f7901b61ca846309a6485419e864708d63ef4036854d02de05cc2b285db034e223c70693dd13a63bca036c5a92eb24742027c5f51f2100ee00682771ca6104c20b803b08c600bc0b0854d2db228047e397590d161344a0c95f30e6e093c37283b51ac500ee20b841304ee394c01d4029805200b427d403b88c600a40b0807b0a9a00ec0a28d630036280426894190b6a0cdc07282bb1a7d00ee23181612db21a2c2a6851d005e04bc7e38a0080233c647df400d8d4e0034008803782c25b62008c011129235ba008c00d0d4e394c008854d0a9614642098cd9140100468418177001a5b9c3538011082611c426585030192371c46c8539002b41c42f64011801a11c472996e70826212426694570a32412c31b400da0de1b3c353800d00224d4c96785190af6441c09290711259004e6838d171a85004621e843b08263d3a006c43708761a9cb73853f0a6e17b400685b701a6130c0fe846303050036231906f0d9e14dcb4a85b50d4e10f484183912d9617b429e853f0da2105c37096e70d621114209841b11b209cc34781132bde04ac161930b03061604239801103ca0f6c6808bd7001900468cf918d047500360f2824507b6039c80b800d002234b469786611a2100467739181109a1c2470787f725ce1572006cd6b1afa328c0f8920c800300040448f5a80030004006845f1eae01b47aa8013091e3694027848d00223b8469c8e9f00be33fc07a85630185004e02f8cff001a111400a8e1b0072000422f8f5701ea01bc38687e500da3d5425984611eba3d640088ee109da16ec7ad81fd01d9003603a803b001a3d5c0368f55000200dc3b58f5f097e0fe402f8cff1eb211540448f5b0b7630dc00990b70131022602f8001002a031203ac05f19fe00347ab80f500da3d5400080370ed63d7c25f80151c3600e42468f5908aa01bc38687e509da16ec0628f5a807700ec006806d20d600542dc800d1eae01b47aa8001006e1dac7af84bf00223b8470d8075036234dc0e285d31d3e3eac7ad40758b72017c67f8221002500ee01d800107f211047b1403b800200dc036925f24fa44f2006c001001a1324280800d000202246d284c900da3d5401b876b1ebe12fc0088ee1002a386c24684a90076397429f853b1eb615ec28285b90baa01d474f81c7291101d608b81b71f4900ee006800101123694264806d1eaa00dc3b58f5f097e01d401d8f5a80eb017c67f80e9002a386c01c81f5050631e474f8731036e5c8201bc05f19fe00040068f5d006e3d5c03a8e5d0112369404884591eb1024600a8e1b022a4e0402f8cff00da00348ff87030e5e44fc0fa8f511eb621d431b408989564d2a03ac001209e3d449c0800d23a6577201bcf5d0002004477080751cba07e401b407580be33fc7ae8457002a386c01c80f500de1c0c39784db00020044770800d18f248040fa8e9f1eb61354063893480bf0464000c0111dc200040b98f5319fe0bf400a8e1b00ea017c0368f551ea6004477082392d8236943e1870d2c7603cc9088f4480eb01d40088ee1000205cc77e407580223b847ab800100ea03d4060407580da3d547a996c10f861c340088ee10002005470d963b0181017e0008f5300223b840368f55002a386c02f8f5702e633fc77e803901ea024202fc0111dc200040368f551ea605cc67f8f590582074a009c0111dc201b47aa80151c3600e407a806f0e1a1f94276848d091e467c6d240019ea601b47aa83f10976000403a806d1eaa3d4c72e800101125b0422283f10976004c00a8e1b022a017c043800d2e6e48041b18e9f1ea246fc78b804108ee1f44375824b22963d0a044c06d1eaa0fc425d87ba802739747a9806d1eaa005470d8cff0072022400996c08113005470d80011cba04540368f551ea60fc425d84451dfa00ec7ad85cf00eb13ac398403b8022418c77040138f7e1f0c83c870d0ed231e2000ce5d00023d5c2468f5300223b8400680131b4a00ec67f846b0a9a174427f403b80da02a47aa40139cba00047ab806d1eaa3d4c25d80111dc2005470d91b1038a3a7c0f880131e8a413467f803901e63d64227806f02aa1c0a009d2112361000624680151c3604540368f551ea60fc402f80111dc2021c006848f1b4a013c8cf936f1a7206c474f81f1002603ec7a282e305da3d647a18f170002092c914401383e2005470d81151ea60044770806d1eaa004c39887330e7a3ac40cd82fb0ac63d6c0fe88ab09b23d7c18083051e8a0b8c7a1401383e2005463c8e1a802300ec0098da500ea004402c8eaa8023004401d8f570b7e03e40368f55097a07bc04380151c36022487f81b103663a7c01d8f5701f2))) (q (ReplayFast.packedGroup 6 0x20643d681d3026204ec5d681d927722ed20ecc6cb0df22e7433e8bb083a72eac32086950de2426ca81836083931a5481b826528a5071e2f682611c922e3a0e1c15f22b1062e1a494a9218a546c84884c503de32ba0c3c1c31712061c59f8a710c4a33cc41d879f025e0f8459f4187971201840c3818b170d061e0af81ab00c217bc34d818683873ffc0d541bb832a4cfc1cd41ab837601b434981ab16e619045ae96a514e106ee0d58b730c822d7420b8b6914e20cbc725837d106106ae53881ab0c4e104c5b441ab96ba06ac59f86a114e20cbc86195470f5a191c3cf86391d1204ba0d5c90903562e240dd82cd170106ee09781c30c8e071c5ae806114e20cbcaa3868103760e620e3c1c716b9070e5ae863928ea04bc1588b810386071e3cf87ad218629c20e1c061073606ee0ca822b13e906ae7468b5c82d71a8c3248b1480c306ac5ae8061170e19247e080c080c306ac5ae8ad700c2105c03686931d1501865b4816b15ae06ac5ae832b00c22e2431586a5121229c42f6833d253256a464682752bba191c67a41ab80c23ffc5c441a98d6e20ec42087790df6067680e836d24dd066e130809880c32b5c348806113ea066c5b9804304c206720cdcad70d62104c20e91ef0335018656b806116e6104c797819baab23b12030c699091a06a431c864703362da479780608337123402180550bd62b5c322819a835331ec021419d85b61fec1ea419b94e209cc12993e11c862e1a0c5c6b5121219045b98421081a23b4b088f751de236a20c3c6b710761e7c98a812f121219045b980a70592108428b826f13ea2e047c68195068e23b41ce82b11eed05ae3138a7082d31b343d3940907320e6c2d182511ac9059e34a864310a1055e0f48a9682a31034147414595262f741978b4f02ce2e5c0a88c07028a055a097c12f02d20034603416982ce05ac5a7416782ce301c6a2812e82cf057c0b387c117e1059e209812f82d201b45f38167025e301cb1a8623169e02b450b919b0c82190c5f8822b15e905ae0a88a92825f04bc57a864315260ca40c5816702d201b43498e92825f05ac3158907025d05ae0b5819d15260cbc1dc8c050316059c0b4806d17ce066c0d48f23106e37e479884e317e208ac50b8b4f02763854bae925f0b9a061a0d4c5eb033b2a4c1978c050316059c841819b87222d3c5cb901b29f1062e0c58be682cf2f9c0b3818b8c4e2a4a0b3cb4f02ce09840c58c051526099457a96fd0456010c603418b969e059c549816900da1a4c5f3826515ea08ac5f884e30303190488d416784c2285c0c08c0702d25bf47ff8a9302ce22bc1c8816517fd061e0368f152bde4e6c35493c0830305a40369635274202b45a74169830205a4603418182d62d3c34a8be7083a2fc4320881910522a4c0b9c32f1c9505ae7ff8bdc82d305a45cb841d008609845f38b4f06a25cd20b4c9450135059e5cb8bdd028a0cbc0abc6ed180905465cb8cf3108a1ed40a890c317b905463588151180a2e5c679883b0fd21e2ca9d8af51bfe1f54312815702bb3a846aa415797ce01b4b1a8529142e08d41648bf10c82138c29682ff093a04c45dd4151980e18845cb85ef1d42029a0a2cb9717ba18ac19785ed04c251ac5a7412f9ffe2f745cb8b4f1526540c34441298c925d0a08fc3151b450036318800c82331b3499187b509b60f0410596fe82271534b6f85ff1e8103ee76486cc81f343dc049972281eb2b6c59284910e8d03ce654836081db01542f640e99d7a3d9477c40c7978a2af45be953b164503168148b4281873ef47db844f1a35030634f9546816f163c1da40b5a1c2462c79f40ab815637842278caa8157113422c8ca481531a4c34a8b3a814f1ac417980428133104c0214045871a011204bc50b0c1102562cb83a5014a150c203407b82be01ea048c6df207101b65bd8bf900da02446118abb1c920984a2396fd18d502467ff806c80eb40847b682f080db31b455d862518da01b4021826100ea2f0cb9a8b7a80db31b403a8bc300da2c8434e89990456024451e86b7107620e43cf902f05a22fe49e68c648123104ca83407598da01d4611808982be3a3203dcdad22b221143da903e80eb2fe40368b21074231b40af89990d6a1904629842116f645647f8883904c240bc79e82d107e501b60368bf880e71a541bf406f8c861a541328e9280db190c5bd93ab04ca2aea02fc32b0652299a026c7c906b900d602f8e530bda0044006844506c604a40009381009a01ec0af8897026a17d403a806f00da36cc6508dc921de022488480330e0600d4039406d80be17b49c080111ca601ec0af800d000204d42fa806d01223472036c07b00be00040068e5302be04d42fa85ed27020d8c222806d1ef602460b480898d5e095c7c2907080f7013402f800106c600442228d2300de01d46e8806d1f010136008805f0bda4e0409486af009a0a14870827311da41c41c3853b23d611c203ac05f1ca617b49c0825502d101be0b2805f002233f42f6938102521abc1c38381050a0d4c13983cf00a20602036d2091c99017e9c0805f0bda094c1e68e2480bf224c2f64011802217b201dc5e712224052008d38100762364008804f84aa18e2008c03b11b2095413b8e5300220c6c05b40118022104c204803b1de2236420b846304ee394c1308069001a425402781770a9a) (q (ReplayFast.packedGroup 6 0x21c042809d014626344d181450c820e6c0b487a50cf24ad2051c083010e020404283fe813b05242c580a307ea02740528083010a100c7518ec305ce0b8c189967f0621100e03f8083010a13a4273897112760e6c3d388651996125c669862f14510fd68fb83ea8147052405180a5131a19042c583f500fe020c042814507361e9c4328ccb092e1224201890d10d2166c49290c51255100e0418085057a320c36643f58106021c642857f0b3650240a2414982920fd40d0809d014618dc31e82bd0e6a10e21fac149038a072c05282c30362020c0438081010a06bc1fa83ff87fa1f4c96a893b130e1e0c1cd43fd8106021489b83fd0736250a1fed0a30106021c97443f58162000c05c80bb017a020c043898d1346051432081690d26322464090f318fd05260a48ddb014602941fa8439090e095c76c43f5814a376c1f9c1af20aa1a9c494854f091603842bc414980fe028c052823b0bda0af41fd8631029210920e6d70103990f966d78df50bee377a0e6c24b0399075624b8083010202146bb85731ff618d46ba8d8b0bee17cc6bf84651b1107360ea88f511ae52ac1f281cd11f90fc6040808504450756400859b24d6020c04281d503b7237446d86a12c3107560418081010a0fc4499891b2b2222d20e6cfd50b221b7c97e81d503b607342f1904b0ae50fc67fb94070f4609943be822311710f9634983e381020214111864320750f6e3d183d58efa088a1e2c2232b96400a125cfff122a0f5444f83c511d6020c040894b1fee1e8c3d287d90e964b0c12543c587aa0f1437183a11e16268466f889f0106021c04089a9253e20143a692c312290f5601183c487a73fdc48a43cfa5ee3fda1e2cfff122a0f1444f8083010a0f3c11589932c12252a1e7c91511d60f1e46a8083010a0994a03894a878b0f1448a424b849626821e2c3cf13420f141e387d2879f020c04092c30e860f1e89b8ff712950f164da808701024b541e2424b810e092c1e2c41d13250f0681189b3218620ca1dfc5f7007d0e4e953886e8703006c85b93b1218e1074207814706ef4e047788cd500650dd62a68cb10a910dc60fe8c8686cf2d8c5a94351a31e0be21a2c031057a0d021a1c08f09050d0631c83bf0c790cfe1ad818681931b34857879306960d8454a826515f100a620d840911da10f43168b571455004621e862d082600a4204841b16ae004483a88d92afe03242814335819e4642190d5e916a10c56288854b06e21522187c4e914190c363ed822481870ca464a40278186009a182d44d274909b61368a8285ff563c52e42fd869256dca24829706cd0bee8a6812e843f18e477b9017043d0bb6274944e85d3434c01942cb82be1ada164c69d058d032e19780ca858f426c41e94f92d6e1ada160d09b29b90ade1af885a856b426c41e877306b50a5613293aa80e7190c039428f8d2a1e149d586cd063e09843d3966905e10a0e80c8f628317206442e87ad0de21e6482483bd0666062a13bc31f077509b653c8217138500a600e802884a334f47d3424f8722083a125c645093501c63298070848b1aac29242398aaa39a2119c46d1d1d08c63208494844b191470442238c864b1a10ec64308dd086618f8e54831f08640c78a7a84332a2c0f88fff152e087453486951a8e1b3c36881d71d162a9406a8a54831f2a2c0c78aab03e23ffc54b821d14d21a5445f8e8b0432295432080d51549086634a881923ca1e1486e879710ba08640c5418f83e2063c7ff8a96831f07c410e85b914d206c493590b7100229ec553859b0b520d24b579449218a2aa484f80f710ba142c6a587fd031e159a10ec22314f607c46a3822314f629a410e88c104431b3c20f421d954e087454b89c904422aac10b813b09ee2a2a111c223154e087454b89c904422aac10b81f10d4e144476083bd0b361ebc2a4879902a659245344223843a2a5c4e482211556085c1de87ad0f1614a45344221843a2a5c4e481f124d629ec534834904422a9c2948d3b0f121e2c81787ad26790886534821d152e07c49358a7b0dbe16344cb8926843b3ffc0f84201a5fa1b3c83741fb84c2010a0fcc64103d107c60ab8aaf14d2010c1308a8b229a1e24817913703e2057c53d81f38d3a408c1b686d883e33fc453441e98d223c0a0abcaaf02ae29a40f483a10456272420e8aa729e638a455541e994d22abc3488a550c8607a430b815f14f65d442f641e9a0b62aba0abc15713922abc54b81e902be29ec53487c9083a27b471041e994d22abc8ac8a9702ae27244be8a8a82af08ac54b8a55155e1a440ab81d98c8641220e4c69d28d609840e441d38c861904589822b187507269d09516838f071c0e48bab14f6190434a93b910322ed442e862b19962eca0e4ca7b039218ac5d98fff288e2e720e4c1c913fe185c5da915910761e2c3f481d304c23554a6c8bac83a727fc1b0813b083a2eb20e4ca7b0c2e08ac570832900dd071e53d81d3083a2eb40e381c904562b8432182650b8a3ca45da41c9924627fc09d81c915c217b41308b8f06c206643c48baf205e324c1688bb4838f29ec0e38b9c83a72eac53d81d313fe190434a88190f5a4ee45da81d90c3a2ecc35290c30d8a2e720eccbab0c82206441481d9211257541c984db251a2e720eccbab0c822ec427e84e7109e3f4419783931739074e5d586410d2a) (ReplayFast.packedGroup 6 0x20c0438081253e20143a692c3030d0246052809d0496020c04380810122257405c929f100a1d3496188f48123029404180870102021405d8091017a0e6c0dd87a50f3e14243a587ad038204c474290c3118d02f602986df00361b542c6893e812302ec04180870d264a7c40290a30e9a006c08d80908177027446480530dbe1584a2384968123014c0418081012202ec96188f88177014c36f86d5012216344c240b980a61b7c12580b912b1029600180b1112a029402986df013a000c4488083010e4a7c44580b98b1a0ed2058c09d0006020c04380b111224ba4052c8050f4e0292058c09d01624a9c1fe8742816302741258083010e23d44ae92e9100a1e9c7fb8932813b014c001809d0b121214353851907d6429c6ac409d8172092c0588953262219043ec809c8173020c04280b101724a9c3a19137073640bc3a487d900a601fc043808125aa24ec27782cd123502e6001886f000602c443d80a50f4e219428c80530d4e1e7c3d687a30fb21e843cc909b00fe021c04080b90d9e332c96a8497110e105424096f30d1e3dac67540b980a6000c6a3887710d653e43509111077502c6001824b010602040588881126623d47fb87a50e964b0c4ac9523263102c602980b1026e04ba058c083010a0e6c3cf87ad00a604dc86188cc814b000c0418085073621ea04ed00711e9014e125896b12960f4c3cf886111a9003e2c6970b1d0a46c482585dd0bc215ca001c0031296092c001896b122a1a5400788eb010602147fb83cf280e1e7c89b813104c21eb44c1811b1325003e001891500060f1a005c69507c5000e12581cd0006002c1c88083010e021475a8f7d29723ee2001c00b0006021c0408085075e014c00788dd1f06374c1958f9b0612461a007c0030016014c0418081010a0e6c3d1877d013a088c007409d8b36020c042839b0f4a200c3d1877d010e0fc447392e92c2e2392029c083010e24cc4b0891d22921e943d3880310ca4ba4862966512b9003e041808503b5002e005859b0006020c007809d11ba235c71983cf041604c4029400f8006237c4998083010a003a04ec09d0f5a554204ec081007702143bc8222801f23d4a0382651171002e042803b001e002c0408dbb0396071412783af1f0d014e041808511ba5864350824f11b500ee0018083010a00ec47388dd0b3a0e6c47287a30fb24c4424288e080770204042803b025e24cc2ce894304461dfc3ed9311090a24ea01dc003013a1674041808507361e8c3ec803b12ba121498889528077020c042839b0f461df40408222801f002c0018635001e00ec04e8053038a0c1c052860d1b5617942e09012814b073c0e886d50c6a1b0405d4053800618d4007803b010237d46f38663067a370a01dc00f0c6a002c26391f7010237d40018ffb017241446e186611be600ec27e80a50a0900ee04080b108ca0f9424b400f800618d47fd800b001e00ec02980b98dd202c4324849681631a949ba40538af218d4029857910921a9c7594053a8ea014a01dc03b001e000c005833d00060274a5c8081016216ec3318dc0816302046ea403b801e000c31a800b039e07440e581c523ee1b5404e8307016202e42dd8eeb01761b04330803a817707140e5964d030a5014a3a81ae81733c143318eec816316f42df824f075e3f9a007c0030c6a002c04e80b1038a47dc00785bf0b7a403a058c003013a18d404080b11bd616ec6f840b180161a9c0408003013a18d40588d9b124207dc424857928ea06bc2a440b18c6a02042de8df0814b033ca3a94ae801f3c242dd8f0e8017003c31a8003010602040058d871dae47dc76683070cc63ab2005c00f0006002c05283090675029605291f7010602046c58d890cc235e2052c083010202948fb8d711b0a16f405840a58006131c8fb94650c5e0752005c003010602040528d83016202e474a80ff001502e604185bd1d9502c6001809c814b000c04e85bf09ce02c405289530b3a51d44ae40b191c251d42ce88e4814b020404283c4801f000c0418081010a46dc75391f71d463a942dd800e813b020c0408085001f25840a288e707b60e6a001c003013a003c2b98081010e02146db8dd32c62251a001c003013a003c2b980e1206a04b4029d2f5250d003e029809d236e0e94007917f05e9003e04e800e80a71a9c001805325b2029497a85790d1d029604e8083010235f2029c635013a0e94041808100a6165cb3d8d7d074a331c3db809d00fe07dc0cf8dbd00660144411405380a6000c82a83f3013a38da029c003013a1a9c02980e1040607f4103857313720c5a029c003013a25bc353857325ea15d4347400f810202146da40038b1602741d28083010202140018d772cf635f2001c087001e027404080031b2e49ec05880a48007082c0d1809d0006003e6ed80a4800714642c583a503ce021c040857b1b9605f465380870102365c0428db7057a003c00180bf00fe021c0408053006628041fc85ef1bb210cc3e1870d1bc6113cb9940b18aee02040438085013a36dc15d858b1f120e9411340a58a3206842c5809d074a01fc052894f01624fca052c58b1f12146404e81a300fe033cacb84890b160e94113814b08720d4415e87b720ae029417b40b1a0823d1c243863520ae0bd2052c6a512e5028e4998ff711e9027605282c3016202e405d80bd0106))))) (q (q (q (ReplayFast.packedGroup 6 0x108428b816521b63c5447681852dbe3cdc66341d1a4d607120e7c1c5039a0e4461341c195fe2f6454d861d1e22070441441cd97b207140af8b591fe209842f780a6838b07346128ba1004a2a6a0dfcba116b20d240e281cd184a1ac40df41cd839a309c5d0869d038a303431186b7107240bc4ad81cf16b25cd410882610262010c73b82d117b2287c4178c20839f2d6457f81cd184e2e8434e81c5181a188c35b883b0f1639fa0e6ca9b0c561a940e28c0d1742256c07681cb04a2184cb73921d00da2d6405f8aff2cf208ac0a88a2b143e14745ec812b13d65bcc61041cb84fe18420e2c1c5001a309a0e2c09904c22e8454d86252e6a2d620e0c78b2c662d620dfca9b0bde309c319871b10761e2ca81835a8377190c14a41afa15e1a146af40139cda2cd2004c009002506ae5d98a2f16d6310462594331825068e20780190bd9055e3588265043a055a073c1c3107240bc4be8aff124a0b4428480e7184106860e188450f6a430c537419f8aae01b20c5c27102d31084021416784c2190c0af81e8814b057c37982b50c8e1dec05240038006062a0adc003245105560018338829b000c87f414b8006056a0a4c003195d048e0019126802f000c00b40358c5a00d2052c0a50c7103a65678ff115d90206320869509ce0202073d1372146065466492ac80eb3d2403a40e18de20b0403f40c39b3a0bbc29a40bf8d2a189c27480ba817b099406140bb865233ba05cc13b0fe502ce35b883b0f16453450a809517ed02c603f8c72814b0ac483f40a395ce2784b9a82110276098458f841100850276ad18a5b1601025609d974c80ef20dc7d8400980120a741548f7280133d347d84005a0023744bad80cd01ce042408381051fa23e5c0518077013a05bc04a80031df239c40f6805b1fae17046e88005036203a443381230abe3f34259848f00121d4438e8325291d00263e7871108ea00248c9400583da470c6a5800522e10276bad80770146041477c8107021240046e88e31013a246488a87130e6602946708e70814b374471891150e2a1d547e88fd7245a07bc29f8fda81473f24bad81091fa212d40828ef9020e3e5c073900100ee3f5c2e08447031e028c0b78e71040a07b40aa814c81473be42e08f971ba238c404e8919222a1c543aa832f016502767cb8dd1012b0b0c16793dd23163cd2049d0d10bd9024650589d505562792043c18727820cfa042c78f14e9020e350922081034eaca8c937910520a94338407f89ce19042f6861725ce14349bc405384c2240a01dc1310129003e34986cc80172ddc4fc809315b5000e001800b1076014a005c79f010600ec05c803b001e0984005879f00063fdc48d869d27421ada007c00b001e000a01dc00b0386000a007c00f0f3e1e2c041803b22923fdc477400f801e0b2a01dc8f129f2246a007c79f0f16020c0428681073a0d6c478400b814600ec007874500160ee41c081ab216e0e4a01dc03b001e12343cf8ff70a4602f201dc79f1fee003c3c5803b29f2124c48d403b83f6000a007c839205e021c01d879f000601fc04082d1001d020647c8ff7127500ee3cf80a5010200ec0054087891a024413080868123010c00140878f3e1e2c043809129f23fdc48d40918f3e02ea043c0870f3e020c042839b11e1021e001815f03f1014e02986990005002e00186990006002c029c083010a4e9435b88ad27420984a0388b4801f1ff43cf8083010e003c0488ff700a502463fe879f127e3fdc0074053a53e250a007c083010e014a005c00f001602c441d879f017620ec04e879f1fee1f543a2808301021904048887b258602f649d841d127d02ee04180b9810a23bc1cf88f0816320ec051c79f0146029646b8ff711b9028e321809d842a000a029c8fd253e23fa005c00f10761de4040808500a622b404e800b11ad027641d8839205e1ff43ea800300fe020c0438081013a061c96a92e911f20b4447f409d8742000c0af86e320721f0447c405390761e7c7fb8779116a027446e864304ca014a04ec09d0c92125c356879f1fee1ff43ea874500fe020c0438081012221ec961893f1e1623a409792e9128502763cf8ff7116a000c3ea874501060204aa188dd012221ec9618493127d0246115802312764c4409740538102021416b400f801e20ec3cf80a2801f000c0e188f5123a000c16487a10145002e321832905b1000e001824b1172000c12588f50016247404888df0102036a005c053014a020c040800b038204c40df820b049d002e125800311ea1d2c12580910006059c46f40038122000c45380a50122000c005809d11cd002e02986df0006024493588db114e0cbc02986ed0ac2125a001c0a50102021400580b10172082c10b88cd00060f543a440039166029404180810006231c96188ac8007014c36f80a50006020c040858d0bba166c45680bb2a46003a05dd3190262208205cc32b014a54d404180810e8a06fa058c053001602c4130826511de5bf42f684970c2e05aa058c32701020214169877d0f62559a005c0a50122014c040808504461dfc3a592a7001649ac03040a5800621bc001824b11021a5404883e310d9027695382170e961ecca3340918162024404e80a5017201b44d1824b00a6020c0438085028a0e6c0dd87a10a1219fc34287992c321a9c249859b0a924e4449540b99346) (q (ReplayFast.packedGroup 6 0x57456a8643083a010c5b8822184c2138c2cf82da841b105c04641f197de21e462d41e78d0617ea0d5ca0515ce0b6c5dc418f86ba052e3c4878b205e1eb455c86d8826f2d9c330897682331a649d6949d1fe2545c3278041058a473a001ca870bde000c3208d73156e08ac54a89d5069e4ccc56189eb032a2b1c04183990702191c3d28abf0c6e200cace4003950e046453a80031545046634a8a7481d3315c5bb8a39085e2fd2046c0e91ffe06ac0f3808d01d204649358bb28233079c6098119188208844bd808d0b7203a435886a1031e28bc09d852928c61e243c8878b041a40bc3f687ad026e1b6c36c83bb188e168c9cf814b0fea15720c7c221011a03a4400859b03e1046607486a701d202346bd86170b1a08840f38695031e0cbc08c8641083a30e2110c1e716d606ae0468c9b01d102360d581e705aa260404680e90442351a046c1e705aa2dac0c782d9011a079c16a8c4718822dac6258be903ce0adc517822b059a30e216ac0e90356071e315958c811b03a40d583910356079c07482d50dc20e3c0468b6b18822fa40c78a2f069606ec69d8b110c82071a16ac0e91e262d940f38c4b16d63104609818f065e0b5451782d704560b6658881bb17d10b5e0f380e918720c3c32093230c2e420a16ac1e70276085c27b8be8838f324c61c41ab81d23ffc0e38c1105aa286c5ce81ab01d21a94b7e826117aa27ac6078519299641c45ea8b5506ae4eac09586412de6302a16ac1c716aa1a545ce81ab01d25bf413092b70c86190457d822b1815071e0e381ab031e1a8407486a5065e551c32381cb8c56072a168ce650cba51aa134d5470c8e072a0f8c2fd031d06ae07481e7176607c43708c1304d2079c07486e116d6079c5d98c1318821a4c7458b110596190461c822b031e0cbc0d541f181d23ffc0f38bb3182607c4134c41d187219041658b6a83e3079c5d98c13189631043498e8b1622063c197834d03560bf42cc8d0c8187163406141e785a209a4320818f03e2079c11594471815079e134818f03e2079c32085ef288e302c5ea8a1b0a2e303c0cc841d181909a60f886490d3e09a434a90de85a30b44a23818e85a307c45aa8afb0d2a338c0c741f19ffe03a20f3d44716a9074e6658ec910c903a60e981e701d2070c0f8883a859f3c441b682d483e31a449e440a584ca0292074c1d303ce070c41d87e90f3e4e040f882cf01d209840218d5502d23cf40538c51161623dc4468b0d0a625a0c57682b106b20e5a074c1d3059e079c0af80e8859f079c0f881d30557062c0e18839205e20ec3c5938100365844143826104de0aaa143c18b27020b420f8c1d303ce070c41c902f27022b3c0c581f116aa0e841439611059e0b460218f3d05a20ba2167d61103164e041378ef1111a17ac21f815f155a47ec32395e306f10a1e0f381d30386062c41c902f2702029c5b5863304de512c2cd90650926339c97f930883e3074c0e188450f6a07c20f3c1d303ce0a1c0e341f1a18607c2143c18f19e60df442241e783e2074c0e3862519e60b3c0f38b5515f65cd410882610262010c6aa8e77050e02020f3c839205e20ec3f4879f0f16074c9c082d72e6a084413081310086355416c8b0b13b60e8c0118597046a1a1c0f38d33013e129c586881d12150b660e98d55107240bc41d87e90f3e4e041d091cd04560b4441f82b1204658d45078f3b17c90b5e5a382d387be52a2167c643274d074e0e98b6c85971a5486e800283a70b3c51881d30596305416983a5051e2faa169cb1305a60b3c51881d327562faa169c26503e10b3e1658c150d2a2fac76495f918762fac1658c15031e430c3d6841d0f165a8c62142cd8d2a0b3a165cb6d059a28c41658b1305a6310c09d8643270a2faa169c41d17d60b2c58982cd14622db461d818f2c6644cc05e42cb97d60b2c6268b6d059a28c434a8f0b18865a8c84d9313239a30ea167c64127c601fa165c2cd14622db41678c4302762fac15b938518920b2c32085190b6a4bbc61d42cf89262ed45b6869501c2107461d42cd97d6063c5b68023059a31340e993ab0d2a0984115807f18750b360dd8b12859714643208c3b2de633aca65908e854b1a8c86190bf2155071668481c480271ac41ca8001054a004a0e2cdfd038a004c0d48acb04f2293a160c187247204ba155c35b068e22320cfc555033d0a960df8b452e6a27f45d38a7902761a6c182429da06e2b4a14ad03715c9038632080e0849f3cac0c7424b93f24e1450c41df807a07b40ef422f8c660542113d21d1e01088e6c785ca842b104c373420585f6061a101c00508a107f6568914d045d07eea7c914d172107de87085ec83b70e1481541d5a8922cea009c01314cd07462ab855118d1071e0e38b36839f1a4468486bb107620e4817890f05a21bdc5ba41c595b2190c34886f1107a070c5a08cf314e50526a5490c5098a0d243da87930dfe0eec1de94f9212203dc0f7814881cf020460b8641038a073435a8c26810307041158a1f038a020461281cd184e0b0c2108b5902be256c5ec8ff101ce098479e41cd8382020461281c512b607343208c17084218acb3c8ce6839b2d640408c2517b24eac13096fc83832bfc54d81c116b102063248080838306ec5ec40818bde07140e081cd184e073c65f83ab15362d645ec895b03a201b40408c170456) (ReplayFast.packedGroup 6 0x10241a0811f057e4d1a061c089004602d405180c30c2e4e84076826121c2462c6a88341083a104c0cf808c818702240119381016a028c8ac8ff1107609843f48043013235542f6816910560234319819f0162055c5738b1f1a2a249205ac0a3011208ac0218261004602d48ac80c31fe22fbc093812e818702241158187024e2dc205ac089014608ac02182610c4a2acc5378903152102c68ac883b0f3e0f82051c0a318ba19045618b85180645e40588089014631741668c732bbe5a9461640ada16e0222051c413011a02241158b2b083a300c05680b500462e14ac280a2816b31a4349864318e613a40e888511966241498e93792646448c3e581ef0c9e0cb40aa845a8147028c5c240ad8c4e2b0a051cc2d06562d9a04ac6ad124a57bc09681e4811302d404480a3148e02b404a86950d9a3b2460140b789c6023205ac0b524d602dc36f80ad0d2a02540618a81103220a42b0898f1795030e05180b524d6367c05bc0a3015a025416540ad8146022405a8b850dbe49ac59e8a6f065e15843768b828147028c54e80a3016a0224616926b17461b7c2b080ac812b02d404a80b724d61b7c0518561013a190c5738b010dda2ca205bc0890c862caa04ac089016a028c04a86df148e30b45c2864118ba06ac60191530f161eb48618ac2812b022405a80a3012a30b49358ba30ac22a74056c0251855025604a8089016a190405b8c5c812b02d43208095016e2aca04ac0b50ac249ac197809503e22ee204ac0b7016902260a2808902be032c06180a31442039c05680950aaa098404c808c828b032c06180a3028a28840df8ba302765694108414581961a6406e93a50d6e4e840a5826129f22a0206ec691107620e44228819205e1ed481f8db081971a640518b5b01ba29ba061c41d0d32030c05c86b7107a1a449898b7081871074065804304c209bc06180d9817207e2061c0b51312030a065c41d0086098405c82b703d102d60a280b501462d6c51080cb185a53cc0738a9d0d32028caf3841d1831032e05180b5028a2f6c5108b5b0696003404682cd183210740e6813b0aa24e6a05ac145016a27cc10b90b90f5640bc0659179170a479465d86591b61032e05a89f3028a42e43d886fb13e6085c537800d011a13a431380d9019615445b8841d16f102d60a280b5142a064452389cf1c92511c13096fd148906460a280b50322155c2a9808d082e28ea0c8d1f320662c3c32e898a816b085c34a8191016a08348f240b58d2a300c05a94f3172a124c5fb420d8c820d2c27b965504c24e8465d81ab18b9064610b81910c8208341a581d309ee595409d82612dfa319c20e8c5a841b2fbc2098a91011a0cbc27491210aa210745fb41918d2a53aa0a2c187014605146148a4303222f240e9897d18e2070c3568c73072255220c8c34b0d2a3b2443294a90c8e18e415883971c0a44dc32e884a82bb02e40ae40b5842e0644a7540b38c92437a051c0a31ffe02d405981c310761e2c249820d030e290c10ec06d2d4604ba106c0450145066e9c08d34816708347ff80b50d32028c059808d0aae1e6c10e859b03360894a7982ab13c108961558b1e83374b9405140b38146124c7ff80b50d32028c0af819b016508367ff80b50146070c41e917912024c4c81b8b7115aa58441d0842102a208340468099080a3bc2106d611038620e48178699088a1e6c14386330b3609bc0b28244816b02d45c28c03069602c41d08a471356028c1c688b118d234ec32091cd18b902d66398b8518060d2c0588a4701460d8c24986af18d204ecb518d3b0f1219048178c5d2c22108411481ad071a05946fb8e01221a1cc43e780b52de21b6423c86471c561edc1a140b5a73a154411040b195862cac32191790de2426c5c296331805028e7ff80a3170a2f348bc80b11656190c1bf8ac281633ffc05180b518ba19045c28bcd0692291c8bc86f12136083409d8c6906b6098478580b0841b3ffc05180b518ba19045c2957d179902d67ff80a3179a291c5c281ab0d4202d20d5c13b083a31a205acfff01462e145e68349180602d415886390c8e524c1ae40b5993e2e12051c1ab01461a641068b3d16f202d48e681870aa64b6c5a6883b069e1e7c819836d072d02d6ac380b4841b1a647ff9179041a02d43128ab315020b1c989420d8356028c1d091cd041a188c110c4130119083634c820d04c202ca106d15910761e7c3c58099107e0234158819f041a408c4e6420d940a02b45e041ab8d3202e420e80b48173188c10640b58086098472b864116e25cd45dc40a38146190c05a86991ffe45e440c86f1103e20ec84d87d90172023411093a1082610241308341056206ac81e94f90cd627cc1128b708443028c3218fff22f24c7a05cc623291a15547308bc081473ffc8bc80b501462b5457389e1163e0d2469d80b9056e188c703808c81471a64051808d0c4608840cf92b115ce27843ae8b1e81471a6405193a1082610241308341056206ac15b86f1213653e44f98ad505b62dc215bc6430c822c5a051c2b70146190c7308bc11cbe2f2215bc18715aa2de42a992b0816b02d410686990c4608840ae8bc915ce155c9584221830e353c56a40b5816a0234311822113e6057450240b58822355420c8cb509e602d2110cfff22f20adc573841d0c86188c021822117710ade3118fff22f2))) (q (ReplayFast.packedGroup 6 0x3ac5318a511386190c8ad8a7f082e0062075c69101d6293c02f81d881d705740758e13039103ae1a4817f137e04ec075417f865607220a6c11914ce29e452989c7069205743218d3b0381046608c80ad94ce29e4056808d00ce188c75040ad81320984b9a80ad168904660a68a510c860cac34c8129150a0274729808d00ce188c1308118829b0534527805f0c861a44824414d83620b2442f87af03924314a549551077a0ccc19284c503de228c0a6417397e645345ba41699c1601da05ac2bd0571007600e848510d202d485d80a108f9059e2bd8076829739e403b4149864a0eea0a0c69d204638143d086611f51044e34e885d10be21943cf87990f6a55441e040eb8d32063c45240dd97fa4e145bf40ab8f6a003a02bc32f2b4e430a01dd14d22a6098401d403d8cc6349200cc0670032011c03e91d5007a09cc0468623270214540cb80570bd6001202bc6b1072a05f41d081130a6900f60338255006218e401e841d068100f600c8067008e01f408480d120020234311825700621ac42898cad20fa02ac02b80eb04060ee401e40abaed618ca00cc41d00ce02ac27e85eb011a006483283648033023403380ab09fa4e042f5840f003202fc1b24019881e006428893192996385c0c18a3f0a9102fe83e8607133502ae03385eb081e108c358808d01564e0406e86b30a2616ac8388623072a41f405f8fd68157163403385eb081e108c85b808d07723c2c37182431f5a32d49d894fb10e609649c085010d66043c875825704a6188c7178cc120fa3b4c7f080ab089e0ea467240dda7020d0412a86b280cf050403b80431aaa037411593a10d2202340a29159107a0a549d08d55011a050403b814522b220e4817883b0f3e1e2c06e8149033e019c03641498d32010c6aa85972742008c0df94a9218a191cb4d859b0c7218dc10582b1093e129c2ef902302b204c49d98b4a828b155437e91168283010c2f682b9090a03741158ccf04ba1464a3a976b15f903769d08d550d2203740a286bb107620f43cf87e9029201dc69982950d3a4ac40a041498bda010c8b78516828b3554021808d033e4bec0468d550aaa03749d0869100ee456441d883d0f3e0a548b3814193be4f3457840dd811a355402181410aaa067c8e681bf274203748ac4141811a355402193810bda05a4206814127421aec41d87e900ee34cc02180cb00da473406e81be8283145c15c9475057a17f40198869110604acb79412d8b1201da05fc08d00ae02fa093c1610a99047e09c8acc823329e40d48a50802f257c00b40cb80ce01da02bc08d00ae032c0cf8d55237e0344288800502ee05f498c908506e9044e36787208197032c02b86b101d70e5400240cb8bda065c82691bf01a203b402b86e31c2232d400289e70b0a05dc97f921d1dca3d3a02bc623011900f60bb817d02fe188c7228f0d1d0e37bc01e81b901d607b408a805704361d4c3a8872b0e22050411c88e2817f33e46e2844d08b2347205ac5ad034a076a056c09d1ca5028e347907106ae385c6ab409d84a209fa044c08d044e13f490e8ff480ef02d403b80a3013a2e8c065808d011202b461486df100257542b0859b09b61a846159701198a190c58040ad816a01dc04485b9019602b427e822b1602023454e80bf16b502b6065808d014602d403b80ad039a1544274809d17462a74313900d0c5630ac13c82911edd02d67ff80a2813b028c7ff8077014649ac6148391013a30ac35480cb011a02242748119216e05940e6855105da19247e7859b02263f6204ec1c7014501de065808d013a028c1dc8089216e2de4537832f288e189c5c18c9b0c56061c274855100ee403204ec0b50d2a028c04482cb1d160b4432082612dfa02741158c5b054a2aca04ec3b91652027437640b5816a1a540518089023e2b9c1158bb90c822064414800d011a05cc540411f81460224321811f0dbe5754400856109b6166c5408bcb0c3a3fe208fc0a31792003404680bf1501030e30d808c816b028c93580b50186032c04680890456047c62c869515820cbc31392f8823f032c0468089045613f461a80a30722022411580a3023218ac08f8c5b059a300208fc695077219246598fd30c825bdc559832f1f25046684180a281870ee459380a301120e4485b9083013a0cf41408f94816b02d406140cb801a028a061c0c32b1a028a061c0a30c2e18c4315808d0c860cac812866f09d2192463840b5a4d6028a052c119293d028e05a80a3014a030c5408a9d0d3a29bc164885f0392332ca5481490cc24dea061c0a3014a02d40618ba319e620ec3c580b5014602245ad953b160208ac02182610195030e197908b0145029604480a50146070c41d878b0456010c13080c3019702d45ad914d17b5030e05181c310761e2c044822b008609840618a6f229a2a42061c0a3011208ac0d080a3008609840e1883b0f160d6c8a686812bce2fba052c0a3038621143da80b5013a02941dd8b00814b028c0e188450f6a02d404e83bb016a028c5ad80a5153902d60618b4d016a028c06580990c86059c05186990d22457437882c9150102d605a80c315e5032e06180b515e6028c046862320b5030e0448023016a028c06180cb011a3cbc0308a6f1d022b52065c0a3016a030c065915910821bec41d87790132098453782cf15a9032e9d0955b0826) (q (ReplayFast.packedGroup 6 0x1924ab840898d62021c00280a704c20cf41d7829100a60e5400081c51f1e0a7c04d97350111021e0438421000a029c043882b07564e04476918b0c723bdc18d9112802702e405280128173105c009c0b90026014c08f86990086098434893a5056a20ec3c5914d06c204ec9898bec823f001405c804304c2004c34889d322b220ec41e878b229a4c4c50841198c4a014a05cc413000a1ac43198053011a18a400980b90bda1074130915910761e2c15580ea8227167403d409999962dd2009c0b9000a029c13786b103164e0400981c310761e7c41e86912c22006c7c68ef1068e006410f931305620e5c5a44019a70210141174013800a004c02182611bfa014c089807702320c845a48b511666188438d8019108220e43b7880f0df61e54156949706620c8c27080988233004c0028dfd0232014a089c013000a37f4029811302330464af38b7482333cb4af38b38822702e4002801300863d2402986b106422d245a880010c421c6c1ca884107421bec88e8081a682061a009c013000a145a009c0b10172001402982910102473468480a722b20984422837d0025020603b80b1000a014c0c3808113ee27c404b871a8103061c0588077010203ce002805316762d2c7968b7c81d753e48a680f281b353e48a68adc8173036406580b90772014c312800522b2210437d883b0ef220f434880a70a2e10741308077053a0b3c04b8ad900c2525c2c7859b023d03660298625000a456442086fb10761de405382611fe20b3cb6e8af681971a64029862522b2210437d883b0ef2010c13080cb1fe20b3caf38aee8197014c31283f68173014c312800522b220ec3bc88410df6029c13082cf108a1ed405c8641019616bc14589dd28ce0cbca4b86490cfa082c2cd86731632136c2ed40cb80a61894002915910761de442086fb014e098416785170826001420e807700a618948ac8839205e02340a2915681734ee4029409b86520cbc58240998b46079c2d2871e811355bc033c32f15bd0066310827922f61c6a002d381000a00a400c804300ce5d54b39924280cf006400293810d1a019c4768071887e471a033c04304c2070c41d878b0d22062c0fe8818803310840028019011201c42c793810052584403380991e7a3144492803321260afc04d876b0a763a5c31b8f270716127c30f95ed0bb5026e15f858f02ca3c9c1c5854d04120f0c1d940998bd602260389611270203b4206815119ce2494aab828900ca2d5c6228d13093e14dc5c985da80334e040028029011a070c41d87fd2c22057c1b185ef003217b4076809b033e0224206815119ce249447b95572316091c1448509188a01dc2398e871f163dcc2b5830307110226356808924da0dbc1134087838620ec3c5804304c207f498a4019803217ac02140678c020a2451a4019a70200146288005003200149fd8077270200a4046815f028a50ec03640198816066a002c0990032027406c80ed044e02640028053011a18a400c819f0d76210c408883b0f16019c130808709d2170c85280ca800b026403380050bd6090c371801901da02e40fb9557084a127c4f340b98032014c0468629239a4b14b568636800b014c04c808d0c5202743588395017203640028cfd1a460bac22a8fd081b317ac03340b98d620e540298099011a18a403385eb1fad019e33280668133026471282531ca502c62088018815b105c052c493003102062a992db1086204441d87fd0fd21c02029c053014a02042ab8220810302942098053011a188c04040a58086098402980ad014a02c42a98a8f12062ac2058c04304c20294058815f01721904a678a7c8173466c05240b1814a1aec41d878b229a2a343209504815b105c20e804304c2029400c81c310761e2c8a680d915190296052841d014a29ac34c86410172395a052ca6d00a6154c35c864114d6104c046955b010313a4a408c550b3601ee6f6807680a7014c24980ad00a6070c41d878b107a1a440588081014a29b46c89313206e29ac52791cd00f5029602981c310761e2c3f4915329ae2a3a040c053038620ec05680811382546432182ab137d02060568053038620ec3c580b10d22020440c804500f701ec533408180a6070c41d878b015a02c4348883d206e057c09d9313151e296455880a5239a0202058c187043a2742056c0ad004602c41158053038620f40af8691262629ac54c80a5151902c63488053038620f4378864300f6294a056c053030e070c41d878b025e4534130809900861074046822b033e055c52e4053815a014c0118187150604bc16487a110be07ca029c053015a03ac0898a6314ca5b74539809d0162185c9f0955a82271f2408c8e070086295c0894119811a019c3118261192d014e056805302320e8434891cd223a010c03b82611e1604dc53189c114d6299432089a6826f1a443e4835b21364c4c4e58a8d03322ac208cc0530d22061c54189d10592057442f806d29521bc409d86590421014e05695df030e04bc115804300a62ad2089c261022604644e1878d01b229fa08cc69105921bc2089ca6b139629f40ae878d156103ae348818714ba2a0c34e82c7206d02b605680eb0d620e5434c811314c629dc05296b7026d044e16196dd023202740008833028252a40898a648283050453241198592217c16581c90cba52a2075c14d0232) (ReplayFast.packedGroup 6 0x3684800940103fe0494a4c8cd1043e04e2042c08503350b7e05b81a885b732dc00542d9a7e20512052c0ad014a025cbaf819a85af576480f850485ab105c76d42cf898e06f2164c247025a333c03b8167005a5c2215fc2bf03160b242c7813885930044164800b0352136c0e793ee85930afc0c582430bb50b1e0e786710cea191c30b9066857f004415cc0a70656073c824408d88b6023215bc45d01190ad6214808c855b111c04642ab88960232152c44f011901ae035808c853b1134046429789d2023214ac45501190a4622c808c8513154404642878c4e023212bc55f0b6d09462af9034835b157c0d640778b0201da125c58300ed091e2428076848b121c03b4239891201da0d2c1a500ed08c62b68076844f16cc03b42258b6a01da10fc5a900ed086e28f807683ef148403b41e98b1601da0e6c58700ed056e2c2807681f3146403b40bf817e3d8a06bc2972e5502d616180f880b7016c0ad40298dc60f9a00ec0291bfd004606b81cf03d24cbc008858527f202d2008c01d035207a40af932f039e07340c3801101324b4c04684e703ee00a409a911b0c3a025a0fbc1cf02e637fc4168134802307a406b801d0352162c99781cf109644dc40c885d02fe00449a781728023073c0af932f030e206442e81f70b3620d4a2591ef002204d20fbd61708e644120f4d0b70702061c00e81a903d2139c06b83a12b72161c0bf81cf0926105c0b9808d09fa26bc413884b09c2323c09a83d11da243ac3558d3f1e4258142a341e99272035e03b80d7043e089a06bc15f265e00740d4817f039e0734957884b0fb244dc06b86472ca6192431b82b1026a11cc811823102e600a404640d7a65e073c03b881910ba087c0c394a902e6011405ac18b2d4a025a00ec421045600740c3821f00ee162424280b50a2e035c1f5812b1ee9007611581cd02fe108404c81cf003a01dc0fb822507024cbc0af884b253e44dc23985e90735073e0e6822f036207a432081a90842086c0e7801d030d08be04c81e90c8208ac0d441cf839e01da113c381030d073e0bf855f0c8207a40d4821b0456061c04c91cd03ee062c1c0815f044a4a7c239863d05620e6c3cf87ad039e0eea112c80510061e9c431839b07320ac43408d5a803b163c24285170902143c00e421b83d207341158421043e01dc2c48485016a145c43483eb26be086a089c59b0225088627381a8843f08840b98493043d08863508225045606a427391030b7208847924225813227ac0bf4221882e087e0af855f044208ac0d483452366023404b822502e6009410f4225a36602340e683cc844305fc5f18098843f37fc09a421d8d2a002c63e421b8a32532a00ec0b5003a00ca10ac28f017108467bc808c841f0d2c1a48118841b1e7c3c5914d13f648e2104c9eb01e508160cb81bf13d604a2101c7ad207d0016002971a81bb001406e4003800a000a074c00501d107f6002824a83f30014858400b800a002a048c0050121031600280c4810b001404240c9800a03220fbc00506cd03e600280f881eb001407a41f3800a124209ac005026907c60028f4a83df00147fe41ed800a43620f4c0051b01079e0028cfa83cb001486441db800a21f20ecc00519ad07460029762839f0014af241cd800a245a0e4c0051141071e002855a838b00145f041c3800a30c20e0c00518ad06fe0028bbe8357001458e41a9800a2dda0d0c005183d067e0028c60833700144ea4197800a28e20c8c0051495063e00289e4831700145b0417f800a2d4a0b9c0051685057e0028b7e82bb00145d44157800a2f1a0a8c005158d05360028b24828b00145974141800a2c1a09bc00517a104a60028bf4823f001457c4119800a2e6a079c00517f9032e0028aea818f001451340b9800a2862058c005152902b60028ab6814f001456d40a5800a298204cc00513f1025e0028a74811300145514087800a2a1a040c005141501860028abe80a70014520403b8de2212c84d91370075010e1c6820e802756bc03b40058026020405680f3038620e4817800519962df2009c0ad0102004c030822b00860984002805302323fc45fd8089025e008cafa808701cd0226002811922b2210437d808100260184115804304c23fc45f6934117f502060448081038620e4817883b00c2004c1158005012e02643209314812f02040e1883b0f16004c030822b00860984011823b05ce16441d286b11f5e44aa044c081038620ec030878b002608ac0218261040a057c137818b2702025c03b84390b363e8c323964511ed0206044801300461a6402993a5014e02040c3855329150206044869900a64e9400980610456010c1308081014e189442088390f2a1bec41d878b00464534ab480a4814f20ec3c58061002608ac0218261000a029a040c0050d32014c9d288410df620ec3c5862500c2022400980230456010c1308081014f05cc320951900c2004c0118523000a37ec0c38097039e01da040c279014a45340408b38814b04bc9a08b908113018400280130456010c44986b1072a000411d82df075e014c7c7829f0bd63efa043c32f02510186009808900460014065821522b220ec3fe878b014e164c03b8e6f08e6098404380a5229a50f403040a5a87a04ba043c0130112008c00280cb042a456441c902f10761e2c053859300ee021c058806d018e)))) (q (q (ReplayFast.packedGroup 6 0x4ec420e8099032e0644031c69500fd014636985950d9e10742498423233e3b1cba387208097052c00185952762107424980511d5e012a028c099032e02040c8869501c1012e00184170b2a012c028928312c901460a584930729012e001849302964ec420b841d03ce13f41ca8dcd1d6e06dc71640299c4e41d412b40038006014485b841d028e103c014801b06ed00a62888417000601442f58d0b231600a48df80cf29963bda014c0030bd614440a58417216e10742078d0b29f6098409894cb026a030c05a8cab1bde0a541528de924d23782001c41d009604840a590b7000614cc0988417005213f40f3814f2dbe018c20784d5011500a60258347029600a4001813109260e04b6f81e50b3642bc0b980a72b62062a025c04b00065d542888417081e5a4405f854d1e3a087c0de8a008097052c01490b70a661b944b186d48053052c28880290296023c0be817b0a66051c20b83b9216e000c24985110a461a2cb6f80af0b721b8c70893f9043e16c402584db13223b540528cd1282a25a43e281c707520edc3fa8c990f3a3ba2057c00302965b7c03184d5082e14cc2078147029e42dc09884fd03ce022e045803304ba02bc9f281e5043a032442881fd03520c34053408f8a66052c2078147029e105c85b80030262034c08e96df00c6135404781791cf6022c019825d04b25e540d1408f8006052c08e96df00c6135420b853301a6051c0a78189045a08fc207808b011d04760a585110051034e1218e1110e225440c440af80363ed2001c41d02e242dc001842301a64e0408e840f0066144435590d702de006c0b68131082e052c94180af074e068c65a84db1daa50dc05241a383ca0b540f381ff03fa3adc0da8ef481a7052c8664003829614440018029a9964332001c511083a108c2499381023a103c019868b0a6642dc584814b02de05c412d816d082e034c01483af21e2000c2f640d38296107416a90b7015e105c0f3821d02de05b40698111063e07949d0932281a7052c9c08423081e04740b1808f8066097431c899f2199022e045808f01a5052e3538fff0296158431586d10402068c2f68eb92729052e28890b5083a105c353822125fa5a6420781472d2205c48ec90830da217ac1018fff04420a3c249840f0a2242d497e86a7082e5a440b8816d083a02bc0a583af26e5052e7ff833d051e08bc0a5428f8a2242d4353928304b215220a5c22125fa051c2078511216a105c3538fff092601dc0a596cb011e4aa42cd89730a960ebc0b890cb138627044e38d53138908be2078511083a105c3538f6312ae3a6c2a242218a2242d420e84170d4e1b3c369906f0846103c2f5831502c2080c7b189572eb254ca101d393161200ca069c0d3239107fe0f384fd1b9907ce16c819e839302e409d80f2838749942b4819500a504e63208128826704cc3208597026604e40d88129045e06e61a581a103ca08ec15892392c061e7c10141338b2a4cbc09c813303d106ce11081868267212c81791310cfe04ca09cc59103d216542ce806d0d26165c0cf812f0c82212c89b81c30da6061c1608785051e4eac16281448267410c28686dc824b0a1c05b86748007000c31941018d5635a206dc21b047201da062c2892a2902f60d0832f015902d60f282da81273bc4049408587420bc2022c023132e02d47ff8085018a4cbc02286e3048639ac0e08053017a056c32089a701e502f60228997016a3ffc0af86e3048639ac0e080610046014c05e908103e5021605a86e3048639ac4cb8fff008a008c0298131071a4f5470192831cf633c2034c15b27f1011601180b50dc6090c735804527ca008c05a80451ffe265c034813b0dc6090c73580db071a03140bf8131010a5004873846b02b6176c2cd88f2810b008c4cb80b51ffe011437182431cd6021403480db02623ffc4cb802304864a0c0bb838d018a04ec0bf86930dc60afc6c9859b079241b4479861502b6417a06dc243004604c49ea86f501b501a64cb8023016a3ffc04286e3048639ac02281f30132065c05c82650e7d01167ff801107423ffc011899702760214022831f056603140348fff004a04d2022c0451ffe008c8e6813b032e190434986f0808b04ec0224069804602d47ff81c90039011684d80b51ffe265c01180850262040413083590cca04d430e8069008a0312034c7990eda09e435182af06d601a40a994008203453405c40bd827602f43bd909b2c6603ca05ac99700463ffc0428287265e04c405a809902020e340628349024a163c0cb80b70172190435086f126f24c8c91287990602193419896a706d104969df899700463ffc04280b501320e8405c81bb03e5040612186e31c060404369970282031b8cbae83ec816b008c1218131016a4f54701900101b74a0c70640b5932e008c7ff8085048604c4371838d018a04940d98133016a0e849fc823302b655dc67b908d074206b44988ec7020243ac1f440b5932e008c7ff8085050e4cbc0f981e5065202d406d81388267090c09886e30b1e279c9c08133093e207427841b38bd6049601189971ffe0e34062932f2a0604948e68011027653e4afd81c0824b540c0928023132e3ffc0428287048607cc94c90e10652490c371858f13ce17741ee829b2e12226a09cc2df264504964cb80231ffe0214143824302623b740d981b91d3a) (q (ReplayFast.packedGroup 6 0x1a400395190f5a4eac997884b226e4e14020834b007601ac0dd9551011101ae0a08149072e5a948e7403ba65e01a4003803b002101a611581c5023e0cac0bf80b108260a1c037402f8052001c01780e70596055a017c0070052083c034806b005e01dc06589bb010d01de165802f8d2a00bc0ae406b80d200a434a800700d60574350800f21be1e9c3238071880248e2035c069005201ac03880d5037d01c61d2813303ad01ae00382ca80d300a400381c505960462017c6a1047900a6008818b265e0ae200ec2650335006614482dc8027091c03d863d199e02045004007a70201a4014801d000e012c1158421002601ac00c80332c22104c2dc82892ac608240294019805e0062035c22b084216e42098f7505121a3402980f313d6558c038892480971084057401d802600a403493810c820704144801d026a02b409c8025037e58443578165039e012c07c91c70d1e10d41a9809280970d2c1af859d032e07c40dc823510ba0e343c594ad0309004e01480690b724e0432080a10382004c2ce95951a66079c3f3902f003a07c2009c6410142012c01480690b724e0403580770026079c00e841b015a04d401281bf2c220eac4768ef100f200ca03bc0f90c820fec1fc824b261204e40c68083037d004e02580a100524e0432080771de2004c074407780d619040508029009601a42dc93810bda01dc09c80f90c8218dc0b3824b0ed607a40c6928301064c1c0df40778bda02b407c824500ee04d492f8025261206fa03bc01b003a13f496682f70c6a403a035c641014203e4014804b038201a42dc93810c9e192432c865b2ca604d41588139003a532c05684fd068e402c2d083970f421f1c3f582b7011a149c03581548097166c050802900d216e49c086410036089c112804b046208e47e386d50dca0cdc03b82bb01ca25b40744077810a098477881cf2c2204e48a683b1037d012e07c859b0c8202840e0802900d216e49c086370c7a280409c864705620074a6581e7068e170c40a88130f3e40bc1ce86d7039e06349ce807703d2012a050c0292702108400380a1015f04b41238637015e103401981f70256059c34784d90201028601481cf045601a405f80a101e607246cc40a1805208ac03480c3018e1e9440180a0818f00a40e7822b018e255402940c780d202fca9b80c3817e00a40e7822b00d211cc31e82b101861e9495681950ac6565402940c3817e01a44088212817f01a405ec413052d02862ce81c2811745340e48360800f006c003402980d216e432181e5011600a40e7408b882638f2014c643023e0d2c0f2802905e609841ad8789205e04d403481e51cde1a7c324808b2896091c2df88528053190c0a681e500d216e42098e3d00520b941238ccf0c7a020612e80808117044ca2740698c8601a40d8808b028a008c0e78643028202843cf87ad03b60eea050c6430282047c91c82b12ca602840ed954081430ac4b2986430282079408f93810196028409a81db16ce0984298842118a228aa050c2b10c7a11fc31c86430bde1a7c1709447018248541d5897701ee064c19291e9094e369a045c6410456022c09c95df04760ac40509239039d02860d0879f017901a60e780a1017e0e849c080691c52030c0364069814202fc32081c10116065c0348199025102fe32180be8143190c05080bf83ca05340e7818f023e0664052c0f9059102860e79381017e029405080c3832204bc05ac0b5033204b205fc641038204e40cb81a12d461e2c05ec7ad017a0eea050d381014202942c78421017e02e4063801b0696001c069840d082617b406180330c6e18f43238e590562580c2cd812681a709840ec8b668187104c966820d05f21eb413b400784de0af400340bfa70202d40618f770c7a02fc7788413259a3272061c2bd270202d4210840d006602fe285824d2c220462050c58f0842091c40e86370c7a0af405780a119ba086c01940a18b1e07dc0d281672176028439a40b588425a8c0cc8789048e44dc31e82b1057a4ab40c680af81b601dc0fb8032814b039c02980f30696018419790c3229e1eb40ca879f048e17a41cb4091831e06ec0cd408f83760222045c641033d020607c94ca80a303e410f93f68097070409d819680530a5c0a2400b852e061a003c2f7094e18f2001c04b0bda01440038003081e108c97e81cd216e012c0a58417276210740f384fd0926002c161826f0102058c0b08cd1005223ec76790110ac64022040c9651d060e540408e7b1d76060a040c3b91bd202040ef8f0681030f2c7f5400b80a2001c00192fd039a42dc025814b082e4ec420e81e709fa124c28893e51bd24a64685800b299604d40d68091036e3b3a028c0510096105c0a580c3026a342cbaa4051a702000c20792fd039a4ec420b814b0a223bc40618161026a1aac77284410a92095c0668370800f000c0a590b70096105c9d8841d03ce13f42498e4100a238fc14e8e39116e387c04091d51c460a7c0038011015a233c04340079cf607b40034081809617b2028ccb91c7e0a44720404b80064bf42f5804b00064ec420e814b033e07342ca84930409012e0408617009601440a5841700064ec420e81e70c82022c0c3869503e64c8c18f852e8117052c20b80030b2a4ec420e81e709fa022c008852f0d2a0862045c21d00fd02060a580030b2a) (ReplayFast.packedGroup 6 0x1209bc01d05d504d63078004826735ec0024131ae020012096d6ff000904ae00e9630825347640024127a0d20012092c3910009048e361800482431b04002411f8dbe001208ec6bf0009046635e8004822f1aa400241018d4e001207dc6a5000903de00e8a7881eb00744fe40f3803a288a078c01d185d03a600e8a2481cf00745cf40e5803a22ea070c01d123d037600e896681b7007407340d3803a306a065c01d1531032600e8c1c818f00744e340c3803a276205fc01d075902f600e8b5e8173007453340b18c560012057c62f000902b600e8ba6814f007456f40a5803a2cd2050c01d0679026600e8a9e812f007455040958d920012049c6c70009024600e8a52811f0074582408d803a2e92045c01d1719022600e8a88810f00745ef4085a0de0012040c2d12a3501fe002905d01a218ac92f40778ac20012035c005003a190450e8b9f0a52326c3c496ab183901a6aea800480b700a45014059800a00ec1c8803980b601dc0348e35007239cc7f38115001a0a240228b3b0362050c393872f19c25b142e388d1218900360068004807300ec0ba806b00ee01a402d85b9036201fc01d8e351df63fa410381771a5201640788039010a3b0c0f58117010204fc12b87270e5612c426a84d909a21ee40918fdd1fda3f8c3288ce8810b3f9c29f8ddb1fba4ce47f14081822e13d48f8407f8b365552035c07700b60114002806b1fcd01ee00e83ae80ef001400e8077007501a6002801d007601a403bc391075d01c600e835501cd01be318800480d3001402d8fe700d229b4035c00d051101a6002801d007605ec02d83911fce3bfc2cd817d1a5201ac7f585eb1e7201a4151828903aa039a035cd2905220aa415080691f3a43947b040699a52001479c82a305320a9c7ce8f611fd618bc7b6405b800a00ec02d818680c75b9c002405b8722001436f8561000a0074aea804500b61a4c0318a7316be01848978b7480c7007402d8063004a299a031c0052baa011402d869300c23f94a238a6a80c3001436f858f13ce1bbc2ec405b803a2cd45318053a88e2d02028cc9b0009011601489f08077001484180050c6200ea021c01d061601d201dc0051e2641947e78fc3054a347c8008fcf053a0a9468f8dcd2eb63f4493f8f93019e405c7e98d31077e447c0004035800a1b7c2b08637103a2804266851a805f02dc5ba4007850e19040034029805e007400280290d4e039c19780352a821bb4323803b03962df201dc01d000a039c86187af0f321eb43c5832f2892166c00686892e8a5924130826704c6054c0fa805b2dfa0fbc7b1854c806b001400e800d01ce02a401a806d1936511c5e24035803a0a1c073832f042e19f414b8e550f662edc40881130b8d00a60148a7f005f0014006839102ca3c4c4578bfe8053007400280e7005201b436f8561157a29b40e98a8e805300740738363042e42e417087ab205e52a432380050d4e00140e58abc804f49ac0024023a00a001200ecfff0009004614b944e801f1284b0282ce801750dc0134007816e4a32002c00300220014053809706524cbc0038ce3103204d441486ab001e00741638413001500760078011000a4cbc00388191052029c04b8ce3026a0ca40d481b3024a19c43238e62801f003c011800f008a001400880a7265e025c6718135000e1b343a6881910521bc43f5817f02be026400e81a92d06029200ec329024a0f5c0b4401180220016002801d039200ea002c695000e0d2c01486cd0f260d7400e800f008a0012014c029005e05340dd8060805300bc00e8029012100be00e8695000e1b343c9808b04c200bc031801d032e0d2c0038d3b038100be34a8007109644dc038801d0d2a001c36687930116098400783a1103220a4323802f05e20c7c05e8670805f1a54003884b226e59a200ec01d006a003caef803b026208d44ce8129025e003c021869501c2046200ec03b0262007400780352bbe001c115823507461a543668793109644dc01781e913d100760078235003900be34a8007109644dca8c885d005e1a5400384e5059a06fa01dc0070e8e037201ac03b001e011434a805100a6047c194807319c601bc08c8135050e0e3401a405380a2001c0dd93ab029a051413082cd0bda07bc0fc95150025014634a800700c2054405893ab04c201fc0f78413018a004a01dc695000e0322017c2d3026d00a60038dbe803b010c007c029001e00740e88007270a071200ec00f003a001c01493ab005e1e3405c401d800e003c014802f0076456c00e80f4807700a400780070076006c10a403b80521a5400386cd0f2600bc09d94e310a100be07980e7001e014c003932f01f6057a007c069000e4cbc017811f029a029c1a5800f215e4eac3da87a7027a01aa017c07b265e01dc01d802f0266001c82293810dca0204079881910ba021409a944b0b3608dc0b2949510e201442e48d68810b4abc37d83a5026608ec058832f024a18b42048665050a03b41738094810304cc00883a500f6075c03b407b80ee01a401d8133035204a40d583a5208a1b9403d820b14661eb486180ac80f738cc27b818d026221fa03bc069000e05040e2818b270a04c409990450dca21fc0c692b3056208ea034c0690316023c0e2406980d2001c195878480d3057caa887b5000e003a01dd32f007601a415c818a80d3))) (q (q (ReplayFast.packedGroup 6 0x841158023008607ea011c22b009100260018063001617b413080210142008c32180d90f12010c81780fb01da09cc12986110c8e1b643508ae515d2002452840238d2a1b349d5879329f20364745808a8033000c0058695004217b413080eb0f261b3432187910fda010c07d803b0032008cad4813b29ee1a3a01dc003004217b4130800b01d6018c34a87930d9a19043c587ad0f1240bc03d804500761b62022c0030d021a8402d804501ea022c07380e101690116b2a90c302a1010e3c4902f1996008403d800b0bda098402186d90d422e640568e491509010e00586950f261b342f6803b8c8e196432e8fa1269218e200cc0c30102275a005c0430006008400586930cee2f5c09f8071065e03ec134400b801a000c010809d2702002cb3c807b0b720a5c01c813709fa4134115804b1a02011400c8a628017000c2f680a1008e002c321800915a5002e023802110321eb486180a509ca003401d4009ab524e5494c8101001a002c1448275001101260018271004204d41fc800d0849011e0018bd71b1a02e2021c063030d00fe00186ed077602ac5be403b8006555c01d92c4802f092400b403d82025924862815322a900ee1239556806b0a5c05b80d28063008407b4001a1ce0002016c1210001009e08e8000804700a44ef4021824a000200fc00301b5004eb9e8a628023026c52f832b012d002e8df939521c24a64023800b0065000600880012df63c6c0a340118002004403083aa80230044009911f0001004600f80110002051c0118601004200ec0b2802c8043028418c82ad1f96198c7c8401f8252000436881470bd605140214013802205940104011828e000430283aa800304e401181470202000403f975b009203440058dc702c223ec0a28d688003051c011801f0bd650dc0098051007612ac1468001004e3e547998dcf02aa00fc0898010804f007c00181470bd650dc0118051002600ec255828d17ae185c013864726f2190c1408a5c804f008c00f81470bd650dc009803b00a2127c31b4013828e136c0138031052a004c01a876b007900c67e2876b0631007e0948023029204e40a1803b0062051400f4031829200c2030c0af024d014612784fd007500c608391d52002052a016c1011b8e41842a6402b852e03c2013c2ad0556348200fc01f1a420aac9018fc4803f0a5415692031a39005608f81290bb640c400a811f00ee053a00ac11f0bb61a3434590270125001600a8031000a3d8a00ec031005a00ac778814d051a006c6b64005800a002c00f807d01620144b3c80a1129217b4130807b1a0200747f58d2905223f9a002c005003e00c401588ed002a02c40a74015802a009c00f80310056018400a88ed001601f403280a100f202142f5825f0626444a042c0e301be007c018802b11da045c042949b012a084434780f9063a095c1b9408581f602c4309407980c2049400f8031005623b408b83832cb20e1a032c061003e00c4016802b1de20054476807880c3252405883ab0029013e02789d100c2270a027d44714920184504403580760a5468740158016007c03e807b006a005414a82ad1a4d00d66948fdd054a3f9a00acd2b05563f7a005c00b006a007c00a8125006200ac476804f08ce436a027c141022e019201ac0150162002c04c8177002a04740428109009e034401884431b8e279c096815b037a00d204cc129010b005409081450016042400a8121020e033406780bf01a2195c7334015828e002c068803102ee00542218085023e04646e34015828e002c09290eb005a05f408480fd020e013c06680fb0266048c368815906a2069c09a88b71b260054aaa91ad1a161a3a00ac12f030e27444f1964701e5004e14a82ad1a39002e0058015019e17b412a8ef68017005400580d10062045c009844300cb05946e34013804e002e06880150016007c02780032aee004c09e822302421b542528d68802708ac04f80a10221002e00a80d1019e195c00f802d052600c406680bf0886013c08781030006040400986cf0da2048411181e304a203e4051800a8027019427e8013027a12a436a4013805a03340688031002a110c08080651b8e04a40b884fd0206013c0ee904704a2004a032c003023e013c03284f92aed01964f39576802b02c407d8015293603ec001868d00ca00b402789490c26097c29d8ee30305019602780fb00ca03e4066802d04a1019634681230da21b3c0f081e3013e38ba027c04f0062034407f810d20fa019472c8443010a042c082860b00c617b4838853b04c21b441a88d0b0c8e04acb8a815d1a02007614b801d030e0264a358a8282bb3f9c7f58f9d0cce057c648406580ca0344018804f0162110a032c03101a2013c83e84430c22019413f404f82ba043407f80d1019e0214002804f026a195a027c0030d9e17b4abb804f095d057612080b10bd603fc08581011b8e0a340b28105021a042c067829302ea50dc01d8297003a2b1404c86ed1505015608f926902b9013e02a8101006e013c47d415f852234a20aed64b0bb1007600e8b0282af007416b4067803a019a04dc01d01350016ac6800482ab007417f4151803a09b20a7c2830009017e00e805e829b0f64002414b803a232a0a4c01d1bf1051e8418004828b3c4c0024143803a20da0a0cde5000904fe00e91b4827b00744b141398ec2) (ReplayFast.packedGroup 5 0x2174a25859b005a0a2404680150036136c336903900d500b600180e101b604ec0d7864101ce02d40454029804e008407a4027a88e004a011c8610033000c0d8802902761e2c3f494d6802f00140058021002e009400c832700cd006632480c1002f009432480050d2a002430b802119ea029a007c02d00110016009800d0006006400480270162243c0078005002e005402c802f08421034019964b006d005e0018031001f008400b832f001e008a018c187052e0162011c13700f63e7a00cd447002d003e00780090162005c6b08021001202c400c8003002e0084004861702d602a4671400f80120084058801700a6000c058806f00e20a240c3801b002e0cbc037802d004e5504af586470b3618dc36a8015001e056a00cc0170c860c9c01f8b40802f02e400480b1017a009401080a48027000c00b8009005a002c0098a4f17ae02c45398fe5003640e45354017800600240058a6d030e01bc0588297051229cc02c864900420cd40ab84cd1fe5004e001800b01722f5c321805f2091002e010800317ae002400580f70d42004c04880b10c8602cc04b4013801203dc30b806f0162025c00186490d42036c36c885d0f1614a4063822b0196190405b8d668017000c5eb800b001200b430b801714fe02c4542869f0c92332c58a885d205e29443c5811b14fa411c009804c802f000c5eb83490d4200641de96af05c213743d687af0f5601743c58799205e4eccb2494a9008207d408a864f2f4a005a00cc3490c2e3a2c165801900463fbc848865d24a9008e12480230cba50941dd87630f5a1d6c3c5826b00824eca011c6a10db2550442e885f01ae1e2c3cc8767276603bcb2440199036332c124885d10be1e2c3cc93b32c92010413587230eb1002e00c800b0102000c53288a917ae00640058363001200b4013861700de02c4539864902d6206c66582e10dda020c527827b04fa2174817820b066606340f5879f1032046c811866914d60ac46b28039208e3ddc31e863b056a08a44e084a31a05002e05c800301ca036c00c8349004634ec00586410061008e00c8009005a008c9d58088804702e43208023001500c606580b50111006600180190012185c01880db14b2190c5eb88190d9a20a43c0819c8063006400486930042185c07b8a51218202c43248a848047031c82380ca803300640108a6280330024058802302620062011c003001202c40378bd70c2e008c115824f00422a140c08a7c804700240588019804200c454289c303a629da005c69501220deca7c400980161a542f682610042002436693ab0f6a1e4ca7c808b218629da004c0090032190400585ed04c2)) (q (ReplayFast.packedGroup 4 0x2c0098015002e04c40038641004628da003c00705960012003c015000a008400480b100161a5400980071779005e00480b10026005414580050042185c00590c300ae1eb405b878b177a54ec58d4015800a002c197802100060024058858f002a0284206805500f600060018f9f1f320a940008d10802b000c2c7801b002d000e0108002801f02d40434003801202c4002800b002601ec00a8003179e007414b800e8007005403d80090162004c002800b0d2a0d2400180f1003204bc4d889bb065e001c5968f9f18be050c06a80b5009d000e35080090162185c002800b0d2a004c01280dd005602ec7f39103011e050c27e800300950096002802700150056002800b004a0054013c32f004d005600480b1002600541448bce804f001400480b100160bf41dd859b0f5e1eac3cc902f2c9200f40a9868d029e1532012c0090162004c00f828901e1007619780ac801f3e7c0a18fe68007000c007801c8033000c0364001801e000200bc00f0da900560018bc4802700840078017002a41140018013001a009c00b80150456006407380db0c8216440f480c501190066004822b001a0e942f7836304f201d4098803509fa3dbc2f582331a0a0a948328f66802b004c0128003001e0014014802701b6002430b800d002e008432480191052) (ReplayFast.packedGroup 2 0xd0042002405880050016004c003801f01ba02b400a800101d201cc007808e8003000c2c78021001202c4009822b00d20044050807b209e000200ac0090162004c0018007004202b400f800500160324320807322b6023c09880e8800f000c00480b1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42260 : (runProg 6 (evenMask 217) (s42260,get4 s42260 0) p42260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h56 h63 h64 h76 h84 h90 h93 h98 h107 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s42260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,(R Z7828 u108 108),(R u1 Z3 1)⟩,⟨(R u71 Z745 71),Z4955,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R Z5561 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,(R Z7058 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4071,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z940,(R Z5094 u84 84),Z940,Z940⟩,⟨Z1902,Z6209,Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z7283 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4284 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5239,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u120 120),(R Z6809 u31 31),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3341,(R Z7470 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z593 76),Z4496,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1388,(R Z5390 u90 90),Z1388,Z1388⟩,⟨(R Z2346 u125 125),Z6926,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3534,(R Z7650 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z782,Z4983,Z782,Z782⟩,⟨(R u114 (R u98 Z1757 98) 114),Z5609,(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨Z2675,Z7105,Z2675,Z2675⟩⟩,⟨⟨Z289,Z4116,Z289,Z289⟩,⟨Z980,(R Z5122 u84 84),Z980,Z980⟩,⟨Z1952,(R Z6721 u28 28),Z1952,Z1952⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7328 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4322,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1187,Z5270,Z1187,Z1187⟩,⟨(R u121 Z2128 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,(R Z7508 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z629,Z4583,Z629,Z629⟩,⟨(R u126 Z1541 126),Z5433,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u63 Z2411 63),Z6957,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3593,(R Z7703 u31 31),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u76 Z802 76),Z5019,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u107 Z1808 107),Z5667,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7165,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4144 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1070 u93 93),(R Z5165 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1995 7),Z6748,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3115,(R Z7364 u31 31),Z3115,Z3115⟩⟩,⟨⟨(R Z462 u12 12),(R Z4384 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1232 u120 120),(R Z5322 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u107 Z2234 107),Z6877,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3446,(R Z7561 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4905 u84 84) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5465,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2472,(R Z6988 u108 108),Z2472,Z2472⟩,⟨Z3649,(R (R Z7740 u28 28) u31 31),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,(R Z5071 u84 84),Z864,Z864⟩,⟨(R u98 Z1847 98),Z5736,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u56 Z2885 56),(R Z7223 u108 108),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4211,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1104,Z5210,Z1104,Z1104⟩,⟨Z2041,Z6786,Z2041,Z2041⟩,⟨(R u126 Z3303 126),(R Z7413 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4443,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5350 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2308,Z6899,Z2308,Z2308⟩,⟨Z3498,(R Z7600 u31 31),Z3498,Z3498⟩⟩,⟨⟨Z701,Z4929,Z701,Z701⟩,⟨Z1652,(R Z5519 u93 93),Z1652,Z1652⟩,⟨(R Z2505 u108 108),Z7020,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3691,(R Z7780 u31 31),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3752,Z7835,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),Z4961,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u114 (R u98 Z1741 98) 114),(R Z5579 u93 93),(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨Z2657,Z7068,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4082,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,(R (R Z5102 u84 84) u93 93),Z958,Z958⟩,⟨(R u117 Z1914 117),Z6325,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2956 121),(R Z7289 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4288 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z5247,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z6816,Z2083,Z2083⟩,⟨Z3355,Z7482,Z3355,Z3355⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4524,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1392,(R Z5401 u90 90),Z1392,Z1392⟩,⟨(R u126 Z2382 126),Z6930,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3563,(R Z7678 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z787,Z4991,Z787,Z787⟩,⟨Z1771,Z5625,Z1771,Z1771⟩,⟨Z2686,(R (R Z7128 u28 28) u31 31),Z2686,Z2686⟩⟩,⟨⟨Z295,(R (R Z4125 u84 84) u90 90),Z295,Z295⟩,⟨Z989,(R Z5130 u84 84),Z989,Z989⟩,⟨(R u98 Z1961 98),(R Z6727 u108 108),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u121 Z3048 121),Z7346,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4342,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u56 Z1195 56),Z5287,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2159 u46 46),(R Z6851 u31 31),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3413,Z7517,Z3413,Z3413⟩⟩,⟨⟨Z647,Z4643,Z647,Z647⟩,⟨Z1584,Z5441,Z1584,Z1584⟩,⟨(R u107 Z2428 107),Z6964,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3613,Z7716,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3868,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u1 Z814 1),Z5037,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1824,Z5685,Z1824,Z1824⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7178 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4159 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1080,(R Z5185 u84 84),Z1080,Z1080⟩,⟨(R u71 Z2010 71),(R Z6760 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7384 u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z473,(R Z4414 u93 93),Z473,Z473⟩,⟨(R u57 Z1239 57),(R (R Z5329 u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6886,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3455,Z7581,Z3455,Z3455⟩⟩,⟨⟨Z682,(R Z4909 u84 84),Z682,Z682⟩,⟨Z1637,Z5481,Z1637,Z1637⟩,⟨(R Z2479 u64 64),(R Z6994 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3656,(R Z7752 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,Z3967,Z141,Z141⟩,⟨Z885,(R (R Z5076 u84 84) u90 90),Z885,Z885⟩,⟨(R u98 Z1856 98),Z5766,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u56 Z2894 56),(R Z7244 u108 108),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4235,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1110,Z5215,Z1110,Z1110⟩,⟨(R u56 Z2047 56),Z6794,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3319,Z7437,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z535 107),Z4462,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5356 u90 90),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6906,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,(R Z7614 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z705,(R (R Z4938 u90 90) u93 93),Z705,Z705⟩,⟨Z1656,(R Z5527 u93 93),Z1656,Z1656⟩,⟨(R (R Z2530 u50 50) u53 53),Z7029,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3708,(R Z7788 u31 31),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,Z7846,(R u1 Z15 1)⟩,⟨Z768,(R Z4968 u93 93),Z768,Z768⟩,⟨(R u98 Z1749 98),Z5591,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2661 u113 113),Z7075,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z247,Z4091,Z247,Z247⟩,⟨(R Z967 u84 84),(R (R Z5107 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1934,Z6681,Z1934,Z1934⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7298 u31 31),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z386,(R Z4305 u90 90),Z386,Z386⟩,⟨(R u71 Z1167 71),Z5253,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6830 u31 31),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3373,Z7486,Z3373,Z3373⟩⟩,⟨⟨Z605,Z4546,Z605,Z605⟩,⟨(R u76 Z1430 76),(R Z5420 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2390 126),(R Z6936 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3569,(R Z7690 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3832,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z794,Z5000,Z794,Z794⟩,⟨(R Z1790 u43 43),Z5636,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u114 Z2706 114),(R Z7135 u28 28),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4130 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1023,(R Z5138 u84 84),Z1023,Z1023⟩,⟨Z1977,Z6735,Z1977,Z1977⟩,⟨Z3071,(R (R Z7353 u28 28) u31 31),Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4370 u93 93),Z440,Z440⟩,⟨(R u56 Z1201 56),Z5305,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u98 Z2171 98),Z6863,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3424,(R Z7526 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z652,Z4656,Z652,Z652⟩,⟨(R (R Z1602 u93 93) u127 127),Z5447,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u107 Z2434 107),Z6969,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3617,(R Z7728 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z828 1),(R Z5058 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1828,Z5709,Z1828,Z1828⟩,⟨(R u63 Z2843 63),(R Z7193 u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4171 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1089,(R Z5197 u90 90),Z1089,Z1089⟩,⟨(R u71 Z2018 71),(R Z6769 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),(R Z7392 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4424,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u57 Z1253 57),(R (R Z5335 u90 90) u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2253,Z6890,Z2253,Z2253⟩,⟨Z3470,(R (R Z7588 u28 28) u31 31),Z3470,Z3470⟩⟩,⟨⟨Z687,(R Z4914 u84 84),Z687,Z687⟩,⟨Z1641,Z5492,Z1641,Z1641⟩,⟨Z2489,(R Z6999 u28 28),Z2489,Z2489⟩,⟨Z3665,(R Z7761 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z164,(R Z4060 u90 90),Z164,Z164⟩,⟨(R u114 Z909 114),(R (R Z5081 u84 84) u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1869 u108 108),Z5818,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7255 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4259 u90 90) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1124 u118 118),(R Z5225 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2058,Z6799,Z2058,Z2058⟩,⟨Z3325,Z7443,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z575 76),Z4471,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1372,(R Z5365 u90 90),Z1372,Z1372⟩,⟨Z2330,Z6917,Z2330,Z2330⟩,⟨Z3517,(R Z7627 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),(R Z4942 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5535 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,(R Z7033 u108 108),Z2619,Z2619⟩,⟨Z3725,(R (R Z7792 u31 31) u108 108),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,(R Z4977 u93 93),Z778,Z778⟩,⟨(R u98 Z1753 98),Z5600,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u56 Z2671 56),Z7096,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z270,Z4103,Z270,Z270⟩,⟨Z973,(R Z5116 u84 84),Z973,Z973⟩,⟨(R Z1948 u46 46),Z6717,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7313,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4314 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z5261,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6837,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3380,Z7494,Z3380,Z3380⟩⟩,⟨⟨Z620,Z4564,Z620,Z620⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5426 u93 93),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2396,(R Z6942 u108 108),Z2396,Z2396⟩,⟨Z3575,(R Z7698 u31 31),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z798,Z5010,Z798,Z798⟩,⟨Z1794,Z5658,Z1794,Z1794⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7153,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4139 u84 84),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1049 u53 53),(R Z5149 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1987 7),Z6743,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7358 u28 28) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z458,(R Z4376 u93 93),Z458,Z458⟩,⟨Z1222,(R Z5316 u90 90),Z1222,Z1222⟩,⟨(R u107 Z2228 107),Z6867,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3430,(R Z7534 u31 31),Z3430,Z3430⟩⟩,⟨⟨Z663,Z4702,Z663,Z663⟩,⟨Z1606,Z5456,Z1606,Z1606⟩,⟨Z2454,(R Z6978 u108 108),Z2454,Z2454⟩,⟨Z3642,(R (R Z7735 u28 28) u31 31),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),(R Z5063 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,Z5725,Z1838,Z1838⟩,⟨(R u56 Z2879 56),Z7208,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4194,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1100 u30 30),(R Z5203 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2023 71),Z6777,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7398,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4431,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1296,(R Z5342 u90 90),Z1296,Z1296⟩,⟨(R (R Z2264 u12 12) u43 43),Z6895,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3488,(R (R Z7593 u28 28) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z693,Z4924,Z693,Z693⟩,⟨Z1646,(R Z5511 u93 93),Z1646,Z1646⟩,⟨(R Z2501 u108 108),Z7016,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3675,(R (R Z7765 u28 28) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4066 u93 93),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z926,(R Z5089 u84 84),Z926,Z926⟩,⟨(R Z1895 u53 53),Z6001,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z2936 57),Z7273,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4271 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u118 118),(R Z5233 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2071,Z6804,Z2071,Z2071⟩,⟨Z3333,(R Z7451 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z583 76),Z4487,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1381,(R Z5374 u90 90),Z1381,Z1381⟩,⟨Z2339,Z6921,Z2339,Z2339⟩,⟨Z3528,(R (R Z7643 u28 28) u31 31),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z736 71),(R Z4950 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5544 u93 93),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2635,(R Z7044 u31 31),Z2635,Z2635⟩,⟨Z3732,(R Z7823 u108 108),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R Z7829 u108 108),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z4956,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z5564 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,(R Z7059 u31 31),Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4074,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z942,(R Z5095 u84 84),Z942,Z942⟩,⟨(R u117 Z1903 117),Z6245,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2946 57),Z7285,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4285 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z5240,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),Z6811,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3351,Z7472,Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4506,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1389,(R Z5392 u90 90),Z1389,Z1389⟩,⟨(R Z2347 u125 125),Z6927,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3545,(R Z7654 u31 31),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z783 u12 12),Z4984,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u114 (R u98 Z1758 98) 114),Z5610,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R u56 Z2683 56),Z7123,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z290,(R Z4121 u84 84),Z290,Z290⟩,⟨Z982,(R Z5125 u84 84),Z982,Z982⟩,⟨Z1954,(R Z6722 u31 31),Z1954,Z1954⟩,⟨(R u57 Z3033 57),Z7338,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4324,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 Z1189 56),Z5272,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2136,(R Z6846 u28 28),Z2136,Z2136⟩,⟨Z3388,(R Z7512 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z632,Z4623,Z632,Z632⟩,⟨(R u126 Z1542 126),Z5435,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u63 Z2415 63),Z6960,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3594,Z7713,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u76 Z803 76),Z5029,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1814,Z5670,Z1814,Z1814⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7167 u108 108),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4146 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,(R Z5170 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6750,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7365 u31 31),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R Z463 u12 12),(R Z4391 u93 93),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5325 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2235 107),(R Z6879 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3451,(R Z7568 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z679,(R Z4906 u84 84),Z679,Z679⟩,⟨Z1633,Z5466,Z1633,Z1633⟩,⟨(R (R Z2475 u46 46) u64 64),Z6989,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3651,(R Z7749 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z866,(R (R Z5073 u84 84) u90 90),Z866,Z866⟩,⟨(R u98 Z1848 98),Z5745,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u56 Z2888 56),Z7227,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4214,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,Z5211,Z1105,Z1105⟩,⟨(R u56 Z2042 56),(R Z6789 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3306 126),(R Z7419 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4450,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1341,(R Z5352 u90 90),Z1341,Z1341⟩,⟨Z2310,Z6900,Z2310,Z2310⟩,⟨Z3500,(R (R Z7601 u31 31) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z702,Z4930,Z702,Z702⟩,⟨Z1653,(R Z5521 u93 93),Z1653,Z1653⟩,⟨(R Z2506 u108 108),(R Z7023 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3692,(R Z7782 u31 31),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3753,(R Z7843 u108 108),(R u1 Z12 1)⟩,⟨Z758,Z4964,Z758,Z758⟩,⟨(R u98 Z1743 98),Z5587,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2658,Z7069,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4083,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z961,(R (R Z5103 u84 84) u93 93),Z961,Z961⟩,⟨Z1919,(R Z6409 u28 28),Z1919,Z1919⟩,⟨(R u121 Z2957 121),Z7293,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4294 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z5248,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z6817,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,(R Z7483 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4526,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1393,(R Z5410 u90 90),Z1393,Z1393⟩,⟨(R u126 Z2384 126),Z6931,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3564,(R Z7683 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z788,Z4992,Z788,Z788⟩,⟨(R Z1787 u43 43),Z5627,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u114 Z2694 114),(R Z7131 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z296,(R (R Z4126 u84 84) u90 90),Z296,Z296⟩,⟨(R Z992 u28 28),(R Z5131 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u98 Z1963 98),Z6729,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7349 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4343,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u56 Z1197 56),Z5290,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2161 u34 34) u46 46),(R (R Z6852 u31 31) u108 108),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨Z3415,(R Z7518 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R Z649 u93 93),Z4644,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1585,Z5443,Z1585,Z1585⟩,⟨Z2429,Z6966,Z2429,Z2429⟩,⟨Z3614,(R Z7723 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z817 1),Z5040,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z5688,Z1825,Z1825⟩,⟨(R u56 Z2832 56),(R Z7179 u31 31),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4162 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R Z5193 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z6764,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7388 u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4415 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1242 57),(R (R Z5330 u90 90) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6887,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3456,Z7583,Z3456,Z3456⟩⟩,⟨⟨Z683,(R Z4910 u84 84),Z683,Z683⟩,⟨Z1638,Z5483,Z1638,Z1638⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6995 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3658,(R Z7753 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z160,(R Z4051 u84 84),Z160,Z160⟩,⟨(R Z887 u50 50),(R (R Z5077 u84 84) u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u98 Z1857 98),Z5769,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u56 Z2897 56),(R (R Z7248 u28 28) u31 31),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4247,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1113,Z5220,Z1113,Z1113⟩,⟨Z2048,Z6795,Z2048,Z2048⟩,⟨Z3321,Z7439,Z3321,Z3321⟩⟩,⟨⟨(R u107 Z538 107),Z4463,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1365 u28 28),(R Z5358 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6908 u31 31),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3506,Z7615,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z707 7),(R Z4939 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1657,(R Z5530 u93 93),Z1657,Z1657⟩,⟨(R u114 (R u98 Z2602 98) 114),Z7030,(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,⟨Z3710,(R Z7789 u31 31),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,Z7847,(R u1 Z16 1)⟩,⟨Z772,(R Z4969 u93 93),Z772,Z772⟩,⟨(R u114 (R u98 Z1750 98) 114),Z5593,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R Z2663 u113 113),(R Z7078 u108 108),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z267,Z4093,Z267,Z267⟩,⟨(R Z968 u84 84),(R (R Z5108 u84 84) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1940,Z6713,Z1940,Z1940⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7300,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,(R Z4306 u90 90),Z387,Z387⟩,⟨(R u71 Z1169 71),Z5256,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6832,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,Z7488,Z3375,Z3375⟩⟩,⟨⟨Z606,Z4547,Z606,Z606⟩,⟨(R u76 Z1439 76),(R Z5421 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2391 126),(R Z6937 u31 31),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3570,(R Z7692 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z795 76),Z5002,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1791 u43 43),Z5645,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7138 u31 31),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4131 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1044,(R Z5140 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z6737,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3079,(R Z7355 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z446,(R Z4371 u93 93),Z446,Z446⟩,⟨(R u56 Z1202 56),(R (R Z5313 u90 90) u93 93),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u98 Z2180 98),Z6864,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3425,(R (R Z7527 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z653,Z4666,Z653,Z653⟩,⟨(R (R Z1603 u93 93) u127 127),Z5449,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u107 Z2438 107),(R Z6972 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3618,(R Z7729 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3877,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u65 Z840 65),(R Z5060 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,Z5710,Z1835,Z1835⟩,⟨(R u117 Z2863 117),(R Z7198 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4182 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1097 u30 30),(R Z5198 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2019 71),(R Z6770 u31 31),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3209 126),(R Z7393 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z493,Z4427,Z493,Z493⟩,⟨(R u121 Z1276 121),(R (R Z5338 u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,(R Z6891 u28 28),Z2254,Z2254⟩,⟨Z3471,(R Z7590 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z689,(R Z4916 u84 84),Z689,Z689⟩,⟨Z1642,Z5501,Z1642,Z1642⟩,⟨Z2490,(R Z7003 u31 31),Z2490,Z2490⟩,⟨Z3671,(R Z7762 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4061,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,Z5821,Z1871,Z1871⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7260 u31 31),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4260 u90 90) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1125 u118 118),(R Z5227 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2061,Z6800,Z2061,Z2061⟩,⟨Z3326,(R (R Z7444 u28 28) u31 31),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z577 76),Z4474,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1373,(R Z5366 u90 90),Z1373,Z1373⟩,⟨Z2332,Z6918,Z2332,Z2332⟩,⟨Z3519,(R Z7628 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R Z4944 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),(R Z5537 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2620,Z7034,Z2620,Z2620⟩,⟨Z3726,(R (R Z7793 u31 31) u108 108),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z779 u12 12),Z4979,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u114 (R u98 Z1754 98) 114),Z5601,(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨(R u56 Z2672 56),(R Z7097 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z272,Z4113,Z272,Z272⟩,⟨Z974,(R Z5117 u84 84),Z974,Z974⟩,⟨(R (R Z1949 u34 34) u46 46),Z6718,(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u57 Z3020 57),(R Z7316 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4315 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1175 71),Z5263,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6839 u28 28) u31 31),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3382,(R Z7497 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z621,Z4570,Z621,Z621⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5429 u93 93),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2401,Z6945,Z2401,Z2401⟩,⟨Z3579,(R Z7699 u31 31),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z799,Z5013,Z799,Z799⟩,⟨(R u107 Z1796 107),Z5661,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7154 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4140 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1053 117),(R Z5150 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1990 7),(R Z6744 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7359 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z459,(R Z4379 u93 93),Z459,Z459⟩,⟨(R Z1229 u84 84),(R Z5317 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2230 107),(R Z6870 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3441,Z7547,Z3441,Z3441⟩⟩,⟨⟨(R Z673 u30 30),Z4703,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5457,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2459,Z6979,Z2459,Z2459⟩,⟨Z3644,(R (R Z7736 u28 28) u31 31),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z851 65),(R Z5065 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1839 u34 34),Z5727,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u56 Z2881 56),(R Z7211 u108 108),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z328 71),Z4195,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1101 u30 30),(R Z5206 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2030,Z6779,Z2030,Z2030⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7400,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4432,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5344 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2265 u12 12) u43 43),Z6896,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3489,(R Z7594 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z695,Z4925,Z695,Z695⟩,⟨Z1649,(R Z5513 u93 93),Z1649,Z1649⟩,⟨(R Z2502 u108 108),Z7017,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3677,(R Z7766 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4067 u93 93),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z932,(R Z5090 u84 84),Z932,Z932⟩,⟨(R Z1897 u53 53),Z6029,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2937 57),(R Z7274 u108 108),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4274 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,Z5235,Z1129,Z1129⟩,⟨Z2074,Z6805,Z2074,Z2074⟩,⟨Z3335,(R Z7456 u31 31),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z584 76),Z4493,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1384,(R Z5375 u90 90),Z1384,Z1384⟩,⟨(R Z2342 u125 125),(R Z6922 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3530,(R Z7645 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z739 71),(R Z4952 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5546 u93 93),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2637,(R Z7049 u108 108),Z2637,Z2637⟩,⟨Z3733,Z7824,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,Z7830,(R u1 Z5 1)⟩,⟨(R u71 Z748 71),Z4958,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1739 98),(R Z5567 u93 93),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2649,Z7061,Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4076,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,(R Z5097 u84 84),Z943,Z943⟩,⟨(R u117 Z1905 117),Z6269,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2947 57),(R Z7287 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4286 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),Z5242,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u120 120),Z6813,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3352,(R Z7479 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4515,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1390,(R Z5395 u90 90),Z1390,Z1390⟩,⟨(R u126 Z2377 126),(R Z6928 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3547,(R (R Z7656 u31 31) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z784 u12 12),Z4986,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u98 Z1760 98),Z5612,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u56 Z2684 56),(R Z7124 u108 108),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z293,(R Z4122 u84 84),Z293,Z293⟩,⟨Z983,(R Z5127 u84 84),Z983,Z983⟩,⟨(R u98 Z1955 98),Z6724,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u121 Z3046 121),(R Z7339 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4330,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1191 56),Z5275,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2140,(R Z6847 u28 28),Z2140,Z2140⟩,⟨Z3390,(R Z7513 u31 31),Z3390,Z3390⟩⟩,⟨⟨Z638,Z4624,Z638,Z638⟩,⟨(R u126 Z1546 126),Z5436,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u63 Z2417 63),(R Z6961 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3595,(R Z7714 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z808,Z5031,Z808,Z808⟩,⟨Z1818,Z5680,Z1818,Z1818⟩,⟨(R u62 Z2792 62),(R Z7168 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4150 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,(R Z5173 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6757,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3119 u122 122),(R (R Z7366 u31 31) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4396 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5327 u90 90) u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6884,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3452,(R Z7578 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z680,(R (R Z4907 u84 84) u93 93),Z680,Z680⟩,⟨Z1634,Z5468,Z1634,Z1634⟩,⟨(R (R Z2477 u46 46) u64 64),Z6990,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3653,(R (R Z7750 u28 28) u108 108),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z875,(R (R (R Z5074 u84 84) u90 90) u93 93),Z875,Z875⟩,⟨Z1850,Z5761,Z1850,Z1850⟩,⟨(R u56 Z2890 56),(R Z7239 u31 31),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4223,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1107,Z5212,Z1107,Z1107⟩,⟨Z2043,Z6791,Z2043,Z2043⟩,⟨(R (R Z3315 u120 120) u127 127),Z7421,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4451,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1355,(R Z5353 u90 90),Z1355,Z1355⟩,⟨(R (R Z2316 u46 46) u61 61),Z6903,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,(R Z7603 u31 31),Z3501,Z3501⟩⟩,⟨⟨Z703,Z4935,Z703,Z703⟩,⟨Z1654,(R Z5522 u93 93),Z1654,Z1654⟩,⟨(R u57 Z2521 57),(R Z7027 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3696,(R (R Z7783 u31 31) u108 108),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R Z7844 u108 108),(R u1 Z13 1)⟩,⟨Z761,(R Z4966 u93 93),Z761,Z761⟩,⟨(R u114 (R u98 Z1744 98) 114),Z5588,(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨Z2659,(R Z7072 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4084,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5104 u84 84) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,Z6525,Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z7294,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4295 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),Z5250,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),Z6818,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3359,(R Z7484 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z599,Z4527,Z599,Z599⟩,⟨(R u76 Z1426 76),(R Z5418 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2386 126),Z6932,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3566,(R Z7684 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z790 76),Z4995,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1788,Z5630,Z1788,Z1788⟩,⟨(R u114 Z2695 114),(R Z7132 u28 28),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z297,(R (R Z4127 u84 84) u90 90),Z297,Z297⟩,⟨(R Z994 u28 28),(R Z5133 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u98 Z1968 98),Z6732,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u121 Z3059 121),Z7350,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4350,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u56 Z1198 56),Z5293,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z6854 u31 31),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨Z3420,Z7520,Z3420,Z3420⟩⟩,⟨⟨(R Z650 u93 93),Z4654,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1600 u93 93),Z5444,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2431,(R Z6967 u108 108),Z2431,Z2431⟩,⟨Z3615,Z7724,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z821 1),Z5049,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1826,Z5691,Z1826,Z1826⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7181,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4163 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1083,(R Z5195 u90 90),Z1083,Z1083⟩,⟨(R u71 Z2013 71),Z6765,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7389,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4416 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1245 57),(R (R Z5332 u90 90) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6888,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3458,(R Z7584 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z684,(R Z4911 u84 84),Z684,Z684⟩,⟨Z1639,Z5486,Z1639,Z1639⟩,⟨Z2482,(R Z6996 u28 28),Z2482,Z2482⟩,⟨Z3661,(R Z7757 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4055,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z888 u50 50),(R (R Z5078 u84 84) u90 90),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u98 Z1860 98),Z5772,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R u56 Z2899 56) u64 64),(R (R Z7253 u28 28) u108 108),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4254 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R Z5223 u93 93),Z1114,Z1114⟩,⟨Z2052,(R Z6796 u28 28),Z2052,Z2052⟩,⟨Z3322,(R Z7440 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z573 76),Z4464,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1368,(R Z5361 u90 90),Z1368,Z1368⟩,⟨Z2323,Z6910,Z2323,Z2323⟩,⟨Z3510,Z7616,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z710 7),(R Z4940 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1658,(R Z5532 u93 93),Z1658,Z1658⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7031 u108 108),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3713,(R Z7790 u31 31),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R Z7849 u108 108),(R u1 Z17 1)⟩,⟨Z773,(R Z4971 u93 93),Z773,Z773⟩,⟨(R u98 Z1751 98),Z5596,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R Z2665 u113 113),(R Z7085 u28 28),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z268,Z4095,Z268,Z268⟩,⟨Z969,(R (R Z5113 u84 84) u93 93),Z969,Z969⟩,⟨(R (R Z1945 u34 34) u46 46),Z6715,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7302,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4307 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z5258,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6834,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,Z7490,Z3376,Z3376⟩⟩,⟨⟨Z609,Z4558,Z609,Z609⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5423 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z6939,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3572,(R (R Z7693 u28 28) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3837,Z35,Z35⟩,⟨(R u76 Z796 76),Z5004,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1792,Z5655,Z1792,Z1792⟩,⟨(R u117 Z2761 117),(R Z7140 u31 31),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4135 u84 84) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1046 u53 53),(R Z5141 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1984 7),(R Z6739 u31 31),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3092 u64 64),(R Z7356 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z450,(R Z4372 u93 93),Z450,Z450⟩,⟨Z1203,(R Z5314 u90 90),Z1203,Z1203⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6865 u108 108),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3427,(R Z7529 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z654,Z4667,Z654,Z654⟩,⟨(R Z1604 u127 127),Z5452,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2440 107),(R Z6973 u31 31),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3619,Z7730,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3878,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u65 Z843 65),(R Z5061 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,Z5712,Z1836,Z1836⟩,⟨(R u117 Z2864 117),Z7203,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4183 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1098 u30 30),(R Z5200 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2021 71),Z6772,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7394 u108 108),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4429,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5340 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R Z6892 u31 31),Z2256,Z2256⟩,⟨Z3472,(R Z7591 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z690,(R Z4919 u84 84),Z690,Z690⟩,⟨Z1643,(R Z5509 u93 93),Z1643,Z1643⟩,⟨Z2495,(R Z7004 u31 31),Z2495,Z2495⟩,⟨Z3672,(R (R Z7763 u28 28) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4062,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z922,(R (R Z5086 u84 84) u90 90),Z922,Z922⟩,⟨Z1893,Z5830,Z1893,Z1893⟩,⟨(R (R u56 Z2904 56) u64 64),(R (R Z7261 u31 31) u108 108),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4263 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u118 118),(R Z5228 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2067,Z6801,Z2067,Z2067⟩,⟨Z3328,(R Z7448 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z578 76),Z4485,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1378,(R Z5368 u90 90),Z1378,Z1378⟩,⟨Z2334,Z6919,Z2334,Z2334⟩,⟨Z3521,(R Z7629 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R Z4945 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),(R Z5540 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2623,Z7035,Z2623,Z2623⟩,⟨Z3727,(R Z7819 u108 108),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z780 u12 12),Z4980,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u114 (R u98 Z1755 98) 114),Z5603,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R u56 Z2673 56),(R Z7098 u31 31),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,⟨Z976,(R Z5119 u84 84),Z976,Z976⟩,⟨(R (R Z1950 u34 34) u46 46),Z6719,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u57 Z3022 57),Z7318,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4319,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,Z5266,Z1177,Z1177⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6841 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3384,Z7499,Z3384,Z3384⟩⟩,⟨⟨Z625,Z4571,Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),Z5431,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 Z2404 63),Z6954,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3589,(R Z7700 u31 31),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z800,Z5014,Z800,Z800⟩,⟨(R u107 Z1799 107),Z5664,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7155,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4142 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u117 Z1056 117),(R Z5152 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1992 7),Z6745,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3104,(R Z7360 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z460,(R Z4382 u93 93),Z460,Z460⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5319 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2232 107),(R Z6874 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3443,(R Z7548 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4704,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5459,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2461,Z6985,Z2461,Z2461⟩,⟨Z3645,(R (R (R Z7737 u28 28) u31 31) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),(R Z5066 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1844 u34 34),Z5730,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u56 Z2882 56),(R Z7217 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4199 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1102 u30 30),(R Z5208 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2035,Z6780,Z2035,Z2035⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7409,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4439,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5345 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6897 u108 108),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3491,(R Z7595 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z699,Z4926,Z699,Z699⟩,⟨Z1650,(R Z5514 u93 93),Z1650,Z1650⟩,⟨(R Z2503 u108 108),(R Z7018 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3689,(R Z7777 u31 31),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4068 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z935,(R Z5091 u84 84),Z935,Z935⟩,⟨Z1899,Z6081,Z1899,Z1899⟩,⟨(R u57 Z2939 57),Z7275,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4275 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z5236,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2077 u120 120),Z6807,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3337,(R (R Z7457 u31 31) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z586 76),Z4494,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1385,(R Z5377 u90 90),Z1385,Z1385⟩,⟨(R Z2344 u125 125),(R Z6923 u31 31),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3531,(R Z7646 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z740 71),Z4953,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5549 u93 93),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2644,Z7054,Z2644,Z2644⟩,⟨Z3735,Z7825,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,(R Z7833 u108 108),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z4959,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1740 98),(R Z5570 u93 93),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2656,(R Z7064 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4079,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z954,(R Z5100 u84 84),Z954,Z954⟩,⟨(R u117 Z1911 117),(R Z6313 u31 31),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7288 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4287 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5245,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u120 120),(R Z6814 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3353,Z7481,Z3353,Z3353⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4523,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1391,(R Z5398 u90 90),Z1391,Z1391⟩,⟨(R u126 Z2380 126),Z6929,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3550,(R Z7657 u31 31),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z785 76),Z4989,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨(R u56 Z2685 56),Z7126,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z294,(R Z4123 u84 84),Z294,Z294⟩,⟨Z986,(R Z5128 u84 84),Z986,Z986⟩,⟨(R u98 Z1957 98),Z6725,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7340,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4338,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1193,Z5285,Z1193,Z1193⟩,⟨(R (R Z2157 u34 34) u46 46),(R Z6849 u31 31),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z3412,Z7515,Z3412,Z3412⟩⟩,⟨⟨(R Z646 u93 93),Z4631,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5438,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2423 u43 43),(R Z6962 u31 31),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3596,Z7715,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z811,Z5034,Z811,Z811⟩,⟨Z1823,Z5682,Z1823,Z1823⟩,⟨Z2825,(R Z7169 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R Z4151 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R Z5176 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z6759,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7367 u31 31),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4403 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1235,(R (R Z5328 u90 90) u93 93),Z1235,Z1235⟩,⟨(R (R u107 Z2237 107) u108 108),Z6885,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3454,(R Z7579 u31 31),Z3454,Z3454⟩⟩,⟨⟨Z681,(R Z4908 u84 84),Z681,Z681⟩,⟨Z1635,Z5471,Z1635,Z1635⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6992 u28 28) u31 31),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3654,(R Z7751 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z878,(R (R Z5075 u84 84) u90 90),Z878,Z878⟩,⟨Z1854,Z5763,Z1854,Z1854⟩,⟨(R u56 Z2891 56),Z7243,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z334,Z4227,Z334,Z334⟩,⟨Z1108,Z5214,Z1108,Z1108⟩,⟨(R u56 Z2044 56),Z6793,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3318,Z7422,Z3318,Z3318⟩⟩,⟨⟨(R u107 Z532 107),Z4452,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5355 u90 90),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6905,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,Z7613,Z3503,Z3503⟩⟩,⟨⟨Z704,(R Z4937 u90 90),Z704,Z704⟩,⟨Z1655,(R Z5525 u93 93),Z1655,Z1655⟩,⟨(R u57 Z2522 57),Z7028,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3707,(R (R Z7787 u31 31) u108 108),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R Z7845 u108 108),(R u1 Z14 1)⟩,⟨Z762,(R Z4967 u93 93),Z762,Z762⟩,⟨(R u114 (R u98 Z1746 98) 114),Z5590,(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨(R Z2660 u113 113),(R Z7073 u31 31),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4089,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5105 u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,(R Z6581 u31 31),Z1928,Z1928⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7297 u28 28),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4296 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z5251,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),(R Z6829 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3372,(R Z7485 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z603,Z4535,Z603,Z603⟩,⟨Z1427,(R Z5419 u93 93),Z1427,Z1427⟩,⟨(R u126 Z2388 126),Z6933,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3568,(R (R Z7688 u28 28) u31 31),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z791 76),Z4997,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1789 u43 43),Z5633,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2700,(R (R Z7133 u28 28) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z298,(R Z4129 u84 84),Z298,Z298⟩,⟨(R Z995 u28 28),(R Z5136 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1974 u118 118),Z6733,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7351,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z436,Z4362,Z436,Z436⟩,⟨(R u56 Z1200 56),Z5296,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u98 Z2167 98),(R Z6855 u31 31),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3422,(R (R Z7522 u28 28) u31 31),Z3422,Z3422⟩⟩,⟨⟨(R Z651 u93 93),Z4655,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5446,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u107 Z2432 107),Z6968,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3616,(R Z7727 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3875,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u1 Z823 1),(R (R Z5057 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,Z5700,Z1827,Z1827⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7184 u108 108),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4170 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,(R Z5196 u90 90),Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z6767,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3202 126),Z7390,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4422,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1248 57),(R (R Z5333 u90 90) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2241 107),Z6889,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3469,Z7586,Z3469,Z3469⟩⟩,⟨⟨Z686,(R Z4913 u84 84),Z686,Z686⟩,⟨Z1640,Z5489,Z1640,Z1640⟩,⟨Z2488,(R (R Z6997 u28 28) u108 108),Z2488,Z2488⟩,⟨Z3663,(R (R Z7759 u28 28) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4059 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u114 Z897 114),(R (R Z5080 u84 84) u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1863,Z5781,Z1863,Z1863⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7254 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4255 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1116,(R Z5224 u93 93),Z1116,Z1116⟩,⟨Z2057,(R Z6797 u31 31),Z2057,Z2057⟩,⟨Z3323,Z7442,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z574 76),Z4470,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1369,(R Z5363 u90 90),Z1369,Z1369⟩,⟨Z2325,(R Z6913 u108 108),Z2325,Z2325⟩,⟨Z3512,(R Z7623 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z714 7),(R Z4941 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5534 u93 93),Z1659,Z1659⟩,⟨Z2613,(R Z7032 u108 108),Z2613,Z2613⟩,⟨Z3715,(R (R Z7791 u31 31) u108 108),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R Z7851 u108 108),(R u1 Z18 1)⟩,⟨Z774,(R Z4972 u93 93),Z774,Z774⟩,⟨(R u114 (R u98 Z1752 98) 114),Z5598,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨Z2666,Z7090,Z2666,Z2666⟩⟩,⟨⟨Z269,Z4096,Z269,Z269⟩,⟨Z971,(R Z5115 u84 84),Z971,Z971⟩,⟨(R (R Z1946 u34 34) u46 46),Z6716,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨Z3018,(R Z7303 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),(R Z4308 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z5260,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R Z6835 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,(R Z7491 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z615,Z4562,Z615,Z615⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5424 u93 93),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2394 126),Z6940,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3574,(R Z7695 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z797 76),Z5007,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u107 Z1793 107),Z5656,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R Z7141 u31 31) u108 108),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4138 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1047 u53 53),(R Z5146 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1986 7),Z6741,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7357 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z457,(R Z4374 u93 93),Z457,Z457⟩,⟨Z1210,(R Z5315 u90 90),Z1210,Z1210⟩,⟨(R u107 Z2226 107),Z6866,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3428,(R Z7532 u31 31),Z3428,Z3428⟩⟩,⟨⟨Z657,Z4668,Z657,Z657⟩,⟨(R (R Z1605 u93 93) u127 127),Z5454,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),Z6976,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3620,(R (R Z7734 u28 28) u31 31),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨(R u65 Z845 65),(R Z5062 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,Z5715,Z1837,Z1837⟩,⟨(R (R Z2876 u120 120) u127 127),Z7204,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4191 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1099,(R Z5201 u90 90),Z1099,Z1099⟩,⟨(R u71 Z2022 71),(R Z6775 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7396,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4430,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5341 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2259,Z6894,Z2259,Z2259⟩,⟨Z3475,(R Z7592 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z692,Z4922,Z692,Z692⟩,⟨Z1644,(R Z5510 u93 93),Z1644,Z1644⟩,⟨Z2500,(R (R Z7005 u31 31) u108 108),Z2500,Z2500⟩,⟨Z3674,(R (R Z7764 u28 28) u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4063,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z924,(R (R Z5088 u84 84) u93 93),Z924,Z924⟩,⟨(R Z1894 u53 53),Z5845,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2933 57),(R Z7262 u31 31),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4266 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u118 118),(R Z5230 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2069,(R Z6802 u108 108),Z2069,Z2069⟩,⟨Z3331,(R (R Z7449 u28 28) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z580 76),Z4486,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1379,(R Z5371 u90 90),Z1379,Z1379⟩,⟨Z2336,Z6920,Z2336,Z2336⟩,⟨Z3524,(R Z7639 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z733 71),(R Z4947 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1678 1),(R Z5543 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2632,(R Z7043 u28 28),Z2632,Z2632⟩,⟨Z3729,Z7821,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z781 u12 12),Z4981,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u98 Z1756 98),Z5606,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2674,Z7102,Z2674,Z2674⟩⟩,⟨⟨Z288,Z4115,Z288,Z288⟩,⟨Z977,(R Z5120 u84 84),Z977,Z977⟩,⟨(R u98 Z1951 98),Z6720,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7322 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4320,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z5269,Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z6843 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,Z7505,Z3385,Z3385⟩⟩,⟨⟨Z626,Z4582,Z626,Z626⟩,⟨(R (R Z1473 u31 31) u61 61),Z5432,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u63 Z2409 63),(R Z6955 u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3591,(R (R Z7701 u31 31) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u76 Z801 76),Z5016,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u107 Z1805 107),Z5665,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7163 u108 108),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4143 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u117 Z1062 117),(R Z5155 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1993 7),Z6746,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3106,(R Z7363 u31 31),Z3106,Z3106⟩⟩,⟨⟨(R Z461 u12 12),(R Z4383 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5320 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2233 107),Z6876,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3445,(R Z7557 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4904 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5462,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2463,Z6987,Z2463,Z2463⟩,⟨Z3647,(R (R Z7739 u28 28) u31 31),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z859 u113 113),(R Z5068 u84 84),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u98 Z1845 98),Z5733,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u56 Z2884 56),Z7220,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4203,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,Z5209,Z1103,Z1103⟩,⟨(R u56 Z2038 56),Z6782,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3302 126),Z7412,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4442,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1312 u28 28),(R Z5347 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2295,Z6898,Z2295,Z2295⟩,⟨Z3495,(R Z7596 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z700,Z4927,Z700,Z700⟩,⟨Z1651,(R Z5516 u93 93),Z1651,Z1651⟩,⟨Z2504,Z7019,Z2504,Z2504⟩,⟨Z3690,(R (R Z7778 u31 31) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z194,Z4069,Z194,Z194⟩,⟨Z938,(R Z5092 u84 84),Z938,Z938⟩,⟨(R u117 Z1900 117),Z6145,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2940 57),Z7276,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4283 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),Z5237,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2078,(R Z6808 u28 28),Z2078,Z2078⟩,⟨Z3339,(R Z7458 u31 31),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z589 76),Z4495,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1386,(R Z5380 u90 90),Z1386,Z1386⟩,⟨(R Z2345 u125 125),Z6925,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3533,(R (R Z7648 u28 28) u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z742 71),Z4954,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R Z5559 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z7055,Z2645,Z2645⟩,⟨Z3737,(R Z7827 u108 108),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42260 ok42260)
