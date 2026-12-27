import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s30646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 11074289796) (lf 954857684640038952) (lf 11074289796) (lf 11074289796)) (node (lf 1663051) (lf 9371981933915436531796) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 7231916391796985692180) (lf 17114718383) (lf 17114718383))) (node (node (lf 79791760605869320014209030) (lf 136347495235595) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719399) (lf 7822239236948668891180) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 1103496267982045206) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753864720572) (lf 11408850976) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 5436219409) (lf 1117002667811340360) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 900819987743703094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350219) (lf 16443375696) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162395) (lf 108863060230186) (lf 3162395) (lf 3162395))) (node (node (lf 10404368998033136959498) (lf 1144050653250650123) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13356277955) (lf 9150620994035402981440) (lf 13356277955) (lf 13356277955)) (node (lf 140752589652176) (lf 82472767504396) (lf 140752589652176) (lf 140752589652176)) (lf 3457353))) (node (node (node (lf 1597573) (lf 9060024331) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 1144014369366392872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 9371981940512506298464) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 8191291198819703324692) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 1008900880973791243) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 7527172396562072010796) (lf 12819226791) (lf 12819226791)) (node (lf 8265082710607389065360) (lf 1103478676735262756) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249067233) (lf 7305658340891777351716) (lf 17249067233) (lf 17249067233))) (node (node (lf 10403111059) (lf 1008922871206674439) (lf 10403111059) (lf 10403111059)) (node (lf 12953559213) (lf 9371900852629469298742) (lf 12953559213) (lf 12953559213)) (node (lf 15101305051) (lf 101164196823048) (lf 15101305051) (lf 15101305051)) (node (lf 3457321) (lf 936857586492899398) (lf 3457321) (lf 3457321))) (node (node (lf 1302559) (lf 8043555118842196099096) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 8265123239698251857992) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603340847750594596) (lf 9395503116) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 981868290710913048) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 1117002666804314152) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 1103486371437723656) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023543) (lf 891813891356016662) (lf 2023543) (lf 2023543))) (node (node (lf 139271) (lf 954863185621057590) (lf 139271) (lf 139271)) (node (lf 106114751766673) (lf 954857685714108460) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995625029) (lf 1103496269055787046) (lf 51132995625029) (lf 51132995625029)) (node (lf 3350935) (lf 7305766427282834440228) (lf 3350935) (lf 3350935))) (node (node (lf 14295408773) (lf 119855827943514) (lf 14295408773) (lf 14295408773)) (node (lf 106115691372703) (lf 7527172407557188288576) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321435) (lf 8781397851398063046664) (lf 15101321435) (lf 15101321435)) (node (lf 3391797) (lf 130855037943876) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 7822320290746845429784) (lf 14966841503) (lf 14966841503)) (node (lf 954875284611965060) (lf 8265096220299510841420) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15503777959) (lf 7305703363693911605260) (lf 15503777959) (lf 15503777959)) (lf 3440993))) (node (node (node (lf 1105927) (lf 105557411561483) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 119853479051304) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989319) (lf 16442818572) (lf 6375989319) (lf 6375989319)) (node (lf 2023607) (lf 7305649328194964455450) (lf 2023607) (lf 2023607))) (node (node (lf 1433735) (lf 1035933474257109003) (lf 1433735) (lf 1433735)) (node (lf 1396180759832092710) (lf 9150620983040286703660) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 14966907031) (lf 134703463465030) (lf 14966907031) (lf 14966907031)) (node (lf 3211535) (lf 891813892429758502) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 1117015861950873696) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047604256) (lf 8265096213702441074752) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9371954918371161129118) (lf 108860778528776) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3350935)) (node (node (lf 12013887651) (lf 8265123213309972791320) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 9150621000632472748108) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857051963562) (lf 82473304375316) (lf 130857051963562) (lf 130857051963562)) (lf 3309935)))) (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 30239321546787) (lf 1035922479140667432) (lf 30239321546787) (lf 30239321546787)) (node (lf 12175202411205714526218) (lf 9150593986731289870426) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2105583) (lf 7674701299961603538964) (lf 2105583) (lf 2105583))) (node (node (lf 684626317392527492) (lf 819749699509993516) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243499) (lf 8486322023603420708908) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 134702523695130) (lf 123709085573321) (lf 123709085573321)) (node (lf 1720444884563640382) (lf 1507360) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11879456905) (lf 954875280517398604) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184537) (lf 7822338321638029361206) (lf 136902151184537) (lf 136902151184537)) (node (lf 120410684874907) (lf 7305541231908302716936) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 107763951239216) (lf 3178785) (lf 3178785))) (node (node (lf 10403094669) (lf 918817891967893528) (lf 10403094669) (lf 10403094669)) (node (lf 13624729795) (lf 8043699260418551283784) (lf 13624729795) (lf 13624729795)) (node (lf 6778806307) (lf 828747003226963980) (lf 6778806307) (lf 6778806307)) (lf 3244363))) (node (node (node (lf 1597575) (lf 83571943735320) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 981890277923356712) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 1144050653250650212) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 101165136347158) (lf 2007267) (lf 2007267))) (node (node (lf 42334217674757) (lf 94567328940076) (lf 42334217674757) (lf 42334217674757)) (node (lf 1450033) (lf 900814490185564204) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 1103490771363348516) (lf 5704933395) (lf 5704933395)) (node (lf 17249018049) (lf 93469494558756) (lf 17249018049) (lf 17249018049))) (node (node (lf 1220629) (lf 116557293060180) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 9150566945342316298294) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 7231862342004387381256) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 7305793463174249873470) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 9371720692151699734552) (lf 6375612447) (lf 6375612447)) (node (lf 112713432342723) (lf 9371927884122838220872) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 7305649320498383061004) (lf 1892455) (lf 1892455)) (lf 3539285))) (node (node (node (lf 4630683653) (lf 83569594793995) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1008918473160097832) (lf 1417261) (lf 1417261)) (node (lf 990906280989769924) (lf 1103496267042521096) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523800679) (lf 7305793441184017317910) (lf 8523800679) (lf 8523800679))) (node (node (lf 647179) (lf 1116992772206690358) (lf 647179) (lf 647179)) (node (lf 864788446912544912) (lf 8265123224305089069100) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531274456545771540) (lf 134702523826218) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 3383707) (lf 107763145932836) (lf 3383707) (lf 3383707))) (node (node (lf 84022336846697872777953286) (lf 1035947767908483083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551833775) (lf 900825485301841984) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321423) (lf 96766150443016) (lf 15101321423) (lf 15101321423)) (node (lf 3522869) (lf 122059347443786) (lf 3522869) (lf 3522869))) (node (node (lf 10625612834976808763408) (lf 9150485864056349065240) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 98531217785703672605851654) (lf 9371900864724097204300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892553) (lf 7453340366678639755276) (lf 1892553) (lf 1892553)) (lf 3391845))) (node (node (node (lf 581639) (lf 116557292929064) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 123152013983784) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 1103472078591655956) (lf 14027448519) (lf 14027448519)) (node (lf 25233924214) (lf 8191120065332397817882) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695919) (lf 1144019867529101376) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 7527136373262611120182) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830104726) (lf 134705074077790) (lf 135254830104726) (lf 135254830104726)) (node (lf 3326223) (lf 7305793449980110340134) (lf 3326223) (lf 3326223))) (node (node (lf 1261025489527668744) (lf 126452897726564) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 141300197744825) (lf 9371900858127027437632) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348688) (lf 130851011411976) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506497)) (node (node (lf 2751766563) (lf 8486511163792654336024) (lf 2751766563) (lf 2751766563)) (node (lf 1477220814650114056) (lf 981901273710936148) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1957999) (lf 936830091722489876) (lf 1957999) (lf 1957999)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 900819985864507432) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221763) (lf 1144034160576069722) (lf 120410282221763) (lf 120410282221763)) (node (lf 17248936113) (lf 107762072190996) (lf 17248936113) (lf 17248936113))) (node (node (lf 900803498022609030) (lf 900814488306286603) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7449600047) (lf 7527136367765052981292) (lf 7449600047) (lf 7449600047)) (node (lf 14027432137) (lf 134701583253536) (lf 14027432137) (lf 14027432137)) (node (lf 140204310388927) (lf 13153894432) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1204243) (lf 1008918473160097799) (lf 1204243) (lf 1204243)) (node (lf 136351858475160) (lf 8486421108292781178934) (lf 136351858475160) (lf 136351858475160)) (node (lf 990912328639266970) (lf 8191020976244990836744) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227941) (lf 111062486171696) (lf 3227941) (lf 3227941))) (node (node (lf 12684796045) (lf 83569594925080) (lf 12684796045) (lf 12684796045)) (node (lf 15235375299) (lf 9150503904843137646664) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 7674539165976971395084) (lf 15504007363) (lf 15504007363)) (lf 3391821))) (node (node (node (lf 1335443) (lf 819738704125280280) (lf 1335443) (lf 1335443)) (node (lf 1333091880732508196) (lf 1116998268757737512) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 100344237589254090412032012) (lf 1103464381204840456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2023635) (lf 7231862349700968775702) (lf 2023635) (lf 2023635))) (node (node (lf 11611021453) (lf 1116987274916986924) (lf 11611021453) (lf 11611021453)) (node (lf 35737416605713) (lf 7822338316140471222316) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 1103512761596231716) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 7305703376888051138596) (lf 3162371) (lf 3162371))) (node (node (lf 5704425477) (lf 1117009264881107028) (lf 5704425477) (lf 5704425477)) (node (lf 69823350956087) (lf 9150593966940080570422) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810645) (lf 6494001586253917896712) (lf 1810645) (lf 1810645)) (node (lf 3440941) (lf 108864402407486) (lf 3440941) (lf 3440941))) (node (node (lf 4228112407) (lf 9150404799263056248856) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342661) (lf 9371954905720602493000) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400242012121219142) (lf 7305658327697637818380) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473755))) (node (node (node (lf 11074084997) (lf 1116976279532273688) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1144026463994478632) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1103472078054785036) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 7674737329858134196246) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 918839886428602432) (lf 1187975) (lf 1187975)) (node (lf 2523172) (lf 9371927868729675431980) (lf 2523172) (lf 2523172)) (node (lf 121510330671253) (lf 1103486374122078256) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260681) (lf 122056797306916) (lf 3260681) (lf 3260681))) (node (node (lf 100615582834835) (lf 1117012563684425818) (lf 100615582834835) (lf 100615582834835)) (node (lf 1144019871287656606) (lf 7822338327135587500096) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202833862815) (lf 12349145096) (lf 140202833862815) (lf 140202833862815)) (lf 3473719)) (node (node (lf 2886000675) (lf 918817893578801176) (lf 2886000675) (lf 2886000675)) (node (lf 13893181639) (lf 9150566957436944203852) (lf 13893181639) (lf 13893181639)) (node (lf 16040878283) (lf 7674737324360576057356) (lf 16040878283) (lf 16040878283)) (lf 3539301))) (node (node (node (lf 1630343) (lf 6711214087) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 126450683117608) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 1103489670777962516) (lf 14966972619) (lf 14966972619)) (node (lf 893021) (lf 7674737332057157451802) (lf 893021) (lf 893021))) (node (node (lf 2214731789) (lf 918844284475113544) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 864791190724673590) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 1103496271069052996) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 108862791794726) (lf 3277077) (lf 3277077))) (node (node (lf 828746454143238280) (lf 136348770959460) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151792) (lf 9150566950839874437184) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1585320401323032608) (lf 7453151215494289850380) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3227973)) (node (node (lf 6778331173) (lf 1143997876692353048) (lf 6778331173) (lf 6778331173)) (node (lf 14027399367) (lf 1008922871475208276) (lf 14027399367) (lf 14027399367)) (node (lf 1648386740299874350) (lf 7674584206371291693076) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1008906378532012072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 1035951066443448416) (lf 14698537163) (lf 14698537163)) (node (lf 1712305) (lf 108861583835156) (lf 1712305) (lf 1712305))) (node (node (lf 352267) (lf 954857688331354156) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 864785693166534700) (lf 16040468655) (lf 16040468655)) (node (lf 15101206729) (lf 134704133701664) (lf 15101206729) (lf 15101206729)) (node (lf 1153061708849987774) (lf 13556596768) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1812127763) (lf 1117004866834595916) (lf 1812127763) (lf 1812127763)) (node (lf 21072691242) (lf 8265096208204882935862) (lf 21072691242) (lf 21072691242)) (node (lf 6241869901) (lf 8191029983444245594120) (lf 6241869901) (lf 6241869901)) (node (lf 3227943) (lf 12752191550) (lf 3227943) (lf 3227943))) (node (node (lf 120958896783508) (lf 7084324427007554584600) (lf 120958896783508) (lf 120958896783508)) (node (lf 46734143692867) (lf 954873078876897352) (lf 46734143692867) (lf 46734143692867)) (node (lf 59930162520133) (lf 738667307118886924) (lf 59930162520133) (lf 59930162520133)) (lf 3211601))) (node (node (node (lf 872488965) (lf 900803493189845003) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 981894675969933352) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1103473177297993736) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 91269531746326) (lf 1728691) (lf 1728691))) (node (node (lf 13758472325) (lf 864791188308672523) (lf 13758472325) (lf 13758472325)) (node (lf 11215908654132681310224) (lf 9150503889449974857772) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728659) (lf 1103486373450989606) (lf 1728659) (lf 1728659)) (node (lf 3252619) (lf 882806693040783396) (lf 3252619) (lf 3252619))) (node (node (lf 14295408787) (lf 1144030862041055243) (lf 14295408787) (lf 14295408787)) (node (lf 8523341879) (lf 1144014369366769718) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701915) (lf 7305658325498614562824) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 108864805060676) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 8265006119719660945432) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 9150620998433449492552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007335) (lf 7453250294686092181516) (lf 15504007335) (lf 15504007335)) (lf 3277151))) (node (node (node (lf 13221601413) (lf 94567328481320) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 1035944469373550632) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747535) (lf 134702523580428) (lf 7449747535) (lf 7449747535)) (node (lf 2089207) (lf 114359276273686) (lf 2089207) (lf 2089207))) (node (node (lf 1302667) (lf 105562176782400) (lf 1302667) (lf 1302667)) (node (lf 20669825044) (lf 9371954890327439704108) (lf 20669825044) (lf 20669825044)) (node (lf 9003002017000365523092) (lf 1103496269726875696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 828759099599880230) (lf 3244301) (lf 3244301))) (node (node (lf 12282224791) (lf 123152013983755) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 8486421113790339317824) (lf 1581121) (lf 1581121)) (node (lf 140202699612367) (lf 104462731952136) (lf 140202699612367) (lf 140202699612367)) (lf 3440955)) (node (node (lf 15235063971) (lf 8043735262827291246616) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 9371954907919625748556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15973761226) (lf 130851279847436) (lf 15973761226) (lf 15973761226)) (lf 3457383))) (node (node (node (lf 40134926082057) (lf 126450682626055) (lf 40134926082057) (lf 40134926082057)) (node (lf 846771849111306380) (lf 1144050653250650152) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845519) (lf 1103473178237517846) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 855775192826560544) (lf 2105533) (lf 2105533))) (node (node (lf 3288473609) (lf 109960223293512) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 7527172402059630149686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955625001034) (lf 16443293766) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277079) (lf 96768432144426) (lf 3277079) (lf 3277079))) (node (node (lf 101165338640520) (lf 1117019160754192486) (lf 101165338640520) (lf 101165338640520)) (node (lf 5033730115) (lf 9371954901322555981888) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095056) (lf 7231799293808627335180) (lf 123709958095056) (lf 123709958095056)) (lf 3260743)) (node (node (lf 88255274378863047984037892) (lf 819749693805658152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455598217) (lf 1035944469373681748) (lf 114912455598217) (lf 114912455598217)) (node (lf 1958095) (lf 7305658332095684329492) (lf 1958095) (lf 1958095)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 981879282806915112) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 9372062998708729348180) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114718439) (lf 7305703368091958116372) (lf 17114718439) (lf 17114718439))) (node (node (lf 84122371432581) (lf 136348770959400) (lf 84122371432581) (lf 84122371432581)) (node (lf 4228259887) (lf 8043600165833586163756) (lf 4228259887) (lf 4228259887)) (node (lf 12396576851988690042896) (lf 16442900502) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089087) (lf 891809487940616224) (lf 2089087) (lf 2089087))) (node (node (lf 9731940489) (lf 1117002668079775816) (lf 9731940489) (lf 9731940489)) (node (lf 106115288719513) (lf 8486403093894271664182) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066955) (lf 1103512764549021776) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 891813893100847152) (lf 3195163) (lf 3195163))) (node (node (lf 14698143899) (lf 774702701744554008) (lf 14698143899) (lf 14698143899)) (node (lf 13624713411) (lf 9371981922920320254016) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 693631310576697356) (lf 1859683) (lf 1859683)) (lf 3490121))) (node (node (node (lf 1138823) (lf 112159246352395) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 900825483422728232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162635) (lf 9372063005305799114848) (lf 59928820162635) (lf 59928820162635)) (node (lf 811091) (lf 8781587009179482718228) (lf 811091) (lf 811091))) (node (node (lf 1663115) (lf 1008900883859898412) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 7822320301741961707564) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 134702523777060) (lf 1728595) (lf 1728595)) (node (lf 17249067201) (lf 91270471270436) (lf 17249067201) (lf 17249067201))) (node (node (lf 12013756563) (lf 1008922873824018516) (lf 12013756563) (lf 12013756563)) (node (lf 1581245) (lf 8265123229802647207990) (lf 1581245) (lf 1581245)) (node (lf 14832853205) (lf 9127067656) (lf 14832853205) (lf 14832853205)) (node (lf 3522857) (lf 13289062470) (lf 3522857) (lf 3522857))) (node (node (lf 2214846491) (lf 774702705502683160) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 981894676641169480) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 6125057699778824273932) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424597))) (node (node (node (lf 2483134469) (lf 1008889888475185176) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 1144024264971190312) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 1103489669972656136) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523817079) (lf 12349259798) (lf 8523817079) (lf 8523817079))) (node (node (lf 253969) (lf 1008906381149601846) (lf 253969) (lf 253969)) (node (lf 12953460909) (lf 8486457131592242069548) (lf 12953460909) (lf 12953460909)) (node (lf 51132995624981) (lf 16443031590) (lf 51132995624981) (lf 51132995624981)) (node (lf 3449251) (lf 104464611000356) (lf 3449251) (lf 3449251))) (node (node (lf 954846693886673028) (lf 119853479051275) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200686117047) (lf 7822320312737077985344) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025195727) (lf 93467615510536) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424565) (lf 114362497499206) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293663) (lf 8043681219631762702360) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630279) (lf 954875277900152908) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 96766418878476) (lf 131407143297191) (lf 131407143297191)) (lf 3490145))) (node (node (node (lf 73735) (lf 109960223064104) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 1035947767908483112) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731143) (lf 1103512759985618956) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 7453250302382673575962) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 1035933476740448320) (lf 1695879) (lf 1695879)) (node (lf 1396180759832092694) (lf 9371981911925203976236) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 16577519767) (lf 134703731900490) (lf 16577519767) (lf 16577519767)) (node (lf 3244303) (lf 12349390886) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 1117015860944044043) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926222913568) (lf 954868680830386240) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 111059801817096) (lf 1843297) (lf 1843297)) (lf 3375425)) (node (node (lf 15235113123) (lf 981868288362102808) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 9371981929517390020684) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693645) (lf 8191029990041315360788) (lf 7315693645) (lf 7315693645)) (lf 3342703)))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 56627600613411) (lf 1116987273641295912) (lf 56627600613411) (lf 56627600613411)) (node (lf 12175256455500754599946) (lf 9371954915616207143002) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958097) (lf 104463537258516) (lf 1958097) (lf 1958097))) (node (node (lf 7379382255801213173892) (lf 864785690750451723) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449468971) (lf 9150404810258172526636) (lf 7449468971) (lf 7449468971)) (node (lf 14027448521) (lf 16442933274) (lf 14027448521) (lf 14027448521)) (node (lf 1720444884563509310) (lf 12751192096) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14026940553) (lf 981896874993221639) (lf 14026940553) (lf 14026940553)) (node (lf 105565532897432) (lf 8043699250522946633782) (lf 105565532897432) (lf 105565532897432)) (node (lf 999920078253867210) (lf 76974940848136) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211553) (lf 7453376415266868084784) (lf 3211553) (lf 3211553))) (node (node (lf 12684845205) (lf 954846689523728408) (lf 12684845205) (lf 12684845205)) (node (lf 14161600707) (lf 8265060189303468556360) (lf 14161600707) (lf 14161600707)) (node (lf 6913024067) (lf 7010456379322219577356) (lf 6913024067) (lf 6913024067)) (lf 3293515))) (node (node (node (lf 1204363) (lf 83565568262155) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 1008911876090232872) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 9372063008604333998182) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007251) (lf 891795194289324054) (lf 2007251) (lf 2007251))) (node (node (lf 9887652990688889487364) (lf 1035922479140667403) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 8486403088396713525292) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107586627) (lf 1103492970386636836) (lf 6107586627) (lf 6107586627)) (node (lf 2105569) (lf 828759099465662500) (lf 2105569) (lf 2105569))) (node (node (lf 46730922074131) (lf 116554944118795) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362592303) (lf 9371927874227233570870) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 7305649318299359805448) (lf 15101305037) (lf 15101305037)) (node (lf 3260715) (lf 7674728344649111994430) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 7379517368183718068248) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 1008916274405441608) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808365607) (lf 90169349013516) (lf 61029808365607) (lf 61029808365607)) (lf 3359067))) (node (node (node (lf 4630814725) (lf 83572212662296) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 112156897542184) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989769868) (lf 16442785800) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523800631) (lf 7453367393773962166294) (lf 8523800631) (lf 8523800631))) (node (node (lf 385055) (lf 1144014369970962486) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 981879283478380588) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 16443064362) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 7674737337554715590692) (lf 3178761) (lf 3178761))) (node (node (lf 10256524826167014998022) (lf 1035947770391609434) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200551833759) (lf 8486403099391829803072) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114603743) (lf 882806691161735176) (lf 17114603743) (lf 17114603743)) (node (lf 3359031) (lf 130855440597066) (lf 3359031) (lf 3359031))) (node (node (lf 10625756950164884619280) (lf 9371846792941266337816) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736546106405347334) (lf 8265123241897275113548) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16711999689) (lf 104463000387596) (lf 16711999689) (lf 16711999689)) (lf 3424613))) (node (node (node (lf 1122439) (lf 119855827861544) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 1035951066443415592) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 1103473178103300116) (lf 14966989007) (lf 14966989007)) (node (lf 3080313) (lf 96767358402586) (lf 3080313) (lf 3080313))) (node (node (lf 7600842271574581133446) (lf 1144019866924613643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957911) (lf 7822284278442500816950) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254024700054) (lf 134706147819630) (lf 135254024700054) (lf 135254024700054)) (node (lf 3178773) (lf 7674728331454972461094) (lf 3178773) (lf 3178773))) (node (node (lf 101715094462613) (lf 126450683117579) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115557171377) (lf 8265123235300205346880) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457348640) (lf 8781650052977196253192) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522881)) (node (node (lf 6778298403) (lf 9150593950447406153752) (lf 6778298403) (lf 6778298403)) (node (lf 1477224663142137864) (lf 8486484175180238897236) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 69826438291535) (lf 9932374036) (lf 69826438291535) (lf 69826438291535)) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 56628540137507) (lf 918834384642424872) (lf 56628540137507) (lf 56628540137507)) (node (lf 13758980291) (lf 9150621008329054142554) (lf 13758980291) (lf 13758980291)) (node (lf 16040730801) (lf 8781532965983954173972) (lf 16040730801) (lf 16040730801))) (node (node (lf 1138699) (lf 900814492802809900) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 7822284272944942678060) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 134701985955872) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773386943) (lf 909835981346619424) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1543675923) (lf 1008918473160097803) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120780440) (lf 9150503894947532996662) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1810525) (lf 6124994647185017716744) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 122057602613296) (lf 3309861) (lf 3309861))) (node (node (lf 14832279693) (lf 1035911484024356888) (lf 14832279693) (lf 14832279693)) (node (lf 8338874188302428700867) (lf 9371864833728054919240) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 84671790792716) (lf 15504007331) (lf 15504007331)) (lf 3457357))) (node (node (node (lf 1597587) (lf 864774700399067160) (lf 1597587) (lf 1597587)) (node (lf 1333088032240467976) (lf 1144019866924613672) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 100344827939109294114947084) (lf 1103466580228128776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023603) (lf 90170020102166) (lf 2023603) (lf 2023603))) (node (node (lf 13758505101) (lf 1144008871808172043) (lf 13758505101) (lf 13758505101)) (node (lf 35737416572945) (lf 8043699245025388494892) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916691) (lf 1103475378334548006) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 7674638258362913259556) (lf 3187075) (lf 3187075))) (node (node (lf 10182981044251920580612) (lf 1117009263874179083) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823350956079) (lf 9371954895824997842998) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810637) (lf 828753600028393480) (lf 1810637) (lf 1810637)) (node (lf 3457325) (lf 111063425695806) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 7379562404179991855128) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 1035937872303915080) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219110) (lf 7453232280287582666764) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490139))) (node (node (node (lf 13221568645) (lf 1116976279800709144) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 981901273039798312) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465227) (lf 1103473177566429196) (lf 5436465227) (lf 5436465227)) (node (lf 2040055) (lf 108861718052886) (lf 2040055) (lf 2040055))) (node (node (lf 1302673) (lf 981890277923356683) (lf 1302673) (lf 1302673)) (node (lf 2523156) (lf 1008900881242652716) (lf 2523156) (lf 2523156)) (node (lf 1098999269653364932) (lf 1103489672657010736) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293449) (lf 130852890460196) (lf 3293449) (lf 3293449))) (node (node (lf 10268893331) (lf 1144034160575987723) (lf 10268893331) (lf 10268893331)) (node (lf 1144019871287591070) (lf 8043699256020504772672) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14967070927) (lf 7231979435594699227144) (lf 14967070927) (lf 14967070927)) (lf 3522871)) (node (node (lf 11208532131) (lf 8486421091800106762264) (lf 11208532131) (lf 11208532131)) (node (lf 15503794375) (lf 1008918473428697164) (lf 15503794375) (lf 15503794375)) (node (lf 16040878251) (lf 8191264172823892541452) (lf 16040878251) (lf 16040878251)) (lf 3359079))) (node (node (node (lf 1122313) (lf 9060515880) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 136347495727144) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 1103496267847827476) (lf 16040714443) (lf 16040714443)) (node (lf 25502253148) (lf 882795691481792544) (lf 25502253148) (lf 25502253148))) (node (node (lf 3288473613) (lf 954873081225707592) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841255) (lf 8486367065097252634678) (lf 105015642841255) (lf 105015642841255)) (node (lf 52233044189211) (lf 16443277380) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162391) (lf 114360350015526) (lf 3162391) (lf 3162391))) (node (node (lf 84122707067016) (lf 139647305891940) (lf 84122707067016) (lf 84122707067016)) (node (lf 1153027620096901296) (lf 1008911876358930496) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 123710025212113) (lf 7674512144379207122956) (lf 123710025212113) (lf 123710025212113)) (lf 3162439)) (node (node (lf 3020201989) (lf 9150620972045170425880) (lf 3020201989) (lf 3020201989)) (node (lf 114912455614601) (lf 8486511196778003169364) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584176538181550126) (lf 90169885884436) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 100062269456424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698504387) (lf 1117015860944076896) (lf 14698504387) (lf 14698504387)) (node (lf 17248690353) (lf 8781541973183208931348) (lf 17248690353) (lf 17248690353))) (node (node (lf 614411) (lf 981879282806915079) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 8486367059599694495788) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 2007072) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153061708313116862) (lf 13959299104) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 5570224147) (lf 1117004865827602443) (lf 5570224147) (lf 5570224147)) (node (lf 21072691226) (lf 954863183272247350) (lf 21072691226) (lf 21072691226)) (node (lf 6510321749) (lf 84671522357256) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 891820490707484740) (lf 3260711) (lf 3260711))) (node (node (lf 120958896783500) (lf 7379472332187444281368) (lf 120958896783500) (lf 120958896783500)) (node (lf 55530236715075) (lf 8486457146985404858440) (lf 55530236715075) (lf 55530236715075)) (node (lf 59930162520101) (lf 747674506507845644) (lf 59930162520101) (lf 59930162520101)) (lf 3244369))) (node (node (node (lf 1409359877) (lf 918817895927611416) (lf 1409359877) (lf 1409359877)) (node (lf 3154485291) (lf 1008916274136809512) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301387) (lf 1103475376321282056) (lf 121510062301387) (lf 121510062301387)) (node (lf 1108019663920054450) (lf 7305676347593705472022) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 13758734477) (lf 900819990092513334) (lf 13758734477) (lf 13758734477)) (node (lf 106114751783085) (lf 9371864818334892130348) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 1103489671985922086) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 891813892295540772) (lf 3260675) (lf 3260675))) (node (node (lf 10268876933) (lf 1008926169741606919) (lf 10268876933) (lf 10268876933)) (node (lf 8523341855) (lf 9150620988537844842550) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701903) (lf 7453232278088559411208) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260721) (lf 8781541999571487998020) (lf 3260721) (lf 3260721))) (node (node (lf 14966579355) (lf 864774698050256920) (lf 14966579355) (lf 14966579355)) (node (lf 918844288368394372) (lf 9371981927318366765128) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911047) (lf 93467883945996) (lf 16040911047) (lf 16040911047)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 100064618266664) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 1117009263874179112) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214727) (lf 1103490769752735756) (lf 5302214727) (lf 5302214727)) (node (lf 17114783927) (lf 765696601867157530) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433739) (lf 105559827677195) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 1035922479141126188) (lf 1499191) (lf 1499191)) (node (lf 1098999269653250196) (lf 16443113520) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260685) (lf 7305703377987562766374) (lf 3260685) (lf 3260685))) (node (node (lf 6715326495144419672198) (lf 123154631262304) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356162593) (lf 9150503900445091135552) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612319) (lf 8191210127429340741640) (lf 140202699612319) (lf 140202699612319)) (lf 3473723)) (node (node (lf 11476983971) (lf 954846690597830680) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1035940071327170636) (lf 1646665) (lf 1646665)) (node (lf 15973761194) (lf 828744804740546580) (lf 15973761194) (lf 15973761194)) (lf 3539303))) (node (node (node (lf 79790579942186610048679940) (lf 126452897726504) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 846773498580074636) (lf 7084369473998944649260) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 1103478675795738646) (lf 1712209) (lf 1712209)) (node (lf 2007261) (lf 891803990382395424) (lf 2007261) (lf 2007261))) (node (node (lf 5435957257) (lf 109960491728968) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 7822320307239519846454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955625000986) (lf 1103512763877933126) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293463) (lf 104465013653546) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 1144040758250029158) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 1035933474257403968) (lf 5033746499) (lf 5033746499)) (node (lf 140752589668572) (lf 7305586270103599759372) (lf 140752589668572) (lf 140752589668572)) (lf 3293511)) (node (node (lf 94569074278532) (lf 864785690750451752) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490495625) (lf 1117009263874310228) (lf 13490495625) (lf 13490495625)) (node (lf 1958063) (lf 7674593213570546450452) (lf 1958063) (lf 1958063)) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (node (lf 11544076420) (lf 1008900880973791272) (lf 11544076420) (lf 11544076420)) (node (lf 50032947060803) (lf 1008926170010091610) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040911055) (lf 7674638249566820237332) (lf 16040911055) (lf 16040911055))) (node (node (lf 110511187370117) (lf 139646432772107) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449485359) (lf 8264961094718503436332) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 1103473178505953306) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438225983) (lf 11811553312) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456909) (lf 1144024265575612488) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 9150485880549023481910) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 16443490398) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 104465416306736) (lf 3244315) (lf 3244315))) (node (node (lf 14698111123) (lf 864774695634141208) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 9372062987713613070400) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 6125012663782550487052) (lf 6913040483) (lf 6913040483)) (lf 3162443))) (node (node (node (lf 1204359) (lf 123154362793995) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 918839882200645672) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 1117019159478976612) (lf 44535388921869) (lf 44535388921869)) (node (lf 203417570787410) (lf 122055723565076) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 1155085) (lf 94564711235591) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 8043681230626878980140) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 1103486373316771876) (lf 6107603027) (lf 6107603027)) (node (lf 2105593) (lf 828755800930730020) (lf 2105593) (lf 2105593))) (node (node (lf 14161240211) (lf 1008922871206674443) (lf 14161240211) (lf 14161240211)) (node (lf 1548461) (lf 981884781036519478) (lf 1548461) (lf 1548461)) (node (lf 14832853197) (lf 999873890375434248) (lf 14832853197) (lf 14832853197)) (node (lf 3162411) (lf 13960151120) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 8486276976612030644248) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 8486484168583169130568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134568224772871192612) (lf 828752500785184780) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3473749))) (node (node (node (lf 4630618117) (lf 83569594793991) (lf 4630618117) (lf 4630618117)) (node (lf 11745452195) (lf 954875276826345512) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 1103490769484300296) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147495) (lf 7305766419586253045782) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 100064618643510) (lf 253963) (lf 253963)) (node (lf 11879686289) (lf 9150539918246993887276) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 1103512761730449446) (lf 46734814781461) (lf 46734814781461)) (node (lf 3514795) (lf 7305793448880598712356) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 119856096378970) (lf 1237015) (lf 1237015)) (node (lf 140200686117039) (lf 8043681241621995257920) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862875) (lf 828759097586614280) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473717) (lf 122059079008326) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293657) (lf 900803495069286424) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630151028807) (lf 8486457149184428113996) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 909828289194442764) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795))) (node (node (node (lf 188423) (lf 109960491499560) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 1117012562409111592) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1103464382010146836) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 7674611231267590848538) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433759) (lf 1116998269764829248) (lf 1433759) (lf 1433759)) (node (lf 1396180759362191382) (lf 9372062976718496792620) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 135254830104774) (lf 134704134553680) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260687) (lf 7305766428382346068006) (lf 3260687) (lf 3260687))) (node (node (lf 18143619751945) (lf 1144037459715145824) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691421881) (lf 8486457142587358347328) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690051105) (lf 114358336749576) (lf 53332690051105) (lf 53332690051105)) (lf 3408193)) (node (node (lf 8338730055520019054755) (lf 9150566928849641881624) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477224663142154308) (lf 9372062994310682837068) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7315693613) (lf 101165002129428) (lf 7315693613) (lf 7315693613)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3473789) (lf 286731) (lf 286731)) (node (lf 30239724216359) (lf 1144008871808172072) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 1035947767908565082) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958065) (lf 7453367392674450538516) (lf 1958065) (lf 1958065))) (node (node (lf 900799099506311300) (lf 900814488306286599) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 9371765739143089799212) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 134701180551200) (lf 15101206735) (lf 15101206735)) (node (lf 1720444884026638398) (lf 891820483057057824) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14027202705) (lf 981896874993221643) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 8265060179407863906358) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867162) (lf 828743704423596040) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244321) (lf 7674737344151785357360) (lf 3244321) (lf 3244321))) (node (node (lf 12684845197) (lf 981868287690604568) (lf 12684845197) (lf 12684845197)) (node (lf 15235342531) (lf 918844281857867848) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 7305604284502109274124) (lf 6913024035) (lf 6913024035)) (lf 3342667))) (node (node (node (lf 1335435) (lf 83572212170776) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 105559827677224) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 1103458883646619656) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 10066591766) (lf 2007219) (lf 2007219))) (node (node (lf 9887797105876965343236) (lf 1116987274648551468) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416605737) (lf 9150485875051465343020) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 1103496268921569316) (lf 1745107) (lf 1745107)) (node (lf 2105537) (lf 7010555471708161441828) (lf 2105537) (lf 2105537))) (node (node (lf 5704425491) (lf 1035944471588290644) (lf 5704425491) (lf 5704425491)) (node (lf 8523358271) (lf 1008906378800791606) (lf 8523358271) (lf 8523358271)) (node (lf 1843421) (lf 7674584199774221926408) (lf 1843421) (lf 1843421)) (node (lf 3326251) (lf 107764890763326) (lf 3326251) (lf 3326251))) (node (node (lf 4228112411) (lf 8043600154838469885976) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 8486511190180933402696) (lf 117111747289283) (lf 117111747289283)) (node (lf 65428391780391) (lf 6494001588452941152268) (lf 65428391780391) (lf 65428391780391)) (lf 3391835))) (node (node (node (lf 9463472261) (lf 1035911486239457304) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1035940071326973992) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 1103503963624030216) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986798647) (lf 7674728322658879438870) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 1144014369366392843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 8486484153190006341676) (lf 12282388627) (lf 12282388627)) (node (lf 12544200348022960848916) (lf 1103512761998884906) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3211529) (lf 108862657576996) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856673923078) (lf 1117012563415990362) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 864796144030826654) (lf 9150485886046581620800) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321375) (lf 891813890416492552) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 122059750096976) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 7822338305145354944536) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 981896875664425036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040009) (lf 7305793435686459179020) (lf 2040009) (lf 2040009)) (lf 3457381))) (node (node (node (lf 1237127) (lf 123154362794024) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 1117015860944044072) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 1103475377126588436) (lf 16040730831) (lf 16040730831)) (node (lf 17249018041) (lf 909828290133966874) (lf 17249018041) (lf 17249018041))) (node (node (lf 1187857) (lf 918844280247222279) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 8043645207327418089526) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254830006422) (lf 16443228222) (lf 135254830006422) (lf 135254830006422)) (node (lf 3195157) (lf 107763280150566) (lf 3195157) (lf 3195157))) (node (node (lf 101715094462601) (lf 136348502524004) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197695665) (lf 981890278594658368) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600452128) (lf 7231790286609372577804) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3547567)) (node (node (lf 3020234789) (lf 1035911484024848408) (lf 3020234789) (lf 3020234789)) (node (lf 114912455614661) (lf 9150566961834990714964) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438291503) (lf 999880487445200916) (lf 69826438291503) (lf 69826438291503)) (lf 3473779)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 954863182198259752) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698520779) (lf 9371981937213971415130) (lf 14698520779) (lf 14698520779)) (node (lf 2105553) (lf 7453376399873705295892) (lf 2105553) (lf 2105553))) (node (node (lf 106507) (lf 918828891312324652) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 8043645201829859950636) (lf 11879702695) (lf 11879702695)) (node (lf 15101206733) (lf 16443179040) (lf 15101206733) (lf 15101206733)) (node (lf 1153061708850118878) (lf 936857579513495584) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1812111379) (lf 112159514984524) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261784) (lf 9371864823832450269238) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321755) (lf 828744803935240200) (lf 6510321755) (lf 6510321755)) (node (lf 3162407) (lf 130853695766576) (lf 3162407) (lf 3162407))) (node (node (lf 103364428988556) (lf 1116976278524985368) (lf 103364428988556) (lf 103364428988556)) (node (lf 1613893) (lf 8043735289215570313288) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 8191048000041778364428) (lf 1859779) (lf 1859779)) (lf 3490125))) (node (node (node (lf 1597603) (lf 900803493189844999) (lf 1597603) (lf 1597603)) (node (lf 1333091880732508168) (lf 918844280247222312) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 100344827939107644646129676) (lf 134699301470216) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859795) (lf 7010510428015306260502) (lf 1859795) (lf 1859795))) (node (node (lf 112711552868493) (lf 1144008872681259052) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 8265060173910305767468) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794259) (lf 1103478676869480486) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 96768029491236) (lf 3195139) (lf 3195139))) (node (node (lf 10268876947) (lf 1117009265149542484) (lf 10268876947) (lf 10268876947)) (node (lf 69823350956063) (lf 1035927976699265078) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 7010510420318724866056) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 114361960628286) (lf 3178801) (lf 3178801))) (node (node (lf 6375858207) (lf 7527136356769936703512) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 1117002666804543560) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400238163494748198) (lf 828755799320117260) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539291))) (node (node (node (lf 10000375941) (lf 1143997877296545816) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 1008922871206674472) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1103475376589717516) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 8191246163922941165590) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433745) (lf 1008911876090232843) (lf 1433745) (lf 1433745)) (node (lf 20669825044) (lf 8486511174787770613804) (lf 20669825044) (lf 20669825044)) (node (lf 1098999269653364884) (lf 1103490772168654896) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3178765) (lf 7305676356389798494246) (lf 3178765) (lf 3178765))) (node (node (lf 10671562903) (lf 123152013983751) (lf 10671562903) (lf 10671562903)) (node (lf 9371810785588483047582) (lf 8265060184905422045248) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587355) (lf 7305766411889671651336) (lf 17114587355) (lf 17114587355)) (lf 3359035)) (node (node (lf 11476967587) (lf 9150503878454858579992) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 8486511192379956658252) (lf 15503777987) (lf 15503777987)) (node (lf 16040681643) (lf 8781559983183671934988) (lf 16040681643) (lf 16040681643)) (lf 3408231))) (node (node (node (lf 40133852274697) (lf 6711214091) (lf 40133852274697) (lf 40133852274697)) (node (lf 846773498580123812) (lf 139646433263656) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966972615) (lf 16442884116) (lf 14966972615) (lf 14966972615)) (node (lf 2105589) (lf 891802890870751264) (lf 2105589) (lf 2105589))) (node (node (lf 5435957261) (lf 981894678989979720) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841239) (lf 9150449851752004452406) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909905947) (lf 1103492972668338246) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211543) (lf 122056931524646) (lf 3211543) (lf 3211543))) (node (node (lf 101165338640532) (lf 1117019160485757030) (lf 101165338640532) (lf 101165338640532)) (node (lf 1597507) (lf 8486511185782886891584) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 81373255860236) (lf 141302345490641) (lf 141302345490641)) (lf 3211591)) (node (node (lf 6778363941) (lf 9371981900930087698456) (lf 6778363941) (lf 6778363941)) (node (lf 13490512009) (lf 9150593983432754987092) (lf 13490512009) (lf 13490512009)) (node (lf 1958119) (lf 828753600833699860) (lf 1958119) (lf 1958119)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 1035927976698888232) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 1144037459110953056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140753461969072) (lf 7674755343157132083220) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1155211) (lf 981879286095626284) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 9150449846254446313516) (lf 12819226795) (lf 12819226795)) (node (lf 14027399313) (lf 1103473179177041956) (lf 14027399313) (lf 14027399313)) (node (lf 17249067257) (lf 828753601907441700) (lf 17249067257) (lf 17249067257))) (node (node (lf 10134659219) (lf 1117004867103031372) (lf 10134659219) (lf 10134659219)) (node (lf 172627486654490) (lf 8486457137089800208438) (lf 172627486654490) (lf 172627486654490)) (node (lf 6510321741) (lf 8191047997842755108872) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 936856486981271620) (lf 3309863) (lf 3309863))) (node (node (lf 990895282450497676) (lf 7527046284777389129752) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 46734412161093) (lf 9150539933640156676168) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930162274341) (lf 765688905285763084) (lf 59930162274341) (lf 59930162274341)) (lf 3260753))) (node (node (node (lf 2483101701) (lf 954846692946640920) (lf 2483101701) (lf 2483101701)) (node (lf 3020251171) (lf 109957874253864) (lf 3020251171) (lf 3020251171)) (node (lf 114912724082829) (lf 1103478674856214536) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 7305703369191469744150) (lf 2040053) (lf 2040053))) (node (node (lf 7527046280383705464964) (lf 918834384642424839) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 8043735273822407524396) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 1103490771497566246) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 909828290805055524) (lf 3293443) (lf 3293443))) (node (node (lf 14295441557) (lf 1008926172358901850) (lf 14295441557) (lf 14295441557)) (node (lf 69823216672799) (lf 9371981917422762115126) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701855) (lf 91268592222216) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309873) (lf 114362363281476) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 9150449835259330035736) (lf 12819095703) (lf 12819095703)) (node (lf 954873085387358340) (lf 9372062992111659581512) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911015) (lf 8781415867995595816972) (lf 16040911015) (lf 16040911015)) (lf 3375457))) (node (node (node (lf 13221666949) (lf 100064886702120) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 1144030862041055272) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989323) (lf 1103492968776024076) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 10335027226) (lf 2023655) (lf 2023655))) (node (node (lf 1695883) (lf 105562445217856) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 1116987273641754668) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005383) (lf 134702926594110) (lf 14967005383) (lf 14967005383)) (node (lf 3293453) (lf 96768163708966) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 1035951068658057312) (lf 1253401) (lf 1253401)) (node (lf 175926223028272) (lf 9371864829330008408128) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587343) (lf 7305793433487435923464) (lf 17114587343) (lf 17114587343)) (lf 3506491)) (node (node (lf 12013854883) (lf 8486457120597125791768) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 1117004865827799116) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973564586) (lf 7305586274501646270484) (lf 15973564586) (lf 15973564586)) (lf 3162479))) (node (node (node (lf 79791760533807327459983364) (lf 126450682626059) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 7379517379178834346028) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 134702523662358) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007229) (lf 11140382752) (lf 2007229) (lf 2007229))) (node (node (lf 3288604689) (lf 1035937874518523976) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 8043681236124437119030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955624935450) (lf 1103496271471706186) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326231) (lf 107763548586026) (lf 3326231) (lf 3326231))) (node (node (lf 6107160603) (lf 1144040757645852683) (lf 6107160603) (lf 6107160603)) (node (lf 5570617411) (lf 1116998268758032448) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214564942032) (lf 7453160222693544607756) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342663)) (node (node (lf 11544076450) (lf 900814488306286632) (lf 11544076450) (lf 11544076450)) (node (lf 14027399305) (lf 1144030862041186388) (lf 14027399305) (lf 14027399305)) (node (lf 17114718439) (lf 91269397528596) (lf 17114718439) (lf 17114718439)) (lf 3506553))))) (node (node (node (node (node (lf 548869) (lf 3391869) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 94564711235624) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 8486511200076538052698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718415) (lf 891813891221798932) (lf 17114718415) (lf 17114718415))) (node (node (lf 110511187435657) (lf 819749693805658123) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154468903) (lf 819749696892747820) (lf 3154468903) (lf 3154468903)) (node (lf 14027448525) (lf 1103478676064174106) (lf 14027448525) (lf 14027448525)) (node (lf 1720444884563640414) (lf 108863999754272) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14026940557) (lf 954875276826345483) (lf 14026940557) (lf 14026940557)) (node (lf 136901614297241) (lf 9371846809433940754486) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245001371) (lf 16443621486) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 7305793455477668479024) (lf 3277083) (lf 3277083))) (node (node (lf 981871590588432522) (lf 900803493189976088) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235326147) (lf 7822338331533634011208) (lf 15235326147) (lf 15235326147)) (node (lf 6778806339) (lf 6272586616372495335436) (lf 6778806339) (lf 6778806339)) (lf 3195211))) (node (node (node (lf 1335431) (lf 136348770959367) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 954868679756480552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 1144040757645852772) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023669) (lf 7305604289999667413014) (lf 2023669) (lf 2023669))) (node (node (lf 42334217707533) (lf 94564711235595) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959783715651750) (lf 8265042159511796252716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704933443) (lf 1103489671851704356) (lf 5704933443) (lf 5704933443)) (node (lf 17249018081) (lf 7305676355290286866468) (lf 17249018081) (lf 17249018081))) (node (node (lf 7748434236364146507923) (lf 1008922874092453972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 8486484158687564480566) (lf 1564735) (lf 1564735)) (node (lf 1810651) (lf 828752500516749320) (lf 1810651) (lf 1810651)) (node (lf 3195179) (lf 14899675230) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 9150359763266782461976) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 9150566955237920948296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603340847750348836) (lf 7010501415318493364236) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3490133))) (node (node (node (lf 2483200005) (lf 83571944226840) (lf 2483200005) (lf 2483200005)) (node (lf 783720904639398026) (lf 981896874993221672) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301325) (lf 1103492968507588616) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147447) (lf 104463671476246) (lf 8121147447) (lf 8121147447))) (node (node (lf 385035) (lf 1035927978913873974) (lf 385035) (lf 385035)) (node (lf 12953460881) (lf 9371900847131911159852) (lf 12953460881) (lf 12953460881)) (node (lf 1531274456545771588) (lf 1103478677137915946) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 3547567) (lf 7674728330355460833316) (lf 3547567) (lf 3547567))) (node (node (lf 30238247673875) (lf 1035947770123173978) (lf 30238247673875) (lf 30238247673875)) (node (lf 140200686117023) (lf 8265042170506912530496) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195679) (lf 7305703361494888349704) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506485) (lf 130855172161606) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293649) (lf 8486403077401597247512) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027628456416746422278) (lf 9150539935839179931724) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040039) (lf 7305766414088694906892) (lf 2040039) (lf 2040039)) (lf 3375461))) (node (node (node (lf 319495) (lf 112159246352424) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 1144034160575987752) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 134700106776596) (lf 14027448523) (lf 14027448523)) (node (lf 25233924214) (lf 93468823470106) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695903) (lf 1116998268757737483) (lf 1695903) (lf 1695903)) (node (lf 105015777091763) (lf 7379562420672666271798) (lf 105015777091763) (lf 105015777091763)) (node (lf 122059885166742) (lf 2007224) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293455) (lf 104464745218086) (lf 3293455) (lf 3293455))) (node (node (lf 1261025489527685140) (lf 1144037459110920203) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115691389105) (lf 9150539929242110165056) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 122054918258696) (lf 53332689952801) (lf 53332689952801)) (lf 3440961)) (node (node (lf 1351717) (lf 1008889886126374936) (lf 1351717) (lf 1351717)) (node (lf 12101424440460528091144) (lf 8265123246295321624660) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315497005) (lf 891794094777696276) (lf 7315497005) (lf 7315497005)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 56628003282983) (lf 864791188308672552) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893214411) (lf 1117012562409193562) (lf 13893214411) (lf 13893214411)) (node (lf 17248936145) (lf 7674728321559367811092) (lf 17248936145) (lf 17248936145))) (node (node (lf 900803497552822404) (lf 900814492534374444) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449468967) (lf 7379562415175108132908) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556937) (lf 134701314785312) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204310388959) (lf 936856480001851424) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 936845489248239752) (lf 981896878281670732) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1116998273120780440) (lf 918834386253217846) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 999920078253801626) (lf 81372987424776) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277089) (lf 108863462883376) (lf 3277089) (lf 3277089))) (node (node (lf 14832328845) (lf 1008889885857480728) (lf 14832328845) (lf 14832328845)) (node (lf 14161633475) (lf 8486421118188385828936) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 7453178237092054122508) (lf 1892579) (lf 1892579)) (lf 3375437))) (node (node (node (lf 1597579) (lf 774702701744422923) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 1035933474257109032) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947140) (lf 1103463281693196296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023651) (lf 999881586956828694) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 1116987273641295883) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 9371846803936382615596) (lf 26941055115281) (lf 26941055115281)) (node (lf 14698586323) (lf 16443015204) (lf 14698586323) (lf 14698586323)) (node (lf 17248821441) (lf 7231916400593078714404) (lf 17248821441) (lf 17248821441))) (node (node (lf 5704458261) (lf 1035944469373550603) (lf 5704458261) (lf 5704458261)) (node (lf 35738356211759) (lf 8486511180285328752694) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832804045) (lf 90169080578056) (lf 14832804045) (lf 14832804045)) (node (lf 3375405) (lf 7674737351848366751806) (lf 3375405) (lf 3375405))) (node (node (lf 6375596059) (lf 819738701776470040) (lf 6375596059) (lf 6375596059)) (node (lf 117111747322053) (lf 9150593976835685220424) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 7010510422517748121612) (lf 61029808136231) (lf 61029808136231)) (lf 3440987))) (node (node (node (lf 10000343173) (lf 1116976278524854279) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 1117004865827602472) (lf 59926672416811) (lf 59926672416811)) (node (lf 990906280989720716) (lf 1103512759717183496) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114800375) (lf 107762206408726) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187979) (lf 900825487650652224) (lf 1187979) (lf 1187979)) (node (lf 100067571941522) (lf 9150566939844758159404) (lf 100067571941522) (lf 100067571941522)) (node (lf 1531274456545656852) (lf 134702523875376) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 3227913) (lf 114360215797796) (lf 3227913) (lf 3227913))) (node (node (lf 10256632915856606773254) (lf 1117012562409111563) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1144019871287656622) (lf 9371846814931498893376) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202833862863) (lf 936849886690279432) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424567) (lf 130855843250256) (lf 3424567) (lf 3424567))) (node (node (lf 2885984291) (lf 8043699234030272217112) (lf 2885984291) (lf 2885984291)) (node (lf 13490512067) (lf 8486484170782192386124) (lf 13490512067) (lf 13490512067)) (node (lf 16644882632) (lf 7453376395475658784780) (lf 16644882632) (lf 16644882632)) (lf 3506533))) (node (node (node (lf 1368199) (lf 123151745089547) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 1144037459110920232) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 1103486372243030036) (lf 13893198023) (lf 13893198023)) (node (lf 1153058410315284664) (lf 7453340374375221149722) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1140957193) (lf 918844284206678088) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 8265006136212335362102) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568218308758) (lf 1103490773510832196) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227925) (lf 7674737338654227218470) (lf 3227925) (lf 3227925))) (node (node (lf 101715094446217) (lf 136347495727115) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151800) (lf 8486484164185122619456) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457250336) (lf 7305577262904345001996) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457347)) (node (node (lf 55528357437477) (lf 1116976278525476888) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512069) (lf 9371927890719907987540) (lf 13490512069) (lf 13490512069)) (node (lf 1648378493358686254) (lf 7231862348601457147924) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 981884780365135912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 9372063002007264231514) (lf 13893198019) (lf 13893198019)) (node (lf 2105521) (lf 7674737328758622568468) (lf 2105521) (lf 2105521))) (node (node (lf 221195) (lf 954857684640038923) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 8265006130714777223212) (lf 12819243183) (lf 12819243183)) (node (lf 14027432081) (lf 134703462531104) (lf 14027432081) (lf 14027432081)) (node (lf 1153061708850118846) (lf 13288128544) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 5570207763) (lf 1035940071326973963) (lf 5570207763) (lf 5570207763)) (node (lf 4228210715) (lf 8043735279319965663286) (lf 4228210715) (lf 4228210715)) (node (lf 6241869909) (lf 82472499068936) (lf 6241869909) (lf 6241869909)) (node (lf 3211559) (lf 882809992917844030) (lf 3211559) (lf 3211559))) (node (node (lf 120956615032972) (lf 1143997876691861528) (lf 120956615032972) (lf 120956615032972)) (node (lf 42336097181763) (lf 8265096218100487585864) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859747) (lf 8781343810401557757964) (lf 1859747) (lf 1859747)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 900803497418096664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333091880732491784) (lf 954873077803057192) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 100344827939109294114897932) (lf 1103472077786349576) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859763) (lf 7305658333195195957270) (lf 1859763) (lf 1859763))) (node (node (lf 11610988677) (lf 864791193073483830) (lf 11610988677) (lf 11610988677)) (node (lf 11215908654132681342992) (lf 918828888695078956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728707) (lf 134702523793446) (lf 1728707) (lf 1728707)) (node (lf 3227907) (lf 855785095276511268) (lf 3227907) (lf 3227907))) (node (node (lf 117108257235091) (lf 1144030862645379156) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228309039) (lf 1116992771199893558) (lf 4228309039) (lf 4228309039)) (node (lf 53332690034767) (lf 7231871349203642138632) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211569) (lf 122058542137406) (lf 3211569) (lf 3211569))) (node (node (lf 10671579287) (lf 8043645190834743672856) (lf 10671579287) (lf 10671579287)) (node (lf 954875284611965122) (lf 1144024264971419720) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15504007367) (lf 7010528436916257636364) (lf 15504007367) (lf 15504007367)) (lf 3211615))) (node (node (node (lf 11074117765) (lf 94567060045864) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 116554944118824) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376005711) (lf 1103478675124649996) (lf 6376005711) (lf 6376005711)) (node (lf 17114783975) (lf 7674755344256643710998) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695889) (lf 105559827677191) (lf 1695889) (lf 1695889)) (node (lf 20669825044) (lf 9150593961442522431532) (lf 20669825044) (lf 20669825044)) (node (lf 1098995421161226388) (lf 1103492971191943216) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195149) (lf 93469628776486) (lf 3195149) (lf 3195149))) (node (node (lf 12282175639) (lf 123154362826848) (lf 12282175639) (lf 12282175639)) (node (lf 1144019320927797406) (lf 918839883811356736) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14967070879) (lf 7674701293364533772296) (lf 14967070879) (lf 14967070879)) (lf 3391803)) (node (node (lf 12013838499) (lf 9371864807339775852568) (lf 12013838499) (lf 12013838499)) (node (lf 15503843527) (lf 9150593979034708475980) (lf 15503843527) (lf 15503843527)) (node (lf 15235375275) (lf 122055186694156) (lf 15235375275) (lf 15235375275)) (lf 3424615))) (node (node (node (lf 40134926016521) (lf 9328951336) (lf 40134926016521) (lf 40134926016521)) (node (lf 846773498580123788) (lf 1117019159478976552) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714439) (lf 1103472078725873686) (lf 16040714439) (lf 16040714439)) (node (lf 2105565) (lf 11006148640) (lf 2105565) (lf 2105565))) (node (node (lf 2214731785) (lf 1008916276754251848) (lf 2214731785) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 9371810780636921724982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 1103496271203270726) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 130853024677926) (lf 3227927) (lf 3227927))) (node (node (lf 828746454143238280) (lf 1117019159478976523) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4765294659) (lf 9150593972437638709312) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942032) (lf 6272568601973985820684) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227975)) (node (node (lf 6778298373) (lf 9372062965723380514840) (lf 6778298373) (lf 6778298373)) (node (lf 14027399365) (lf 9371954912317672259668) (lf 14027399365) (lf 14027399365)) (node (lf 2089199) (lf 7231871355800711905300) (lf 2089199) (lf 2089199)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 83571943604235) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 1116992771199516712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 9150621011627589025888) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 114359142055956) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 1008900883591462956) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 9371810775139363586092) (lf 16040452267) (lf 16040452267)) (node (lf 15101206673) (lf 1103475378200330276) (lf 15101206673) (lf 15101206673)) (node (lf 2105599) (lf 7231871364596804927524) (lf 2105599) (lf 2105599))) (node (node (lf 10403094675) (lf 981901276059746388) (lf 10403094675) (lf 10403094675)) (node (lf 21072527386) (lf 9150539923744552026166) (lf 21072527386) (lf 21072527386)) (node (lf 6241820749) (lf 747672307484590088) (lf 6241820749) (lf 6241820749)) (node (lf 3408169) (lf 13154844740) (lf 3408169) (lf 3408169))) (node (node (lf 120958896734348) (lf 7822194189957278826520) (lf 120958896734348) (lf 120958896734348)) (node (lf 55530505183301) (lf 9371900862525073948744) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603340847750594628) (lf 891789696731185164) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3375445))) (node (node (node (lf 4630585349) (lf 981868287690473479) (lf 4630585349) (lf 4630585349)) (node (lf 10994466657705893576714) (lf 1035937872303685672) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713566560397) (lf 134702523547656) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 96767089967126) (lf 2007253) (lf 2007253))) (node (node (lf 139275) (lf 918834384642424843) (lf 139275) (lf 139275)) (node (lf 12953460911) (lf 8265096202707324796972) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 1103492970520854566) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 1071957877390688292) (lf 3318163) (lf 3318163))) (node (node (lf 117108257235077) (lf 1008926169741606923) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691372719) (lf 9372062982216054931510) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393756454942) (lf 8191102041038283653128) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375413) (lf 122058944790596) (lf 3375413) (lf 3375413))) (node (node (lf 14966579351) (lf 7527172385566955733016) (lf 14966579351) (lf 14966579351)) (node (lf 954875284410613892) (lf 8043735291414593568844) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577781959) (lf 7010555458514021908492) (lf 16577781959) (lf 16577781959)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 105562176487464) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292748) (lf 1008926169741606952) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731147) (lf 1103496267310956556) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 828752501724708890) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302663) (lf 1035933476472012864) (lf 1302663) (lf 1302663)) (node (lf 1396149973036613654) (lf 1144008871808630828) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 14967005335) (lf 134703329247300) (lf 14967005335) (lf 14967005335)) (node (lf 3162383) (lf 855785095410728998) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 1035951066443415563) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223028256) (lf 8043735284817523802176) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114587295) (lf 107761266884616) (lf 17114587295) (lf 17114587295)) (lf 3522875)) (node (node (lf 15235080355) (lf 9150539907251877609496) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 1144026463994675276) (lf 40136939708425) (lf 40136939708425)) (node (lf 15168258218) (lf 7674521155976508391444) (lf 15168258218) (lf 15168258218)) (lf 3285391))) (node (node (node (lf 79791760605864921497911300) (lf 136348502523944) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 7527091331768779194412) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 1103490770423824406) (lf 53331750395977) (lf 53331750395977)) (node (lf 1810621) (lf 891806189405683744) (lf 1810621) (lf 1810621))) (node (node (lf 5436088337) (lf 1035937872303685643) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 8265042165009354391606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765561280206010400794) (lf 16443326538) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3408153) (lf 7674737340853250474026) (lf 3408153) (lf 3408153))) (node (node (lf 6107127827) (lf 1144050653854679160) (lf 6107127827) (lf 6107127827)) (node (lf 97322144410151951708749891) (lf 1144019866924908608) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140752589668560) (lf 7674521151578461880332) (lf 140752589668560) (lf 140752589668560)) (lf 3408201)) (node (node (lf 94569074278532) (lf 918828887084204072) (lf 94569074278532) (lf 94569074278532)) (node (lf 936859236700815496) (lf 9150621005030519259220) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114718415) (lf 7231889370199221420052) (lf 17114718415) (lf 17114718415)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p30646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c85e501985ba406285ec11905ba1ae2057c039015d1b9e06686e70f761f842f947e9845a1fa285dc0b104f51fa63f4900a8dc71b8c066479790021e5c24150b9892e03aa85bc10704f51b8e371904b00fd1ba637480cc8297018c0b1814aa16b412c3cd4f958dbe0332102c20504311fa67ca82b88e3b20243f486248dbb1b7438e50b380c608ac01e807aa163412c39c50af82c603dc1168281203142b61ad82b8a157159c2425033817609e280cc06320661eec38e82170022001480c503380c61b4c37d9032a1531bdc38246e1802e033437086b48ee31fc43b850a783fa0804852c1d504ed428e08e90548efb1d843be50a180ae09ac0ea81faa13f0414164504da09a072284ec2c304ed421e0b19086a137018c07780ab00fa426682586d8a12f04640a450959faa424e3fa874190121d02848c2ad06c5423e02d8057033d4236196835ca11704a40b95089902e1d5e4048756a10f018c07b81a503920524833c6f70e191cae3ef872a9fc7419c3b242d79fc60b5a36ec7bb0db94216082826f0591420e3fb8766a1030cb4823507f852a087a83ec66720f719cc3fa8809100d41e63a287218fca1c8283bc2d30e921db43ff8fd4a0eb40fc1695073894a145c7fa46c58d8a1e9a838c8170f5b20243d64fdf8c8e3f7a7e5c6f70e511d567e587548fef1fe43fb506f8dce0332836c4990b0141ae7f190648f4320243d05069902e419e4048757063541960af82d2a0c70d747e8cfd10ea9418624a861ca0bf06e41ab505d86720c6a409c81510263f9282dc4790ac141660dc8198a0af015c0cd505580da06f4177815a8e4f08fc06686e10e4d414e32390408113040c044505180d6042c1fe8090a09f070407547198fe21c62826c70d20971fc4367503d80ce08b481e504980ca052a35cc0650d71411e1688fbf0635411640a8754a087039c1ab504185a240fe7f186668e6f1c9c39b82b4a07b00ec03d47418e820b4236bc8030dad1cd639a82b49ecb18943398f650fcd400e801868a8d931b24409868aa0771684807c625201e1f1a81cc09900ce074481a823f0ef71c5c360c8030e4d1afe03390348d671df406686c10dd1001e38a871d0d661afc365877b000d40de37180cc800f001c03f47778fe21dda81ac1d1043140ce03d800302911cde4018736a063028c23380eaa05f40bc066502da05a033237bc7f10ded40be37b87f10dc540b63728f8d02911ae606686e30d721bdc0a742b7819a1b9c15b873d8d7e1cf2003c00707911bce40086f2a05701342e4808ca03b019480e502980ca00f407b8163201301ec06690090d95409e3ef8706a02b405438a502583560522811c8010e29408603580888e07200c381477390021dca370c8030dc11c2638481caa03f034c164501d8232406e06686e30d721bdc0a546f98df21f7c38d5019829201ec80bc6f3202b200436550138e16404640186eca01f20543f3500d8d7e1c72102c71d019a1afc37341fd83fa007c1024187813e061a805c1d1042d061e09081868e6b033439a900990021b7a803c0d301aa0d5a047c06b011d0fe602983f8a00b1a24801c8130d9220164028672a003027c0c34fff878613aa7adc6431eb50d4623a8576869f0d44072834e9ffb039c1a94ffb8d3e17f434b47538cc20c0c0ab82cb05f50ebe31f83af0a5e134a363c6c70ea53f7e18d8fdf0ea93efe7df87549ff318fc3374ff783ba077c31d4fa5864614cc7d24ff5899219a63d386690d8b1b143fe4ff39f9e3fc64098fdf8d923f7a7f7c15705f93fb6059844e9fd719143324fe989923f9e3d386c50e8e0b4a7f2c6430d153eb67d687549fc71fd47f0c8090e811b0e3fb86c30ece0d727efc7f30cc93f76154835c9fb704a41694fd98caa18f435483050cdd3f5e3e186c50ed20d7a7eac6430cd13f4e0eb80369fa31b243b14fcf8c961a2a7e6c1c506bd3f2e364876306bd3f261af82e31f8f1d8c3a5c8150e953f162b487a110121efa7e1c63f095a14c409e84d48e871d0c1af86c30ecd3f064098fbf902a1cfa7dec5310d013eee1698f898ce63e243a14fb98a4a1a027dbc21105c11fae3f586249f6b125c30e47a38ff21e8a7d9c64f0d2d3ec602d81fe9f5f1ecc3e2875c8f5720543d54fad902a1fca7d5c6c30e9e0b8a7d4c7f90e853e9e16382bf01d53e96059819a9ed318a47b44fa386461a027d0c29d048d3e7e292841508913e762b487f70ff21f027cdc64b06620b827ccc06b02120222276c38909d93e5e15a8f958e2a200439a4f938d463e4619086809f1f1de47c6c7df0df116fe038846f0b6f0f642db85bf0c753e2e33987cb1f131fe440541d783ae076431d4f8788f203aa7c2c62f0c6a13a27c1c5390ad93e06295844e9eff01ac1fe808c9efb18f4327866e9ef701ac084808c9ef301ac1fd808c89db028c237841c89cf13b431884e69eef15d42b986809ee7028c1c18f7287db11a403883ed07020f621fcc06b02160fe40464f7588d615821f9c06b08d20fcc1ec4f738872119c20e4f718ce60d7440388090ec93dbe2998f6d864a1a027b5c62b1ed30c8c7b3c5330d013d9640a88049ec7076c1234f618cce16843fa87c990121f227afc52b0d013d7628a84fa8913122424d80ea9eb7199c34487f31eb320544094f578c8e19a27aac4b1096600da7a9c32906313d460ed829b044d) (ReplayFast.packedGroup 6 0x45d6193835ea2e745c43388659012e026c04a809912d6178c2f28917115617dc19280bb0d2a1a5c3408c5d0a6a0c9c20a831d12921d743d984fca2e3025c04a809922e2144c28d892f0c7e1a0419288ab063e1d6c399826103da21f28b8c097013245be4029045063d45b62aa8698a2d717dc34b516984c207bc43e516788d6127c07551658d5e1a028b1c4a509fd417e14e905ea2c3026c22f87c4a17f14cc7d28323217d457e2928510a2bb016c10043c987921e5c03f515b8082019407880ab0fde456637986d4a2af163c2ec51558a5a067a8a9cf0f22a30f7c7844dcf9baa16bc6e7457f8aa612d428545798afe19dc2bc5105815644140e54f798212014c7bc514f82d6056a8a6c35b034e402a8a5c1b105ba05228a4c4b50a421504285473784961cda8a3c03d00fd43962cb90e4a28b09c434051438cb61a528a0c54b0aed0e2e1c6838b0c75425e29584488df30b7484b86f9042d44fe23483d8a27b050c89dc531033544e625684d2a26f129427c5135839a42cc80a8216a2671ab41b7513187de0f62897c4570f8944b603681bd01d50dae1b58680a2571964350854b0d3144a60df815aa24f185c34051258c221a02891c6070d29448608490e8a23f17dc2ee50e9809e43a288ec5150fcd446e22c86dea23316142d2511781d2128288ac6a30d2d444e0e0834ca22314bc340461b8c361a02864c29703824322887c1c11f0d20460e7823f102207e2886c58f0bbd0ebe25683aea2170ddc1e351098bf203aa883c32504f1441636b870aa2070e141de51018a3e19ca7c3c2a51f0d43fe339875f063143f616890fb9f7e0c6287cc42d01593dfe0858f7ea1ef00d410050f585a23f843b2835ca1e74124878cf8d0d7509ce1398680a1df020481cd0390d9543b601a83baa1d71b4438781ca86d30da43405067a0ce4122384c7c50e1143a60b79020a153412485481808be31eec2f850afa15e0d32873c02703f5435e30a8680a1970b6c1a650c3a09601fa85ec38107b142be1528694a15b196434a50ab837a428e08e815aa13706ac08c9048a0ff0104055504d8d260a941aa414b8dee052a36dc11903461b6436d86f70e1e05240e482db207b0d641a650398de6052a81ac381077940ae37b90488e6f09fc0e78737047d40a6339876b06bd0e161c383850c7540960d787c49f4301ec80b8fa09efb1a747be501d8d4219642a586949f2b0b8440ac74b0e7d204638887288e2f1c5c407c6d701551c6e38d8f8d029d20360b18fa085ff198418042f785ee18cc17f480b835e4072102c067040916de03885b68fd30a043f4400780d2001a404c1a5205116fe1c485be9007115c8554801850642b23fcc28d21791fc604a909a8fdf069486b47eb80d640aa3f2c0712195052e0d2814a8fc7069485740af812a02ba3f0c287207101fe031807e80f7018c03d407d80c601f2040c0630101085e0338216847f026411f4181812e06021e4c069079102ae04a80aa8813026c20443c780d20f1a1e6c06907990f2e03483ca8437019c10d421980ce08620a7c065029d0536032814c829301940a444078136101a056c0950159102e04d840a8fbf1fe43f547d78ff21f5a3a7c7f90e9d1f2e3fc87ca8fbb20243f7479190121e4235bc7f10d6d1c463f887108ddf1fc437747c590023e52358c8010d611e1640087dc8edb20043c2476b8eda1daa3afc76d0ebd1d263b687488e471db439147c38f8a1f0a3d9c7c50f651e9e3e287a68f2b1f143ca47838f8a1e0a1bfc7e506fd1f663f287d88f271f943c947818fca1e023e6c7e50f991af640a86bc8fa720543e947618ec21f8a3ddc7bb0fc11c4e3dd87128e1f1f7c38746b590061ad2339c8110ce5201e40786728fdf201c33947ed901a19ca3f3c80b0ce518963f786248edf1fb431246bd8fce18921bfc76f06fd005e35e80168d771aec00b46b78d6e005a35ac6b5002d1ac63588016a01703dc031904c9ff3019c8614fa1823201948124f7b820601348104f6380de41fa7a8c6531ff11c960508fa0883b028c20e40bd813a02f210fc06f043d089e0378226844701bc111422180de0882112c06f0449091e05082468e2b02847b144d58c7e13521ecc07107b1056e036815a811701ac045409180d6024226dc63f09b5135e31f84d689a718fc26944d98c7e1362046c06b011919be31e866e8e0305ac85146ed80a23dea367c06f1ea112ae11680fd0346074404b828100ce04540b2803b207a1b2c36686cf1002200c3f886b10e021c5439286ed0e1a005c0c09035201608fc09981cb0b1612ac326824f0a363d92826d04d00f543962ca80368e671f9439950e381f240f2870c32104e9065e3048680832b065c33f8194811301340368088a18b03f48625097835a019c16e9096a1bf158486ec4b50a21436e2fb872b8d3e1a6a383c72b0e0d1e363b0878ca1b3200438050d78226057c0a450d5813e06ec86450d38b9a0c322dec1d3054601bc2de82208f73074c100412782a2049a372c3d309d5033606686e50fbe1ee429f50d180d6014404650cf88d61872866c6e5019902260b68088a1970fd404650c9821a431e23580ea8de31f7c37850c586b60722082c0eb020a067a3cbc7730d951b7e06687970dbd1fa603187e8a1870a1c80547758eea1e1e4018786a1830b1407550bf81d602740cd50bd835a)) (q (ReplayFast.packedGroup 6 0x5fc05480a7047608f420148838a5e490a0ffc1ff01460274441913a9c9b0c9c49ac6571ff5220e05180a10c1617720ffc0231afe2424441891d126a22c4017801b005a25c41df81ff074607bc75c4d7f921247da6bcc1ef0b4d10962128d7f084235e2212c42508523932917c52b245d123e24785808c4b1894925c7a7098d492604e802b0036027c0a1819c91131a8c340402380462222922c53124870c8c922513b8a66112a011c0dd01b60364011809d013e0c8c0cd8195217e144c09482d30e9219cc487c5e7121d228e191809d013e44ea44cc5e90d11222644492491146226248ac5211229228e3238323240e490c4515249911214c404e809f06460674923c12924733d5c901c7f5227b3f841694909a27a480c484909d2471491631f918aa47322243238323240e48e445188992487146c33287f50f42027404f819b032a149c094922b113949062f188a8a47f027400d80a1005a488291ec09d014209da91dc7cd0e894276190909ca473027404f8531033a04f418852078646481a91bc4ad0dcb197437252358a5246b2370c7bb20dd10167d482d08807100c20286e0921344f44844dbf84a2092c6df4ead9f120b426d3cda7049a3ab2918c1ed03ea21da917c0a3013a125422549158146027c2a2850e921f179448a49098646037406d80d90046027404f8311032a066c85f8129027a144c29382d30e8e1d243d3922f121248ac487513d86120c8c89e522f8bce19ca915c4a50991486e051809f0a4648c2901d203245e48ac90d88b0a4570274016809f04923ec40ca5203813a027c91588b1245e144c29885330a4e24d448e8951246a480c0948194a407129490152358bce10d2919c7490f5144f604e802b0036027c89e8194a46312bc288522f864648b604e809f033548ae1919229813a028413c5227807201ea912c6a30d31488e3529200a443080413c521f8fda1f342cf521d803600b4100521b8cfe427604e80a12139486605180a1223d484e3239212a42f1d5c3a64fab9f56206290ad21105c5484e171866524231b1c3ff520f8a9615ea906c53909f5482e191836ea4131d043b25207813a027c296819aa40b05ac0ca5203899a0e8c4b852018ca619ba8ffc7df103147f619082c306e547ee21a84c6a3f317dc30e51f78ca61aa433751f58536076c11051ed852a47b28f9ca57148a0e7c51b425b9fc21f7412d82d8a3e3411418c51ef83c2078c31d51ed83a608828f5c3250f611ac603381cd0d6144c61c09130a3d3117c1bd85af0799479e04d845d0f893ace07c80fb1d6547963248688a3c70a4c13281d5048d204e40987f2a3b701b48ed51e1884a10846b651dfa0f63d5a8eec30b0cdd476e03884e6a3b311dc34a51d780b6050a8eac5c3044d474e14b82c8a3a3093440790e2a39f1f0c40351cd81f642ca8e5c0a1053a03aa8e1c2970699048e0919000901f203c366501b80ca406a8dfc05f0401469e02f8036a2f7164432f863a9e170de41bb8f0a886311bc218502f834a40bc0a6517183720a741a647c18a361f042b451699f521d9a7f9c3391fe540ee29980bb033d3b7e14b835692ef25dc1b9497d9eb21a1a4bbd0c90b0125ae1088ede92bf16142d049498b0a40ea40dc7c3103524be296857a922f05946ac48ff8d521a02455c5290d011e3e29484d284bf097c8e185cd12ed10ce2f191be88630e241ec425fa34e097a1e0c0bb04f50ede1db80210781097e47f8433125e097c1928431122d097e47f8433125e097c4af878f1155245e8e1897711c318f443ec6a50d011ec608380bc8f1f1e3c4b58099012a146c3f6873322d11e3e2f2896a84bf23fc219892f0862470c4bb863d0d4e1a0412f83251156179c48b8411892a160212fd1c312ee23fc219892f0136025c3da91631292097c2088916886b1e9c40344118ca612d42a0914909ca104420683d884bf10c412f809b012a0e7421a919d0f1d097e33891c312ee1a9c31e809501321a041929181064622ac3ad88e10e66097c156887c886310c4296895e8863144c8bd8513013602543d8879312fa2524292891708fe0e74218497d8f5e1e8c28984a5098e0e844b54433a2e225f404b809b012a471c4a491ad0a2614bc294891712be11fc27e87b10f2610cc2f1896aa39314e428a856aa38f148c25784d4a38b1fd47ea51c3a3561fd48b88fd512f947063d087c90b3e188c26351bf874610d28dec4af09b146ee196831ca373055c8dbc66109dd46d633082faa36712b426b506d8d5641b28d8c5350d0d46be19882e2a35b12b426a51ab8eae46028d4c4152291469e09491a5a302468e3ac8fa905a546863558680a33f1ebc3fb8666a33b41148c0519b8a6a14328ccc525082a142a8cbc7bf0ad14656330815709d1464e25691918a62134a27ec53909f9463e14e8352a31b1fd4332518b8d5a1a023e0c7bf0f821e843fb84c90c4219928b8c69f22e146260a084d8a30f11ec2b45185899204a40cf5183896a1432860c2bd218145c68b887b58f6a1d7c8c0c09701320c7a8bfc4950af9458e28b9162a2fb18042ff80eb093e15f28bcc60101d545ce841835ea2e345c44af854b22e615ea8bbc13d09a945ce04b809b0a2614842949176a2e345c4338917322f21d743d9917b812e026c298852722ed45e632c8097013217dc34b8327063945de4a49163125d) (ReplayFast.packedGroup 6 0x231e25a84f100d6231c2838d691a3a358a463c0e101be01c4036806b1ad613bc2d786610cba0d546ad88c69a3b0dec8f48775080d346e33587f31eb234661968fe48ff3120423e83e1251219dc356869f0c121b848c180df01c201bc036806b1a2e34f468a8d1b0cc21fe41aa8d588dc3038c06f806f00da01ac03085611a7e34646b5828f0b5e4a3468e809703561b82944d28900d60f741f08d5ea5370dec203528d81be00948005289805200641ed83bd07c201ac9548d5125124a2e32c927aa51318fc46280e301be34542b08661238e148c3408323027a0c3a943c8ad03ea25b2901c1f105a13c9e901866a9e3707d42f285a69bfb1ab47d14d4d9a4235321e4c51b0ad5005600a8005079135e62f28d789bcb050c686c06d00d634326edc5152005230646088689a430f841f18f1a92fb1b2c3b983c6918b376c6fe897d118a20da4bec97d1fb237f42e588c51bca4a22462cf271a422312793cddb24e13bde09784ce92fb25f46fe830b1ded25f66fe88c51bb625f49438d218032009c70f822b04024a324bec65500da009400c882912fa38b40b08f26918b376c6fe806b1ace348432988c51a46173493f48c580d6009400c88c5105249ec0a18869025e343a462cfd900de01ac69e806d1a2e006401382011a5e08a46a483671ab20b740f888c49bb737f46ed865300e201bc00c802725360f849458ef1254e20a294dc3db00e201ac01480191ac20f7494d8d5ea55301c40358d6707c23d12945c07100da0f8472981631d2d3c9e9458dea9def34847934dfd9bb6476c329927b1a420c1c6fe886910e649c4038806b005200641ed83a1077a357c1f08f389bfb01c40378019004e3bdc6fe83e11de24a9e11582011d9937f6037806b0032009c69e82011a5e171c6fe4ef780de006401382011dee3a8c2e692a583e223e2950c5c711f923660f888d8a53b01c4037806b1a724a66750822f1db54a46038806d09d549c62e688629def171c2e692709bfb07c4462821112d1376e6ed9291060e05748ed8dfd0b9a3bda94bc2290456352294ad23b05a13bde037806b0032009c10092951a7a3bcc75186190c1600f49218edd1dee08bc07c8285253e01ea94ac019004e194c10085c700d64a5c94a822b25314a560358d2f1d9e08b494a529780e2216c43d8215252e182c9518619253a4a8478752a380e201ac6b485af1ac14a8600c8027040201c407c929d1d9a490c859929fa1620ad294ec863005200641ef85af1e824a6e93d83bca52f037c038806d1cb23d0c16e85af1e6a41347a75291a5224a5a68ac0e301be01c40368d150ac14a5e414806b252e4a666b2806f00d634f400c80270c32352410082291a5d4a5e4148019004e4a24115822d252a080476752958032009c30c82011d694a466fe806b0032009c1008e1f251a4a446b28d2312fa08a4949c6191a914a46036822b10da25f42b78e2d0f7e058489e528f864e0c02946c06d00d638cc69781631ced39f6329927a9c3f01bc036806b1a7a38e40b18e7c9bfb194c6ed806f00da01ac01280190612387c69e8e39251205846fe928ba4f6050a944c82900de00640138201108e07c475152878b9a20da93dc07100da12b427548c1925a08444604e1f9bb6387c036806b1a2e0c141848071004a006432984eb095a050c68785c71bca3c4e0af8d229c3f376c182830900e201b401280191e26396432984eb095a050c70f81610b8e3792789c6a901c60344038806d0b9a12843298f6b09d538a630c8f129bcb20a493d88309bb7476c690c0e301be01c403692010d3a15843298d15896a13aa686cddb1a423434036806b02be3452690c06d1bb601ac6904ddb9bca058c0b28dda9bcb37940b08e288e371c6c10d4d25804a00640a14d1180da01ac68c8d2502be34426adc06d00d6346416e8d5a92fb21b40e2885e8f7b25f43de528586623f3c941c35d25031dac40e503b864a40ea93fc8f7106e0714467527d82c605946ef527b8422213293cc5310a660ee293bc5270d0149d6038806d00d639046a681631d0d3aae116822b1d5549ce43192719176084447e526f80e201ac6a6822b1d753c0e038806b1a9a08b4781526d8032009c100526b80de01b41a182f6a44319f4910420585020812003c00704313f260d581ad1f9149a6293819ea4cf07341478218a18746440a1479ba1861e6a932c04d0206022a3c4c7710f1111de23b83d8a4c71a7c8915261887e0e0c20e525f8cb61a5a282c50520011e2e20485ef0f761e2a92ec065036641ba92dc4b7072218ea92cc2870435495e292840d0afd42a60d5811902be42a292ac10301191cb611f872d0ec217ba370c6e10bdd494e0e29251a2e619aa927c5d10c75483e350920ea49b05ec18d524383ea07b443952258fea1f242cf510d8bfa195c34a4ffb895a3fa6330863a9107178c4414f918d5e3e4275ec04f011d3a961d08e5f0996188c2d2923b05a5397e3d48da58e920b526bfc6211fd12476296857c9213196c1a1922491070e7c2cf44c58c4613142d24827882a11323cac7950f9d100e33084e4847b145429c84f884070c9405d827683ff17940f782ad04c505fe198835e8153028c050910c814f3f8416a4023804635fc48481ff1106247490d89511162209c051809d0126006c050802d013e25c410181f51cbe369475e8ea502fa))) (q (q (ReplayFast.packedGroup 6 0x3854410903b031a215c0fd82471c3612ac76a824b1d4112ae03892431cc212ac7534e1b80e201bc0368edb1c7a3c1c75881131e161ac270ac67f0cfa19e41398e0084e3038406882709c033804038929d1c2708ac7584d138cfe19f433c80e101a201ec68982731c260dac1384e139c0201c470d4de18c121344709870d1c2a412c0b2807100de01b46f08e371c43044c8154de182ca03dc8598e21092a14b43558de09c4301c400c8027040232a270ac4d102524554385c60909a2059407b803b0e1a412c03d870b0dae01c433e867f1c2a02ac1248d131c2e38647008e1ba53a42cc7584e198032439a70bc0e101a20dac1644e1580e201bc6d890e30c323702709c5630c1213440b280f70395101e2b384069c2302640e886b49bf301046fbc0f1015937a629891ac8e0b1bbc3824cef805200642948df684e70064013827303f531c60b18de88fc7196442a436d81c203441b582c90c2e45121b5c36d06d5085e0e682168d8b1b1433547c58c7218cc27744d189a21b7629a91da8d7f038406f86af0d420d52001c0f9045a0a043e2901b0d96000c03d457587c23c922b7ccf707c633ba268c3db0d7e1b742ba86ab0ade0f841ef84d10fc618642c044d189a23cfc2b98f3c8fc71b7435585810dba15d42b78df907be038406f806f00da31c47488f1f1c9e3bb48a880f702c606943f1822d0502406416d8f2d06ca0d326f4d0eb00f531c66388de89c1317940fa82d91c0b48ec2d34df987b60f7c8d0896592ca33ca2b7c6bf0dba15d4355856f00e20f6c7a183e31bf23ce22b7c57500da01c47298e9702c603dc0378ef10ade381479c803f1c1201ec116861922a5382603680711ca63a5c0d2816301ee43aa702c47b072a0f9489e877e9c0708ac89a4e01855208b494e4dfb9c523d322bac6dd0d7e01c403585751ac201ac1ed8d6507ba37ec6af4dff8d5616026fdc6ab1bf1204e4098fd49bf31604268c029003213446fbc52b077115d636e91db18e215d26f8c2550e6915d62ba857300e201bc036806b00c235846258d171a7a348c0d28de11a1602540788de91abe0ddc30c860b1a924a8c6b4828108c611f26f4c3db005200641dd4de1803247ac3404205845208126efc4ad0f1d31c624a86dc92cb00a400c863f077924f601280190c7e050a491c5172455230e74683e11d1d1b766ef856f00d6248c36e88c31abe0e844ab48c380de15bc4628961124601ac36e8d3d00da345c6b38071072a19ac3fa87f30f423d6426784cb0a2e128c310893d0aaa13ac4b2866111861a2a36ec56f0dba0f6c68e83df07c201bc79e8eed0c32379c8a846dd8ade1afc038806b004e31c436e4ddf8ade23144b0928b20ee2592698c2dd1e5d31c66b0915d1bc23b3236ec07100de3bc235fc0711c32377c1ef856f07b631c469886dd0d7d379e116886c9a630f8469848c385ba230a698cd3100de37ec6f0c22b10d931c61ed8ddf07be0f8471292350a8231c401480191c220ee4222928d0329377e0358d0e8f83199435e87f28adf01ac2b1856f0f82343a3bcc7790eee3e3481b800b20911f062b187c09bbb1d1439082328f831f042b7806b24da34ba692c6350c5e13aa3e0c0e301a20f6c2b78ddd0942101c46287c11a4a18fc29790d722720e541928ddf250d1f062b78ddd0c32101c462813d00de01ac69e8d4904521f026efc66b07d61e0c3fe4ddd880e01ac6b24d6f8a0e40022b7cf270add35b60f382d89ab716142cf456f8ade101c4628d5a9ad73cf43058f409ab701bc013915d10fe35066a0822b045e3bcc30c8edc9a833a8c767822d0c323ad2404c65d24f515be20383db118a038c06880711012385c250860b0ade386a435c52f235915be0388e170c32380c07c8d4103ce15bc435867f088e35bc13d8255115921ae0388e170c32380c0378df9045a21aa2b7c03d00de01c46fc828f083e01b46ee8e1700c219ac3fe87c30ade058c0d290b30d961b348b086d71c2a02b421e8d6e90d721fc33587fb0ffa1e043e183e50ad20e5428d851510d246f44354d4180de01c46fc8e170c32380c116887f1a7f424c3354809880e0f6c1ef86dd0d7e2024698d26d1be120260378dfb00da377c462822b1a623814410887f0cd618343fe8e230f86118c14788090add34c60378dfb045600f4710806d1bbe2314698835910fe19ac3fe87c30ade49f40d2900a9a6301bc6fd828101f20734115806d1bbe037c6f4927d034a1f8c859901905b61b2c7049023209a08642d78e2298e3347470746dd8052006431f83bd18e11afe07180d10942182c69f806f1bee384c2d7828f08c6107c35f8d311c191afe0378df70c32380411680f91c260a3c20f80e1004e10ec21e90d71ada0c941238dff049a1afc36e80ae9a7f10e422190d7064a038401382470bb934ee01c90089a630dec3c54d1f87be3c7268ec02900320ef23e0c87f0f8221a2689c07100de3b8430c8f02918f058c6f047f980e201b471581611bcd1e36292928c8dc3190c34346b3882a1762203c6b307c6101c1ed88c50dc109c613882c88dc301c401480191e720ef493d865d0b9d1ace203860980d601c46b044818176113a23ec6b30799101e240847f08fa0f8494486ad0c12185c34f86e10ff2231c278806f00da01ac0308d3f1a2635046988507050a34ec04d837b080e1e3437481a51a3d) (ReplayFast.packedGroup 6 0x1b7446241c9878a1344139816100060f841ef811300de18642b791511dda35ac871828108c616bc36586f30f0a07248a588130be515be1ed80e301a20f1425084d10252110c8d68d1c878b1344139800307c20f7c09483db1e7a3474036807109ce038c06f91c7251615821cbc17310a109ce2688113000604a41ed806d00d60e5c6918173034a09cc22a83c508b6359442690491ac6202437a814b107a1b5c6af839d009220ec6fb843d1a1509ce1cb806b09a204a40368173103e348c0378d3d0ade0b6c16e8d590c1201ac268812900da05cc691800307b635941ee82731abe210c67786bf0b0118260d2806f00d634f408986191a920a042bec0fd203515be40f81a500d6044c030856f205a03fc07e92931ac915be037806b1a7a0a041478d490c1a35a2255c69f0d01101e3e18768872f01ac78984d086db038c0688019088a12848f586ab19de1a021b5c71303f109c60d28113209109b60d481ca839306cc824414b8052006421c8f73238e0ee2013c1b30291000e30484d100e201bc0018e871cf6009c741814b04da07241378e75045603440388c9707b6038c1b688670a5a1284436847f1d2907260388c97039109b60388c9701a2006405e81c98a660db20a5c07100da38ac089806f1cf604a43fc803b07b6018401480191b3e0254077814b0db202ac0568249083e386473a90b3039a1b3435a9011072e04cc74684bf0771052e038806d1c56044c09487f900760f6c3778133097e347430c8e8d07c63a52013c4d100061824038806d1c56044c09487f900de39ec87186cb0d9a404436b80f900760f6c0308133097e009c74a814b1d1a0e741cc80ad1c22367c73f90a11cea1ac404d8823087a3a4a0a5c071005200641dc841f088a02b46cf402780e20f6c014801908f60f8c1de88c2800701c40368003004e052c0d28e5282971824268816500e201bc036814b1dde3944786811304d9052e30484d102ca03dc01d83db00e201bc03683e304e6072c386904b0dde07248718e3702963ba20e4c07100da3c1c71e814b9a3a044c25f8132804f009c30480f709a200ec038812901c201bc036827104e607246708ee11c82052c0d28c710a5a455493791652109072613882730c120f8c01384d102ca03dc01d812907b603840688071005200641b58113034a07241b381cb0e1a0b24377903b026612fc1dc8f3884e7158c20341c9804e182413883e304e613441ed836b0226059407b803b0252038403881c906b212ac25f85310266067c37586f1210a1bcc368914b21663b02255c3db09a2182413883e30006009c139836b022607241ac81a502ca03dc038812901c20344030802900320b24306861720760ee42b78f291e761a0414682dd08b214b48168407104909ce03883db00de00a400c8cbd04e63ba21b5c07100da00a400c8c7f1c9209ce93c91268393059407b803b00e2069484381c905ba1c3479486ef026612fc68e4271804e000c30484d100e201bc0368f211dde3944089827106b20d9c698908684e301c41388e7100e233dc06f8025224e149c800427180da01c47288165007609c403680711ca201bc77780f701c2037c06890b31d960b2413791e30492374477f80ab062e1b6c7974271822640e2136d03921c507ee292844a804f18242688165004e000c33f86790afa158c07b803b00e201b413681fb00f61b4438781cb034a068c71341fb86460c9407080d103f509b62a0928c804f000c0a5802709a204a40ca80270cfe19f433c860909a209cc136840710da38041b5827084db059407b803b01c2037c038806f00da3bbc7288e711d960694115900b1f420d6416d82dd069a3cba013c60900e201bc0c680271ba236c4203826d1bce3702136c06f00e236c433f867d01c203441b5886d059208ac1368da88297000c30484d102ca04a4038806d00d63c840b884071085009e268818d029618240b2803b0956101c03780711dde03840688027064a0c8c1238eff0da60b2478646d382ca03dc01d91d08957069407b80e101a244146388249064607ee1648e191c01052e038806d1c8239446bd840701c201c40368027064a091c44f8e3b049a094425540038c1213441ed80e301c2037c068807100de01b400181a50346069c0d48e411c6e389c7228e5502964a341b283530a8a0634250841f0da5052e00181a500da01c40d48e550346389c63f8f7700da01c463f83db01c60344250878d21ad000e30484d107b6038c0688de1094207ec0a580030e7a14cc86b473d82521c2e33d819e8007038c06883db09420594038806d00c210f422390d718fe33d404d86190c16335467d845f0005052e07180d107b61284304807109a201bc65e814b1b62111c86b414b80da01c40378e370226038c06884a1083e00ec0a541fb87b6038c0688de10942107c30484d102ca03dc01d80e101be01c4037806d00c207ec38586190da638dc6d88edb1bee072436c835906b61bdc77290cb0fdd1b4e30c86d324da3802369c16501ee00ec07080df00e201b4030807b0d961b3436986f30dae1cf46fb8d7b1b821fbc400828105720b6c81e8dc6829737dc0a586d8895719fc33e80711c32385c75841fb81c603441ed8de109421824268816501ee00ec68986d10e1e07241ac803b01ee059468986cb088a10f409480e100e201bc00c802704e2)) (q (ReplayFast.packedGroup 6 0x2f9c28e8515177d2f9e5e0851917cd4836252920ca5d3191c17052e78a36145c60452e5855a0d72971c51b0a2e2daa0b8cdf702e120de0018836a5c314545f652df8c86191c3228b3ca5bb11c423990f8a5b73a2c79a85671e6d4b6604f809d03394b5e28e8515139d4b5634e91dca02704cc80981caa58f14c496352d189464b42941d2830d1135b60948d6ca5a73c1c1989282a5a33f6c26c52cf82f613fa966c1ed05a14b2e3b28362a593095416c50f98d3a43e216bc2d70cd54b1e09e84daa58b48ec4af52c383ea2b32960c51d0a2a2f3295fc1f503e2281295ed2bd0a3214545eb52bd981214745e845938cbe164c31d52bb981e145460d52b983ea07c450552b78fee3faa95ac07902d12476356891ca567477c59c52b188fe15a2957d2af16aa14645b552af8a2a14745a952ad97a6146460252ab83ea280a954c05d07754a9e0f68a68a54703f4102529d9eb23f3a94ccc1d0a3a2f7a949c05f00b61362946c33110254a2e1988f70a5132fc455f8db114a94a1e58b8515163149f655e8515157d49e60fa91508d871b0c333526f83ea496619890f4a4ab1f346d852438bca1f72920d24b0f9d48960fa81f113f53fb62998feca3fb145c28f8bcca3d304bc26451d58bc60e8c8fd51d18742131a8e7c05f0779471625291faa33f0e8c8e05189892212025e5c5170a3e146c5e551858a2e146c605517f825e35fa8b2c52b22fd458694a895ea2a307b452b514f9fce133a8a6c1f11419452e00f8f62a28b147c3f64f618b0a19147b051438c9a1af289ac3271fb9449e0f88a008adf07142b7511588621392201c4b5080544360fa9052a20b19741e984e4a1f3193c34a50eb88f617a430e50e782120b22871c1f505a136966d28672a1971f9c3e586daa10f04341645085800622ea83dcda50fa1419e15482749aff35fc83a5063896a46da826d1c1238940f623384730c3940e60f8895ea05f178c2684435886a133a815cf351e620f7479650199f16168280bc65d0c7540460518f5509a613541c18139006d3fee310868a9fe7196431d4ff18a5e0ed48c44fbf864223fa7d9c3291c9d3ebe34e8e389f43000c4824f8780062402467c003119d3e0e1988e4e9e9b0a740dc8352880f101c1b14f3f82f60c7a79dc0330042050a78ec03120013c4e0bd819a9e1b04bc1694f0b825e41ca77fceff0cd53c1e32583310d113c0e094817b03393bfe29987f50f42461277ad0c10c393bbe35186949dd319742e24ee5865a3f547d683189dc33ebc8b14edb8f4e1f3a76ac6570b893ac625c80369d4f3f043444ea18fea19aa74ac65309c93a4e39f82d09d1f129411e4e8d894a08f4321919e9d0f12e431d4e838c9e498a73fd1c10fe939ee29c88129ceb040436f4e7180420802730c6270d01397e160827a91ff18f447f4e59863e3efc1684e55a0c60c62729c05f089d39461d8844e9c9f45cc7ab4e4985862092722c065205d390618182f69c7b194c31d4e3b9cbe133a479c00311e538e632786989c6f07541004e2ba1121a22714c64320f9389e83d866a9c4b326c2b38d049c470c346734e1b8cba47ba3c5c45f0f1536fe3258ff29b4f36fc6d346f9851a1be23f4c0f90fd1219e04e8866904f14944134e198c7e3fea07ac0f521f113f628a84fc900703fc40147f180721fc2698c5151f0507760ee8d308ff306ec3fc44818a66120270bc6ad23f9385615191d49c270cc47e747eb82061faa3f7c0650fdd1f9608487e4815f03bc0574dd18b5e097a377c6a31ba114160dd85048b7316e43774e118d4e4802700c5e7248137ee34f910c9bef013492a4de7861247da6f0c69d1f651c5614d87149baf11e414f80ea84c307d41304dd18686497a6d8c1ef0bca257a6d4c295044935ee018801d040135ae32c91149a630ba41114d1d83a6088a689c38b227d001e07c800699f718e417e4cf5a02e01f200ac16500764532003c015000d33be23c81c10d26158264bc1d124b131fe32c84b50aaa1392638c55523052596350869891870e8c1d08a34913f2ffc1d18be0901f00e44074505824a1412433c06b02063e1a42bc4af0a19210e2c980368d6b190c35a48258d5a1872411c5bb08ed203e077880f00f5208609285092001207e94c822d1c2520061a9914306991fe623885070ac11e3609090548f0b165420985d88efb14b419291a08e7b00841c190c28e270474175914e8dfb0c8c378c6a306dd1bbe31786290c6a3fdc375c29504411b6e2f1859e89a319142c292250ccd01862c287c0800701b403780610006134436d8e3900d60f8472c86191c7e08b409481731c5a059441446db80da01ac68b46d38a66067a35fc517094a131a35acff10d0d08160e682048c1304a491a45f38d8619aa2bed00d043115be8e78570872f18ac31384ee86db06942be42738a6611320e4c69f0d29052e0e581a50226419a030c3db0392000c13983e107be018479e8cef1bfd01860e484d104e6058400183df0076044c094806d00d601840b9881f0dba052c91a854b0a8220f442a8841094a145c263879f0f5613e427d845b06f606ac82486f50dfa1ad43be83cd0c92163435e414b87b6000c1ef896509a204a479f814b06da000c1f084d1007601bc77a8dd71e9237ec04a837b21c61b2c358926d1da1072636e81c904e613440b0812900da01ac4628396878b) (ReplayFast.packedGroup 6 0x108474d5173a2e6199a8bcc5ff22f1153e2a79262a89b0d1c1a280eaa63f4c7c9e8544b8a723f3a72fc0b11cbd5126029808ea88f016402e8194a88b176c38a85c4a8870274051844ca883027c05185109d0f4ee474351b582ae465431c91b4a87f0cb43a1543d8166112aa1dc10301794e2e293938aa38b145c8e254398e061b328aac32322a950de0e08352a7174e2c288857f037603aaa1ac46709413b467618ed11da550ce25784b3200150c62988f5509a550be0cf819b023e475aa16c2cd200143d619690f4a7a74f4c5c2542b8c8650a60f39040a60b19849824127826a049a747c13d0af6065428284d48f471e8c7474ea7865a3a9c16842938bf60a4c30e54278bf6176aa12c1ed2129508e2a09182a843343c2bd541f827a471aa0ec60905a53e0624a8f80a8371afc54a520983da4822a0cc51f1d59505e125835ca82b15042bd54138bea176aa08c2d1281f092c18c53d99faa1fd47f0832d27b20b42a06c5e90a6a1a32a05c141033d136e0a084daa81308e418c53e184724f82a03c32d2411501633c819ea8070cb497253ada75a2fd428e8bc6a75b146c28f8bd69e3b3c741234f49a75a2fdc28f8bd89bd7028c6f54dc38a3629726ddcdbb1df2370c1288eb49d530ca418d4dbb9d52092c12a8dba9d5336ac1268ea89e673ccc7a45401865a0c6a768c6851da14ffe800811f0da53d2e549851b152d3cce7a586851e654ff628d8570a7f7079c16853f980b6067a9fbc51b0a3a2d429fac0cf01b60b2217cc2f905fe0c529f9c5351a894dee0c2937a9fd312d47f44299a1be143a07ac0e901e90a4e14982990bb54fc61498246a7df08445b7530b81a64c2a80fc0e5203d4fb69e091d281eb035c1644045808a03d29f5c1b70242056a9f4c1b9200137ae1c180369a2f107423884e69a1f14d440948c79a2e37ac4638d0ea7cf08ac8054e2d858609ea68bd3e71a2e059471653e782be058469153e58bf24f8e1c7841c8e871d0c168539d8d163f3c9ce53e18bd2176a9efc4a50c494f7629a857aa7b71d5c38e84f506354f667ea87ff0ed60d741258ee4a7af34548ed4e6b8542088272ece6b06b6397288ad11527154f5623a83d8a35f192c8d753d386522cfa9e8c32d06bd482690492e4902b0b4440a91aea79f060c28652158c8648547ea53cd8cbe4ee431d4af5865a2bd29e5c03b00f94f263558a338a5a1602510ca21065228ca2b7c51d0add4f1e19c83189d5707b472c4a0f86720cb45074d339a66349c7558e9ca78b07b41185333865a2d9a8c2d33323094f0e0e084e6a78303540698352a77f0bac2754e878cc23a1a9dec5df0bf6091a9dcc2cb27714dfe03780e126fd4eee1968f5a9a8b12d49c54d339a6635129dcc2cd006d4ede23584a0a76b000c43153b38546088257ac33915e94ec60c28510863b0cb4345908906394ebe0ab8172a75b146c28e8bc89a6708bc1148d32a7570cb492950118a6240429d4c66109720b3431d53a78a623d5401b813909a94e9629a86b4a747205c9d0c75706313fbe3308feea73f02ec89d4e2b865a38ac18e539d8c922cea76cc32d0631351676c8eab1a894e6e1678384a73301740a1539786722baa87dd0fb05a54e5629381830a214e4e0ac91b6a7232dc429c8b76a71f1d3c40c538da00206529c5c5270a154e26168832d21f54ca69948f06a70f08447cd53858cc213aa9c1c32d23c94e0629691a0a6ff01b406f835305ed4df6058819aa6f712f42865379865243d29bbc0b104ed4dd61988f5aa6e714b47c84029803200a40358071077e0ffa702ce0505a144a6275912909c94dc6001888ea6df279428c89d4a6db07d4570536b8a2e147c5855369852e0d529b3c33106b94d7e1d1935ea24f07d489353658d4e152c497536390323c1a8a0c6a122814d8629688e097db2fb428b8519178d2fb65f6851f17a14d7e1d08b90a6bb0e846bc517d8d4214b48be8694a6b714d436453598a6213529abc6ad06e14d5609484d4a6a7145c59153518d5a3e9c1b9534f88b20a2c866534d82523eea421d2950b4116462c88842a697179498c53498a36294a9a3c1f521294d1632587dea0e3146c29c920d20e23f3a9a1c53913c94a7629c929d0f3d4d0628d8e26a67f1a7c34c476d8eda1b5299ec69f0d2d4cee34f925e8f83191c3e05233a466133299cc3a307422e2a8c2d18517ed4cde05c86d2a29b07d48a652ab83e24aaa99ac1f508094cce28d851517dd4c5603c93151af14cc62989139072a3c6a997c1f5055a09726d2c51b025e36923dec7bd0ad54cb628d927ca657384c994cfc105a14c9e183866ea64b146c28a8be8a647146c28a8b94a6433f3498fd16905a54c7610885b2a63705ac0cc531983ea3ab28bac1c522e94c5e0f68a3ca62b1f3c3c183eaa5ab193c96a5313952a07bc5144edb87461afc76d85a6a62306640cd805502854c3e0978e3aa61b04bc8a7530b81ce12826b5c29f1ad54c260e289a0a60f12dc7f94393896e0f3c1c95305896e18ea981c39d08fe3f167e286be8f471ebc3d186bea60301640ce52ff825e4bf67f389228adf11fc2b752fb8a4e238297cc53311c14bde23d85350ad14bd60bd8198a5e704bc4914be78a6a1a625e5cbcb17cd19a632386690d7d4bc61ce86bea5df3e7433252ed825e2722975c4a51eb90bfe0ab82fe8773007c01a83b897cf)))) (q (q (q (ReplayFast.packedGroup 6 0xf748068c450b8230e414781cd043509b616182c5090609b23cec63d061a30fa241c01d026a4082136cc3501fe0b0c162801d00660094015863f057a09b43068c4f08b21e743cc8483083e0efc6218421188e11c4a5c479d985e18a412486d720fe30b413485da84db30d407f801d2042057462688030ace1e74387826ca04340848ac54f7a3ea47b413c51598c7a0c5461f414da2b20532a5dc0592975004e80d825b00260f1aa7acda90536504a223c107088e4edaa0dc5e50742506aa79c561053203aaa78cb2106522da2a77d225145953b62f18aa0880f0714203856aa9d7071498f54e980a60232a73c1090121539600f80350779405e2569016a9c714b48364fad9eae3eb47a95107813a0284883429981ba0364051809f053145062969140a9c345740ca5027a04e0602a6fc0db01b2008c1a64ddd814602842ef42d59bba0b52a6ec03500660b3aa6dc671294553662aa90ac8b7347d42dc85daa9af19ec33a8580a133426405754d5881e1762910c02d0142006c04e922100450f461e884eaa9a7178c94f54c981f603e466c52bf839a0b42953ccad0c32328287bc05f21ee0ef23cad2bf254e2b4a21bc5e3086e1e542d35279a4f218fca648a00a4f318fc93c54d18d8e1f6aa67c6270c5613aaa66c4eb299719f41fa87e51bee09daa64c1f11581531e31f8bf103e22952a62d2950b4541063229040a98752b44c347978f2e378aa60c5e5294d01863228060a01f403c2cf42198502086221fc43f077d52fe2c2921ea96b00bca5a448d8a9212342bb54278c52509aa5ec55d24c552ee31f9034a97303ac0dd948089134a4433d86750af616042a68488a96f07d44f752918c4e18ac94854b58cf618fc00d80a308960efaa59c12f13e5041633d867d020952c632f8300a95f163c2ed54ad83e2425298ec64d26394f1683c93c4a957163c30185daa0cf0ca47a9835d0472419aa54c63f064a3ef2a53c1f5253d52968e0918c85e718ec2e28ff705e543b600f90ec85e70a84179821ea91352248d654a383e24a7aa50c6030ddd3a1e7438036a93f19642af8698a93b0ce43238fb724223f52826c39d0a3e178c826549b88f211c48ab5499896a4f8aa4bc4ad292b19840ab84eaa92718fc2918680a92343e48648de08dc314e4370548f808203c405585e71bf1404e08981a520251e2633f8276874f0de42048789074d50ee026943aa91b12b48ca548ba46a14a4a44c05d09a5504e2c794129f2f09540798f96a90f1ce415a5485887a01543d85097892a425aa41c5f522ad520633e867b03312e0e5c1833915e551fe326821112b951f60f881ed150d51ee4b881f511611cee387873a9c8735440b18e42a8f335240b18e3e92ff25fc69754778646066a8f7d1ef048d51d68f78724a8e71abc2948580a8df0074a3754718132025c6c3546f80660eea9cdc03500664e6aa36c32526c151ae35385809eeb06fc7ba429b83b60a6c10f5469809e050aa33c46508b215a2878c06500ce0b92824c2e5209201948785465882a457aa31c2a304494d5e2918c70a5a3055c0bc529fa082187c421528181f24a7c03f527588a6120a824c2e105ca06c482451ffa3fe1a2a3dbc6590d2a1554381c471083918ce31c863309d114fe29f81810e061eda2fcd03d0bf21762827c497209d43be20d850aa18f12e42754fc186420b0c9ab4fab8aaa351240ac64b1029001e14080068d77192c7d58fce80970de402586ba8dc7018c3714e2f821601ac0e090c69bdb028414d80ea9bc7116c1bd83c6822b04540d1818083c7091c0f185d89a2337e48ac87ee9a1b0c0c9354cf58bee176a42bc52310ad2f9e1a1831092ff058c719497b864e2f9a474c0f900fd232e07b87ef007633d2464c06d1a2223246f681631bc523260b081651c5d22de28d8d7e90673f0416947e39c264a049e846dd88b2071c36f4361a5a20d843f186dd118a038406f86610cb223244bf835506620c3478c47e38ca623921b0c6dd06c10406080836286c34b44330865906c222dc6df88e886c3198407080df25a21f8c32c83550cba19041b08329065a232a1b0c6650ffe1dac3f9874b000605740358813119625ec97482e31ab241d4108811306be0d8487747e38cc221b43f192d11066198c037830f24ea197474481c511be517c77148338fc64b4441988130662198441847e38cc64b44330830f28c634343f154638252190483a4e4188021762264c06f00da390208dc11b02261322a30d02f108d517e2d786b4a8bb05ec82e545b8a623e8aa2cc52f09a54b46071865901be476c2b083230c4e149c8c552cb8cb201c403684b50aaa13ba4b0cf07271e3e6a4abc06f00da18dc31782fc91ef3f8435e87dd0a264b421b0c0f901ee0d82436c86d12ae258400185cd11ed257619482e092af255c965895d0c8a515e33394238fea4dee7f09202a64f079c11c8274a597000c2e488f68c2319e4308827a84e3057c1384273817609ca8bbc53122ed219e0e08866a5931a9c497507f81e241fa71cc69d1c7140b629094229f93149c9bd473d8caa1a9c993438f871e1cf240dc0652059202e0d18fc88ef3025c405425b80ca1de212cc81b04b2096c965481b8fba1f9c3b28fa925920d8a160c56910361a2a15dc2c1057603aaa2ac52d241d514e28c87e6a8a314a49074e398c9e1a541528e38a89f) (ReplayFast.packedGroup 6 0x252c16c4ce98cae193c2e74ce5882a447a671c051011d33860e0893499bf1aac7af48ab8d5622aa605c5fb22111e3e1d186da8c831e3c320901c964f0c940cc478f8c8a190c30f8c0b182a304453381f105a21d143e685a30f1e17245d4494ba476168a4a3c1f114cd1e3e1d0878f095a2fba320c6410c8619142fa8c148f1f0e541d0878f17dd19062fe8645180e19143238b270a9644ac1a58947129619048be4ccd83764002665d3b30bb53316357920a996f359c6b486851ab132ce53d83e31ac132667218e888e0f03f439a4181a78e417411f87070301325682e833902f6466c4094c8b86624b92644c4150bbd320697392e117e931f61b093d6987703f461d4c7386460dc2636c677280931ae0dc819498cf03fc8974c6380b237aa629c173061502ae01f83e301551e5e1f08c5280ff1e5c03f4c4d9fee088261dc285206d23a61f88431227e0e342ec471b870230ea1e6c1a923cd0dee1bd83cc8e331a442e9863a878f08b4474425b84b60f1a006c28d00191ae61ee910a85bb05b4048421b83760652008c1bd278500360d8806505ba003481b86b90e32004410d400d8016003438d43f3989a0fca62fc06b021203aa144c099051240da62dc385234d314e07d807e989f452c046472d85161cb23f0c22904961f82626c0211efd311e8d1831a98770fbc4114b83864a02c40cf4af58d3e03ac8bc90cf24c529ee53d8d5f07c23cf253dc3dd07be359240dc9a3101b179c4e848038bca178c55d47ef8bc626723cec35b1d011e6e1968a5c8f330cb45be478797060ca459e471796720ca45bf46f9865a0ce457846f5865a2e0a360c6c114f60ce454f46c1865a0ca454644f78b86518a228caf527a510fe7ab8b3888530ce457743cb8b0a16d218bc55704dd0af6299844e84df149c9e7421f8d3e527a0a4c5330891032e8f08e0e8187030c70e84291ae5030e21684211ae102ae07d879b0185013607e87368097326c161804b05b609b2025cce7009a012c313867d0c7a18ac1618315061a0bc417680ab02e6310406594f70b8213aa065c2691876062418b8c328157448463a91210c7a0b0c026830d05da0bc41248c83015633b43f7826904de1bd46658caf0d82073c144823e809b330c02680cb0586012c8ac81570f39032e02682c3015e05b467340af8c7a032a026d4cf009a012c33d86270c5a19f431e82c319ce0c54186815d060205246188c2d012a03c4916821f18921834627828f015d087e038862b219246520a4c04d19ce44840a4415380420f620a4c24901573184641915b18e9013605582690096189c31682c305fa01343ce40ab815609a4306821f0c32012c31e82c3062a0524026c04d299d05260ae8c311876312404c80ff015f1164722404d809a532a055c60d04d2012c313862b189e0134a66404b8c7a0b0c0a4804b04d2339c18a830d02ba0b6c05782ed05de02ac07b86190c1a054c701821f850e0a3c666415381ee018c6598c7902a633046628099034a3e349a7415398f21fbc4068c6b03123212055cce7058618f418680af05da0b6c18a815d009609a40a48c91191e0a1c70180fb015502be02582691996012c31e82c319ce0c540a48269061a02bc0a98ced009601cc31e82c319ce0c540b98189062e322a0a9c2db02ba05ac1788c6718da31bc63580f70512380a057c2c30c7a339c186831500e604a49d740ab8c323262025cc6100960af405780fb009619f40a4803d0c7a0b0c124815d062a054c05586d90eee412c03f822b196e1834a7b85c119d616a46708459079502be31e82c3015e057418a861919c902be02582490fe2087a025c67d0292079c13c804b0cf618f431f824907b6186430685cf0b5202bc62f8d03087e330403785c103b60a6c67b82db07be33c41db841f089637ac02e8c7319ca0bc46408d11193110fe077803d04561c5c93340af8c7a0f6c2e7860d02920b0c07d83e1087e02bc228815d0195114631e85cf2166330c2e08cf8815f0f8c1ed863f04921b3436b80af083e0edc679443f8b52054c6318c5b02ba1704629822b21664054933440980be0efa15ec2490fe1087e30c8c5e82a718f418a8c588223016431f811082a3108406187990f0e10220a4c60d195e18a413285da82230e0c21f40c3884249d2025c63d0586030c02581350629012e0a9804b01ee3252025c0250056012c86084510186047463e811f191206ac04b81531af6328c08880310cf619f415e82c3192a058c0a4819b04d233241a9834d0bfe0b6c675828b1035012e0a980c3023a31f402581631929012e07380c3023a31f408f8c89035635ec651815300c60444019801d006219ec31582bd02920704674850d1912025c33d867d0c7e066c13480bb19920efc20e81cf19be338c02584f7204d052663e86270c5a0bec66e821f196e08ac0e686f881870b0c31e80c301970c5467340c382ba054c0398d7b02220b0c657803d04da0b6c0a881771906030c0a48f8d0da2032c03e80fb0c323402065c1530066007431f83db077a186467983e31a01030e16d80cb018606c47018ced05da330a136c63d1c45054e00e82c50586408413687e502a6533a241c1f114d909b61368619189109b616182c5003a40843ce815118620b6c6bd8c3702ba0444019863d0c7e30d413683db077a173c30681a50292310c2d48c4f0df6)) (q (ReplayFast.packedGroup 6 0x2846eb5025812e4092a5ecb8f178a0e845ed52f78b0a07c42d14f9f9f3e4bdc8cc51118c7e44429e7d3cf1f0952e60de9133203d524ea498194a96b06540cf852727d13e3e7c7909aa94b00ec07b816500f5524e93481869bc7026413f90368eeb1dd46f15079a0f208daa46d48d17ba179c56e548d8bca178c55c52c583e24b149015157882a455aa45c5391fa551fe32485390d153f1e7e3835ea42f3aa490b947ea8e31004a41475586521d5475444d3895a134aa1bc659070247641ec44d389a6525ca46838127a904de25691ad292e04dc1c084d29c334ee401b85971c31220e2f1888292f71efc3b281c512f63f32362c6c523a142a629c8d1a92f725ec2b54fe39fc60d7a386c30d02e91bde1948f571c9e484c3fa87ff02be06a408982710eae1dac37b8f5306360d74386809904fe42a407e836d0a6e072aa02c47308394f86152835286a319fc33c846906a146d61a991b4a1070d7c8418fd4a7af178c88753d3848217729e7d3d51a49489e913870ca787198c186539d89da4f8c27552278dee426a077c0ef244d0bee31b82faa71704bc70550b3865242cc709534f86c249ea99ec8331a314cb60f390808e2f119439646f98df21c5a98ec5f729b147662ae91d8827f0ce47e74137826e04fc01b512f8bc644ba721c11d1c85474628d91d0a02f18fc80b4e5f8646397a906c52d24194a6e22d929a925f1abc4974d678d5a359a35cc4550d7119062b18640a2d71a7c8b54c4f8212313a223c573088d438616190e09bdb01bc6f653038cb252f2973c09528e14b96256948a836f0274a5a4187836e061a970c4b527153f967f2939ca3bb1a948ee4e8f8a5a3a3a906c67928293b6e2f18eda84c317941304d6b868a35aa7e9c51b260538b61908e2c891f14ac2474f218ac64cb23c4c5172419164e165859283ab07f410081d50f1137c602d8fd281e703cc6f84cfb8372472a659c63119f51b9e0da86850dcd29ee53d8cb31e7135366a68f208aef1a9c2bb52b1828204e42c8528f8542089293ac51d07465292441c7e720fa1f2c30f8882a4cf429c13d52618a3a178c3ee52518ad213e423d8401029139fe73f866aa45b0e1c7a8522b8e9e0b82905c64d1f6d47ce1938fc08ab3156493151e78586429c71651e1842208d28d3c0b1021d468e19186ad2925467e19288e09ebf0c8c7af519b8bd21ad2160c47b05810f0619283c0a2eb07141e449778d5e14b4191897719894596252922b09f6456e09492f4a25f147c8cf4f978b0a4c727c5c5850bc63e2c4414f818b0a220a7bbc32d24a139d60bd902c915718fc4554d3b8d564592659ccb31e8507660ec915c92ff13441ca8feb0fea23dc3f94893812a018c0778d3a912308a47cb488f8cba13aa393c1a9034e204a380d38b08320c5c07545b38c06455a2b6cf770d02111c13d43358c7a194ca4c863a85ab026439342b7a9ba0e2a118c4eb023a44a202ac9fd00aa29f4094888d11223f6c3a2873f0e421f643a585c715522aac0f885850422193416a8231263a16d417282e1050603e42f4846303620c9c15b8de1270e2aba02ac0551fb22a3a02ac335155e01542e389fd15522aac0f8864927124f8475343638caa0c1c352866e866b0154094833513361a7432a888f13fa171c5558363154e153c55481f10b0a252c16c83950e8a1f344af85e3154245ac67a849506963fb48e5436393fa1a7432a8aa903e20b647f087651d1245ac8ba8a8e866b1a7481340558b061954094888d1122224c44786a513fa19bc2e38fd9060e2aac547899b1d7a2aa40f8894b05b20e543a2873f0e8e3f843e687d91eb21f0c3b285a10ce2178c2ca8597154216cc380811d22d600dc55780550c92209c55283351f022a9a19ac1c51f9a14e42b6836306660cd434384591ce916ce2cb8765155627f431b858312fe44bc1af82a9064e45ac1808aaf040e4ecc32485b30c3a1a1423d84950ada2a9a17dc2fb05fa0a8462651598542089a3c7c5850f1d0e1e25691ad09a601741dd8033070e0e0427284eb037e05ac0ad87131c31452e1ca9192880f14d42034fc79f8e0b82897c71f0eca08c41ae8207251d443e0f88eaca2171554884c4b52331440e0fa87409133160c30f88990bb53226644863528c9433e1968e291faa204c3ff85650ed64f42859c6bb102e20747f087570ed60b4c9e890a9280141fe28d907ca04f0c1c90050219f4e1ab46395015a1ca177a49ec479054a1a4c81081c1204e41fc191819f127a4054859809f26a23e9c31f811f06ae0c0ca34860b021d43261d18e04a16740846fe907ea15f1474958493d854a0704349902120fe0c8c0cf83571bfa01bc316893d06063fba83fc2a50d2650da685c1631a15416e0d281caa04f51dc1a950218a4e14b467750158d260704152910f013e0d4ca3b92070a4e416a7fbd44d043e45e2725c4251c95230e4618ff714953cee02e8f3b07793fde8f988c3073a28f2461c8c323e53e3602c91029ebf0c0c1b74e898bee1bba740d0af0d31390e0b58701293e056a711c67f0cf215ea70ec32906722d3a4bec46708391e5e3cb845512f9383e0cd80550331380e23484e69ae73edca68931c9ae31a947a84d678642524a688c5f71a07196499e47bd8a721ef267bc5e70bc62b2a13cc5df04f211cc93045478a8e09ba678c035048e0a7c3c2494b83e2) (ReplayFast.packedGroup 6 0x1bc014807100da01ac436934f19320c0c4348361107a05cc28d84eb0252128c7fa4841916e4ed241ec64710b520ee2f19452906f01bc43f442780de4ed206fc6af06460dca037c0df00de3e1a0bcc6ad295101be037842702ba037c188896a80df109c06f806f005205e4351863f28b600a20bcc00301be2414a5688f880df000c479806f02f244ac48288318c861336097907482f3000c01483270686241432188130a6a21cc78588f480df1984014807100de01b48ed84eb1a2a18e40bc44c98a6a24ba213c029084e1abc94883230a5a1a02213c427099a037c014807100de01b4001883111760c0c2648d0d196646e41938d0f120920c647991db005221b428d83231eae1fd43d687a10c8e000c29a92ef10624b2c47a84a50d7e459427c8533084223ba418c5351b7e2412266d34f01be00a42138c99099a0c0c3239084899b48d40949074884f20dc06fc8b718fa4b2c45b836124f6037c42f806d00d620c44a6883b0e7e1d1c7d487ab0f4e422c49884a50a2613348ed853509f214cc3f38427123120ee16980df00da01ac845483181be217c45b8c7d0a2601b4035817302520b4c6bf87490ffe541c7f5892c81bf037c41888b706c2217c289886d0622214493d8847107a2104299883b1202215429c86431d1a38a4071c42325dd037e45b836102ba20c418888470032009493d814310be144c43680e301be23f448f8901126e158429c88c892033a2401448fd825e35fc97e894c908f149c42f4831916e0d8401280191062057493d8de4906322dc1b0885f24f6326441e88510a66149c41d884111fa20c47ab87f50f421afc1d1884691fb00a407180df24d6158475d4889845230e2439c07100da418a19bc51b0a724592106c20d066e0b8242fc029064622dc948888918f920260b1815f185d05e61a1830082ef14848d040d18a4646f2014d26d101201ac0688d2f120200a46a440d181a2202411680291251034670f8872805305dc068861920da53fc295802882ef217c439886d038a2024036806b02ed0346439880902f2000c036806b01a249fc0bbcd23118e387c47e822b1ced0386025877c81a303440bc817728da0c52068c8731012217c07080d100da01ac1649371055a2506a3c8e84925320240378eb504563b7247ec17902ee00948eb8e7d062921ce4398179118b173441b48ad82f63aa243dd0230d960f1a439c179062a05da404c80910fe17349da48638652505c7a9480982ee198c0bc831486ab06648f5819482f3218c0bb8355060e202443f887310f63fac32285850fe61af425181789013202445b835502ee0c1c462866100de01b40bc863906020c9c0389497126212d44a68517252225b442f8c7d0d3e443c90485e3115a3dbc48c48c592ea0d54038806f00da3fac3fa87ad11fa139ca4b866102f212d469285351252128c31c89410602145c27c8401118a37d667785d891fb25d432288fc92eb218c0bb8355060e25a44ba8957a84619aa480c06f00d608bc1148d3c91fb0d544048177060e01c4035858503e223f497b85a1072a178c1ff849128ae246247ec7d10e92480a462d4e3101122dea7f88b690c71724404c00310c64a940bb8355060e01c403788090cbe17d474e480980063e1c82088fc86ab000c40488bb06aa2404001886310be000c8ed8535118a152c48292a5265522de355848f116d239631185a2916f1264014484d8bc649d2404d0d302ed0d569e1817685ef178c2c290ca82f301c4036938482ef25ac1aa88e502ee3264428883d02f20ebc6ef880910760e54a30884c82f323940bb8c99269e20f20bbc8e506aa217c036806b02f204a46fa817706c221b4038806f00da21447038535116e190c323864510aa20c442682f712ae1a4c77448b78a364bbc33287f50fe61ff43d087ad1eb21f0c45b88552596210425286bf20fa0e5421592511075381e28d807100da3aec2778831094612d43238f5710821fd433487dd0e3a16644234df5825237d245bc06f00da204c7098327116d37d6037806d29fa21448ed854b0a6a21544098327066222de17b883082f30d54472806d00d622dc0bc8850916f476c29a807100da349425f806b116e21b42a5817900e201bc0128019028621547038df52336517c4264ebb80e201bc0368cb3236d3266036806b02f125ae036806b11ca05e441b48e580da01ac64c435586aa3df49bf48cf919e3aea1aac85f01c2037c2e68f7d06aa23942e3896b06623e824b5c00300de23f44b588629d3b163c2e248e58b9a421246fc6510cdd236675d8e9d119f16bc75f485f919e172446f950111ca217c46c9040aa0f01c4037858f0c063b52a82c6b30c6a4662a81c22f1a79466e038806f23363ba2a80c5cd119d53fe294906ca603017498054fd80d601b40bb429f8bb2177c14f91ee9c7719c471d52118696087a7fbcff7289a340a7dbc3291f6e48447f554fb864a09d2a7cc6750cfa0dcaa7bc6af0af53ac66078539183511be23794988e1719f4385425b864a09ea009c34d1dde0d5a007c013001e096a6b7c11f1add363e04a809b1b1d140e281847127c53a1e9828e86897712f425d4e578dca12dc7584e4b8a5a2c9a25dc4bb006d10962128e4b1afa10b472b54d980a20802a68c0570401533e2f1916ea99b0744143823ea8730454a1c94a4a997165c12185da9baf))) (q (q (ReplayFast.packedGroup 6 0x1fd47ab90e3155921a68ef8bb4880f009434f94a91cfa1a7c20385e5151e29f45568aa70bee497c1939252880f1a7c5a48bb516022eac554865b038a25ec7f082d110d2095c2034e7d804a395e2988e1fa69a46b270cd34b15591dd63ba83609c0f07c45204d658aba03aa6b1c531033d108670381631abe35942108d629c0f3a44a278e989be30d0ca6f893097cf31cc5f383729bd732648234de585a6375e094903a9b4b1f744bd4d6b872a38226aec1f513f9345620a85b29a1f05ec1938fe29a1b3f0c0124cfb864a40ca0dec1bd09dd3396a288024993307d455643558a623a3c8bb813d236616042bd8059088a14141aa4c7f858e2bd69818af48007000c6eb44bb800612ea63ec0031d0d318e0018e56826f000c09b4c5b8006386261cc0031be130be00192b08e03000c3804c0b800633ea4bbc00312ed2e8600190148b23000c2c84b95800640825c4c00318152bd60018ff69387000c81849758006318a4b6c00318b525ae0018af492d3000c9e64965800653ca082c003020925360019490926f000ca1842bb80060aea498c003289924b600191789253000c970491f800637aa48cc003274d245600193b8920b000c9a849018006404247ec003239523ee00190c091f3000c85f48f580064352479c0031f4d03ae00180ea806f000c01b48f180063d52477c3271a0523262ca9306918b0e8c4df48c1947a48245544025804a15547d58dfb117710c463f48b78bee105467286b303c618bc43fc29d22d5156600183230a4e1a7c2fb92190d02189c314855922d63bbc2ec944d0a0e0b1ca40937d28ee521430e48738bca53b2434c5f70d3e436c34a83270cb6393c580484d8006196c4b2834b22f9151600189150a8a12d432c854722f9201e1ae82390552080a310d1fb0c4241f237ec51f0746213430f862124821b6a030d12f231900960128061108e1bf23dcc1f10b0a450c74946fd80c2009437e8b990b8e2e6c31e869f1ede2a8c3348a368dfb018431e80250d3e3dbc3dc88690dfa201c252869f151e171c97f8aab133621b48138a7c90db1614194864d22861f7c39f87630eb2480c168835d06be013418c48698c9e2d245548a3d10b748243e0c32722d51ee6299849528d519a6901854fa47636c2030c02500c21ee43e08b991546153c3348b968f83009403087b90d3e153c3e08ba117462e9c55285e503ea44346d28afd10b6270a3e0c02500c21ee43e08bb5155a201e0fa85e50a2e3ab23e0c4a510d2201c2f28e8914fa1f042cd9052900f145c252854f100e1f9c8e287b30f861fdc1ca8feb23be21b492885351bf62424581486d975a528457f454fa45e153a434c0030d3e14cc19186810c4e3da447d85f719ea45ac34a85d91ad60d1c23880eb1e3a3e9242dc3431ebd153e001869f064614cc3408627092a153c48e85511f4e408434988248f7300940308003213a4c0c7fb84970f712106001909d058617dc43488251f26125c243843b289a21042ec47b99c9217f42e7406180c22e645ce886d29822a8a030c86d10b601845d186fd954a2e84334c5e50f710186012886d10b621fc28b84a50d3e14cc37e85e5155a17dc6bf81290cb2344443986950cfa22dc0308669155629f4a09858f288a0d2426e91ee916f167469f46fd8a2e1bf498c8aac8dfb145c9a086fc90ff2d245548d11064e482451e48738bee1a7c34086270c5245ac34a8cf503820a7478e819890db217c0124869800648642fb869f0c4e18a4025916b0d2a33d42fc861d03820a7485c485f80060c9434f8f6f009648f410186290c4e17dc8b585f904821874827869484e70c9405d8273033a1004967485b804a2156295920e90a3163ca224847864614cc47f47b983ea4c8c7564599a04e27122b6c71d0b321afa012c7b9004a193c31e869f0bee45ac87c83610eea3efc19082c3299639242b6844722ba35eca5a40258f72211c5c3800316822e2428b88f10c9e18f434f85f722d643e419381c106c20a741a6877510a22e2c9819027218226fc30e81c508f60092428c0030d3e153c8b38ef48eeb0a740f1877528e9211e3dc8847172a2e6428c85e30bee43e41b082390c9e45ac19390fe908f1ee4423864f0bee0bcc8b590f9064e0d8411c88510746178c6ad85a703e228fa428d1f10f8d211e5a4864f0d3e17dc8b590f9064e070429a836104720a741a683190eba409c80e87c3138a45d45d54361a23e0d8467a47b98b9e0bce0018dfb126a07042fe86570d3e163ca419413293613b43ba841d23963b54a2282f300420b143dc867d216e1872420c62f22d51dd631893e30a06448a205c775081520f634f931c906f2e749af8bb49053000c25d90ef006d1bf698c8aa6884f0eb431d43c58a46483a1d6c00321c90e961d18b4286c3165438140719ed64662035c3430df900a62aa84e8804b3f5c2b84019875a5162001c06b000649c4035800306c24a841b083c5074a0064014806b1bce009473e814300e23844182926d0b9623044b4812f03e237ca1b0c3c500d601c470885a90b9a0d821e2ce1f074b01ac0148de711890d86001802900d60c149394071878a01aa037cd370b5e3572036c377074901ae036807100d6009400c934f028501b6213806f00da53fc434406d80d601c40128019097e050a035c06f00e220a4036806b118d01c60378841106e) (ReplayFast.packedGroup 6 0x44a27dfc32300220dc27dec0d501a6035c1ab8b948dcf11943734fb58a322e8a7d9c10704ed3e9e74c84c98cc613227d0c73f0e963e6a58bcb170a322c22383cf570ffe1dac9ba84651f064d9c0d487069f1b191c2664f8785a646bc0af8f829eab0e745ef4f21a7b22a1a78ed42d06013c4e790927d0a2e2b2276ad1f51da93be605a844a8f3b3bec3ce8ef88c030d24300933a9deb14b43578fa29dbf4bfc51c4ed584420a5413a436994d6146c52c436586ca0da275fc1c10ac1332e8fa8cca9d7706e49f04e9d892e121c0754e998d560d52743c5150a362faa73ac3ab1231392e24c91409c33147c5f84e0f8646149c0c180bd9c1e02f4a3b4317896a0c5a703c1e30bb937ae19192689493146c28f8a489933034c06b8560992b0c848f34c2f86960d242454bb1875625a25a7d489006d122e245849d01d52d162988635185e1352583c27529a209da582c4491f1a112a57ec04b203d2bee00e80b7296926ae32185150a724bba1ddd2e50776377a484c90908f21bba035c30300d5150e2a184190a15247628e851b178521b61a080ea861f057c80940df861e1ab40a38b050646037c5d7886d0c7e3ef2436cbb5173a146c4368e18915b1794756486d858600945de833910da080c1e0823903ce43f2436cbb510af2e442f18e071d59037e18786ad028e00945da80df10da215c1aa831090db2ef4582833910da39d46f5486d9f821df4315854706ae0a74a134857828e2e745d388570eaa104441b4857828e00945de8bb5061e14b41918b05067204a40cc817b1bd63f049f4905f1af643823aac517094a48cc169430f828e0c3c5d78025177a2d345828bb510ae2e744368ba70eaa07147e189c890db0ce4a258539102e1f8c942932b0eae071c0f887371ea5215e19c851b10ae178c2f28b91155a14cc19280bb115a2e9c20a9483177221b42518e99233122b6789907090af0ce43258ddb100a400c5d390450a6a149c4569182861f051c0128bbd176a2c1419c834f123a1aac42b8355061e3c6248ec5e31239215e0a38b9d169a2c145da88570a3e24762088b9090af20147568fbb208a32640948ea902f6392a3bcc529282915b6252856c8d93119439a44118d5610422dbcfcb2135104624a852b0b01037e191852d01be331470b8edf038206e448e8d3b28ee383c3d84147828e4914208457b8c7e1a02208c4110af616dc7ea87f31eb20ce43648ebf28961de42938fd50fe63d6419c8ebf28961de43fa8757096a32523bcd4ad14711b266df853506723f543f98f590fea1d5c5d5944b1d762e8a2dbc025176e414c0f88a428af710440a38025160e2c0457d8aff1faa146c3fa857b064e490c7e08a7c8af700945838fd50fea1d5c57f88130a6a14e475d8afc8823051c356841106aa132618889768823051c208857b067213222bdc025176e2e7c29686ad1486160424a8b9303e2178c8644411804a2c1c7438b00828f00942db89ab028e10442bd86c9168e3f546df87f30a72215c5a246c99eae3ddc3bc906b242515ee4d580250b6e051c20885310c8e1aac91a81290af60b4c29a86c90e7d10460128bb7169e10445d885311eae3ecc3fa81c50eae272c18d813d02f62c9c8868aae8823491c91a41479356191c01285b708223a740a38b471b7e199429a85390fea2d143ab8ebb8a4e49348c14147828e3aec5cb4ebfa95a28ea0a3c6471eae36fc9ba8f7724261de43fa84650352057c9d581470eae41cc29f94009d774eac3bc4e9d804a16dc4d584110a5a1aaca1047799eae36fc9ba8f7724261fd43ff84650eae1dac9e39401211a09fc3bc4e998a6a42ca208c647004a2edc5cf841117623d5c28d87f520fa1d5c92185e306362abc5c98d4582f634961928ae7817614cc0cd44118d5614b457385e308222e4a573c52d15ce50545d44ae78a2e477a4d5c025160e2c045738d251a8a2bfc9d58fc3135535165838d250a622b9c3559235025215ec29a933c9a4b2b9c6a286ab0a5a34942f1841115f1349635594151a4a38a26a2caff1a3642a4867853515fa178c6a2841515f1215e19c8f59208a3f3c29a88570635376e29c8dda8eab1f8c3aa853510af05ec42b477981fa1de2749c6af18e53a3e35783729d0f52b45084e1d8a3e38a24bbd20712ee24ba264c4c9102509ce29982729a4b2bec28b8afc8b6f16dc70e8ae68b6f0ca41968b06880f391c6ac81631d15009601285310d3e16dc20388470c9e48b22dbc407004a3a1c327863f1ae212b4981916b05ce0bbc7f988c90b6e3492743c025080e35c4256917706151dd634f85f70eea45aa742c29d06c139f61638fb49a1f07bc7b04d0d8d3e3392203c4070d3e0094672c63f28b5101e2038bb50d3e00946728d0d0bca178c5568e85172134365d788691932343c756497f8b0a19144bf48698d3e52a2203cd0d080e1a7c01289c510d2266c73e85e3137e3a1619291109cfb528c4c34869a982271234cc65922d9101e6728407004a21a434f94a90d322ebc687c5150a3a2e9c45b8b908d331a7ca5486990ce2529a34cc659151e2a9c0e285150d322a92434c02519ca101c34f8b491756071428a8ba31d0a2c0432d86998aaa4d5c6878698880f339434f80252952101c4348e850bca2a3c5568e7d154d3a165a48bb5175639f60e28fb290d3101c012869f295221a433987dd0e92)) (q (ReplayFast.packedGroup 6 0x2f2c96f86650fea1f247f0927b1fae356c8e090e3158549ee33287f50f422f0c35f92470bca49ea350c32324ed0d5635083549c8317a47204ffd8a06176269cc65b22d534ae0748ffc903f207c69c8d2aa6470c8c18183729e3b061c78e42fb8c6a0bea33fc67f06e14c76298940a817b14b419180bc9d1f0c0c747417582ae05d2968c30325a14c6620c85d88de30d0c3785307893e15e2977c10904f540fe81f92cca1331abc2c040efa13203ba970c67f04f520461438810a59f07b4829479b8f36289a37dd1f51a6517c62f886fa97b7178c2f28a7e8e5b178c2f289fe84130ce47ea87f30e961fd43ab8f5b10261194321949d278e0b8411c820928261cb42f38bdaa597190c7ea907d0fea4acc92185e313fd4ace50385e714954ac67c892ad89da520a13cc24304f13fe6502851b140110963058a7a8843108421248018b2a17dc400911e9a8f3fe43bdc77b299911de21884770bb934e640f8d390452351a952c5f70d3e187424585ce82e7317c0b94f938a3a146c558412b82561ada2d9c5f70d3e19642d98d109d0b28b45128a2b0dfa289a2d9d1591d0a1a52280c6570c0616cc2808f92a54707bc80c42f787460bda950cd110bee4a5e1a283472523122c724527b9566018455e4eef821a1282280c5011ddd124e24990b090ff21fc8ac48379c0220da8e5c7991851408e1509022a2b31a7c2fb927b22d5089e113915923954a1e1d980d0a4ff0a744d8c5db0bba165420e455b865226c2137c55b04dd49f620b86070bb149ee8898694a4eb1a3c38185d8a4e72e242ed524d9006493220dc03708362e82400c69f0e06107439580e7100149c6152829d0bb549b675492511ea5322611c8c888eeb1a7c2fb8659107a1dd2935c69f0bee1dd63ba86949d0f0ca49094c079d0e301c28b8bf2a483519c29d86b48853490419684288a7f16143ee86730eca1d7c43190188233046429f52698bc6179455a52638a661054a1e8700a4a308e40bd8c88a49b2f7c2f38ade9eab3d545db524799ee2f328fdc5e30bca2a428eac5351e5f17a4a824f298a3e47522a3c54701d527062188f2f006a48ca462c9c1118a27123f6c339065a2ba2262c4b71c7910d63f6843523f61f342624cf18b2a33c4794524196f20ca459952338b2a3caa915c64b0d1248ac40c4bc39786178c2f28ab090e721cc5c685e715513806919924117f52f0e56085e71785243ea78832d272d22564878e01112949061ce83a117b948ce1cf83a1178d20362f2880c9e5f0f6423b843101d2381a795d3bd0bb13ca620985de8aff10642bf4ecb97e20e745e94e0d873e0e845e04da19bbe0e041dd4d8183820d5a6abc3df1d95354e30d858081ff03fc00640cb8196355c1ef83e31e5d032e7958d5307c23ca2061c0c301963832636cc6d296a0dc2685cd811a163682916c5310a660eda7c8c5f510a1355e6aa83dd1aad237e35488de9e4714a47c84d51a826173a2bacf230aea354285bd0b7161d47f62ed85dd01460eb28f8d1f1252e34bc1168eb4a3e33b74a818ea2a3d734bc76783e11d99479e821847524c545ee6a0822b07c63b22858c05d0779353e1db8a7a80f70a0403d443b887650d26a6cd3d1dda0f8c7794d2d9a5a34f203dc0f9045a0ae4858807a9a5b3bb41ef8ef09a4334ac69683dd1a51347e6a68d211a3e353a6a5c10b0121348669083dd1a95410e07490428e3f1c7c11b459f8fda1f341d0859f0c4647ea45dc8bb1f5521362a5884c8b2345ec2c88968a3bf196c99f447d80d20df423e51db845e114a8eccb5507462d82472c39503ce239258bd36b162d472e1518696a38b18247dd456d8f4215b2014c16b096a1964014427392461afc0948272a37b3f846f243a5873e0e928dcc32721b546de1088c0ca3372d4435f8b52a177441c47d90bb01d5421684293250a2e30128c6c51f15691c9e39392a29dff0c9405d8efe9fb71fd47f085311fb646b28bec239278d45e69328ebd033d45d66d494630c3923be154860d11de0d728b6c22528c60a846815063845a418a1eac3d50b9d459e240891f273d45960f39141864a419a891d2cd153135962af8d64a21b179c87fc51f073a1882877d4c115014396190937c9f6f19147db50d58d5e28ca869c65923b12ede0128bb69b1f025c6c750098a2a494277fc51b1dfd2246140889084f309e42ed4d738c9a35ca229c063201105462298150871f00cc1c750cb8ca648b23dec5150f7914fe0d7853e8e0312d4380479787c21e5a633c1a918cd4326a199176800f08b400350c18bca4cba0a3c663028d42fe96092ac939b0e841cf89cca1731be42f286c0a16f0e8458440f3812a03ca856cbfd0a36307284dcad30a362b02845d2870a364d4a842d32517e125de4bb8e99062109ce1ca8272964f04f42988b26a0e7146c5344e0f81a6383a838ca4914aa1474522506d8cf209d2236c1852059004e235846d002541ae4f889af066226ea831c2812501413e2af90aca0671dac83347878c8e191459a46f58dea1e1a818c31106464c0c57a80d31209408e34f949f125a340a810d1fd178614645f4501596e6146c5b14e198a3a38a248ec91d1c322f4a809c5311f8619741e984ad046246b2808cb150a3e2c827fbcbdf0a3e2ff258ccff7161a147c58c4ff78a3a146c5844ff596f2146c5b44fd79c524aca7e5c033096e) (q (ReplayFast.packedGroup 6 0x343401183968a8714cc19186d328ee04d49f443978a660c8c351868106de0dcc7b48f6b052e0d1c7de8543072e00c409a8f2b081e04122a1c6a31ed23e948f088f88053150c5ca884100510e5e9f486b30d264662014cb950d46150c29983230d02198c87483730622417ca6f8347068a35941cb8df101661b4c09a8028872f157492b90d3030e0e5a6b2c3230d460dcc2998fa511f24c6c6b290d3072d43a65ca905f058e4c0c6f84fbd868e3ef405991e11be13ef629983231f7a1b4a82fcb950d46150c299832306e239843068696805300a48004c39964e30e25cac543172a02ec299947705863f0482f8202a0871ab47b44deb82764cda249c415016637ac413849303f53ef6a3b811f2732209c8004b958a86198c3568f692086490463994f51bba3ef40fe85330646462c1ac836f172a0c440d081bb02ba06648749270a087456c2a186ad1ed237747de8c7f064614cc821912d2316189c7b584e8a2b7150c3568f6924fa456c63992a30a660c8c8c581fd193632bc6828d010ace1e52951c613087a17625cac6ad1ed237745c494d5172949f62a186ad1ed6466429983232316189c2a1853328ee061c2745271995e330c64d8c4b007a4f9a412c82519f149060e0927106ad456e20885429ce3067c13585df27ca176a593c0351ce11de6169915b0635150e33186ad0a86012490f921d058631cc1a283470ab20bcc95245438d5a198c2a18049243e35ec1618d6718e64fa470b8b270621150e90f82c30d5a012463983270a8649042f48f5b0ef149066bd83230586532c10080b700b631b22a1cd7b064648fc16186ad0a5a1df4847862b0c52080464a85f9006a532c12180b10bf62e842a1841c9e473c8c5f1521f83fa0122903c87f19e9478649694d4a3ab1794951517f8d5a0c84857515f9eb6475440941df844647d40ef50dd9c421ca205ac4150a4a0a6425a925721ba46640dd915f089602d44b28b8927a5457e30793d31d39099e24a86ab0bea504c30e804b04ce337a875c585228540fe3218647207d15b633387f520fa490c563856d15a142be29284151f7218ac314850b22be1acc0dd85fb17123a7477c4d819082125472485fb1f82360469d503fa9822a327ebc5f712462bd2720c6e11c8208f27d3c6b3233217a49d24f2398421bf46004e8d87421afa73ec69f23f138660128b9292d3163c4b4461f8bc60e8c30f4e0f84723b62400c80119e916ce41e85b28c3f41f430f921e861f03f41874d6f8c6a143263fc0e5053a49ca57dcbd30bce2b4a543c39f1c0927361cf8b9a938b27444ed839d138923164e688c4898b18f426249578b2a49f2491c6ad1cf9247631a85da803312c400c46e785221b9a0a8c37902a117fe2ff8b9490530c9457d450f8a1e20a2453c1bb1add20961ef8cf28093012433192190ab234441a3834505e631fc9524781907a0bca3bccf490ef21e048878a508f03182452e86fd14dd1de62f1895714a118262f194a2809301242a3c6ad0586438411c866b18e61fd419393a08a87481c29685430a8d13266258cdb045e32ba106c63f1e45082637090eb135501260248209249a5304a518a0c841349147ea87f500924d1ca56872d1fad0126024924d14ea2b7c0f6820925323ab2104c049249a2f7c56f8a7503da3a34a0c8bfc809301247ea87f51fc208243c088250c1208347ea87f51fc21fdc35784c91496514c3bc8a60904b4b3439647818f0249145604781956e147c454865f22fe1ab44d193231c1e4ac2104c049041208347ea87f51fc23a34304d2cd124513260f6847d8c120b62106cfd50fea3f849668fa68413491455b8adb1faa1fcc7ac8ac10a3e0464406917f13461ab45698f5f26460c9c412947f1595046633185ce80934914024407788ca0462024c91d0412012470c94c115b22aec37e8ac6809308240248fd50fea3f849018fd50fea3f849668fd50ffa1f0c3f9874b0ff61e043fa87a10c860e9c2d48ad315822a1c55b924100ee17245544077914e1f0c1ce90af08fe0f941f584c70a7a01dc106847c841308242648e99123b40fc52e8a0d14ea29441d1891d216f48ec78d503f8e5a3f543fa8fa7268e3f5e4ff8a010a3e1f727d3ca4b14ae147c965420984123a363578ce48413082470c94c1151a2aec563864700c1386659c92cf15bd08267d394251faa1fd47f092030411206e1d185a684132a1c5608ab70a3e082471440498092206c3968b3d12464d1c5028e1913fd2cf650694c114e9248e5348a4b0a3a4b2a40dc81b249a4b7c49181f11ec22cf49678ae290373f543fa8fe124063f543fa8fe1259a206c56d4923a07e2b7a024cfa70091206ea4e8a868093206c96f86650fea3f8402490712596247650690e314e9012640d8049074e389a412c5270532383a0efc1df0bb50e9ea6d891c8093206c926882525be19943fa8fe1240622549268bc30ff61c841548e0f1fae491c02483db1c1a0e744d594bd216e0f8c8f04049978619943fe87c30fea1e847f09247124601241d3842b8f2a0b421d3c671248226ac746842b074d383e16386ad1c1e1a844798b890c524c62412c6ad0cc631cc1938f5b0b9e17a441283fd1d974a3c8f84e0d9c1a3b2a40dc66329c6173a396c72d2565143e04f80a30a1d203624c90d48fdf206c40687eea4f707c40fa8a08a3831fd43ca87409faf) (ReplayFast.packedGroup 6 0xe5c5ff851f0fcd0e5e1a080bd12ed0d06570834117c2179c48c8f890e610d0660f834115c202f459d8979184a17941cb8c2b0c960ce46ed9003182614d48844397864614cc3568e6120860e5c8b58cf5053a0d9c59e4341983e145428d8ea5182502f6356852100d630ac181832312f23d7c1a08373064e0cfc1618905058e2b8453b81ed259a411c39f817b0f562e246728c6321a6381c5ff80bd275a304c2008c1f0a7244da290cf3705a61d1c3e187a7248a2ffc4f98521183e146c97991e91dee304c2518395184a3e7c44f4521a0561484609502b9e6e491497e8bfe9e6f04a4a598de917fd3a968d18bfe9d2748d45ff485190a23ab2398d2cd14ed123e2968c25091e02eca3b817b14ee07c48f99046891f1abc24783230d5e30949b68cf122222ffc2968681177242c41d081fd194d098e74982a90a5a0c8c0cf903b014a2b8461285e526da098c20287309d3703dc3844e3b825e38ec7524d4f9a9e009274bc64d0c922cfa3b6c76d015924f674b8d2307c23a6a433c86712793c6695c8e1a9c8f4d0c4fb4e1b94e607b456e4e0ba81e1b0a6a9cd531d25372e29890ca98cf192c170938f1f9d2d1e198932092f70ab40f692589177084496682ad2789224628d812f227a25ea3b8c1e700911b6619c920a8d930cb4a2b8f771dca53047ad88130d8603f40d4828b0d9110b63338fd508591b565de832d169910b63228bba88071ab435040278226009a1fdc33915150dde5c9833915f10866518832d14f1054e1408229042d011678c804502a605742e58ce282a701142d4815d1ef6172c7238ebd0122386c08482f11dce3c146e58ec3018707344488229043101160ae80450b9a0242022c15d0186035c0a98fd90cda173402242bd833e066c08f9468841f4894a7781ed15310116085815d00da40ac7bd8ebd1c36065415e82f11466083c1928187080622ec3fc8377038a2d04511804516950dde51d8aa724122d1a107cf7b1d7a524a0a9c3f502a6023a061c15d1ef6030c890812b0615082e27584e7096a3262095c6a918e5030e0ae8e1b27d60652022c0c31b963b9c033820f04160112036c3fb2891011602080951e6a3cb421680450db21b546338f3709c21dc4796902b1e6201b41bb812a922f245c7054e4782ba02440478ebd01a600740ad8e1b9c8e057c7054d65a2a22b02480c09d0146112a14dc29b2906359401a8021120135962c78ddd0a6218fc256948912d113661928d648537504c31f84ad09b2386c0a081390bea504c14d858f1bba520c01b83891dd113662e4850f0c7e163c256853109b251bc876865d059e18ea003c5af000d2bee9348afa9c1f383c44c4df19be2080288cc1f52231481e1e9865d046114862a0852129ed47e606a80d3069947863fa87f30f5a3d647204a21941e288277ecd431e020f7c77e51b5a0a251aa20ed25b08393fc67f88a2ca31b3dec9778090a22f035488b494da51e518c6f046138c262532143d4b7134d07460e8828705a939ae73593b31bc1456e3d684f8a25b2e7428f8b90a01318f434e8f6e89a70e548044137826e134a874cbb70a722e8a869c4191c0d42e674e844e9aa3074c6a8485183e229da06ec481273e0e5420087a281b31cf406e80db01b2028c04f90271efa19dc86f91b48c07180c428505fa0be295428b8a5ea0bf14549a4503f864a4bea378c3210de128ae513851b14553fc651383a11445164e0fa81f11ff104de2568593026d23e6a4488f89f9326241d1898a9f7b07d40f8898287670ecc47c44d78a62050498084d6876705041d984d69847308c28d8c0287630ec405c882686830c8c1a0836e9233307c28e8be089b7050494342f78a3e0bda1dac01912320ed426d4f9396ce146c5bb4f2b8bca3caa6f5c3231bd502d619280b5215d3cae0fa90189d8f16549e74ec59f26463455f4cb39d8a3b1c1f08d20939b52f41d189cc98c7103c703421d82ae1b94631821d1965370e6e18a6e95b32b6428d8ac696bf4b8c5af4e758c36112a738c243075123c6085844e84f314c409e8325258e507c8bb83b30c6a23c473882789acb02dc98e4d51a76647b430e4d3397124a421d3c3a720e11816a5785df0c0a4f8a674c3a1073e2d425cac62d270100be00d802f077a510a59ec69f0bee47e48b5869503823a72540c51f16c124de31c8c7c91f339d449b450f8a1e23e405d83250a66182c30c861529960f04a548d7b0402067c09d8d6491f3143c43fc56d01760c941e086c19be2429a2b6c04b0c2e3dba287c6c1092e124428780910cc600a418984950ada19ac3f98f590fea18646a8829b03fa34cc59e91031501143e7e186c10c1600a433184910b9e163c35984950ada19ac3fa850f21722e522b6cce910fe3542287c0290d8212440a384950cd61fd43d08fe1207e143c2b68b952486204c47c82d31d1a506c37b8a829ca718c431a92068adb46142b646c18cc600a41868e53069e1b0478c4e538d3e47e480f91c31a211b0601494c10d81014e02983bc9ca33f843ab87789be314cc05c8e529b7f14cc05c8e508827104c01b4d65864a475c0cf4b5f96be14545b0468f8c7e12bc20a8ff128ca46640c283ad0d661a3c14f4b958fba143ea608f128753149c7e4850e8727104c1d4859507252a0650289f90672457ca258a0291f32afc5408dbf067214e48af8abc872f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2afc3828bf71faa164c3fa470586863f022c9cfe10d5a12f455f82d103ce531c7b78048897b092425e8a55259a1d143e685c725122fca25ecbf529822fc225dc5c71299124e4d181ed1321110e3228e96826704cc3828114881b110c2508529076d0ec67c786b8874f3e841694369a43a30e20b4c6ff02d10a6634e864f21f2444c34b41fb896a4412038c3a700e2442c14c407183f601c42068b5f06520ec214cc3a703f60a64453836921590ec6904905e853301c40fd82db081a092414c8b5f230a0ca432583b1278e3aa404c823b101621440fa874305624cac40a93290aca1194279806501990ec60388b5f03f610343ab87651916417a14cc1fb074e01c4206841529060da47fa829924da1d643e58db11b850da620a8339113e17a4a8285dd0a6a08e47e79089278d07ee0fd83a7081a092484588b703f6103448c8369065a48244bb436983f601c44bc42999842146c60041fb892607ec50c424583ea210a0fdc3690a260a641d3840d049233c420a84bd2906173c24883b103f62e8425d80b3048a24a21b4c63d0d4a171c2e68593120a25b41b48dc30c920e9c0388a2b065a19c44af84b50f8e4d6c8cc4905874e01c420686711466405448292cc946719c451990ad258a381460083a1177528cea03840c9433124c453d18500e22d7c206905f0ee307b4a0344938ee2229c24949f383ea4582453c6710b2645841d3840d049222dc8424493874e1034338849303ea229c60380bd0c7a1a7416889059c0a1d141ca8733104f3ee441380a5031a322413048a7881a07d416887450e660e9c0388d1529562d7c82f82392181124e1d390851a2a124a3b8c77120be229c1b485551bf5229e32286670fea1d5c7f0840d0ee2417c0388a2b05a2382c193855523bd1dc620681ed1a7d0e9e50c840d20e207b42068071120a41c415683a71632195487a92090f823d221d3c40d00e2241483882ad26f101c603883a7114d164e20682490b261e5428d8d6480e31dc4206824900e227ca249cc190a362fe2038c6a319e2105424980711ed23dac2ec85df272a000a4f9c771081a092428982990d5a410c7b58cf1082a124c3599395171125b68398a56914f144c191877111fe4eb435690431ed6510435985fb0c16498a3b8cbcb0ee2211c640440d914e1034640877195b24212206c40d0ee227cc2898841053245fa131c0bb104e12f420a86b32996177431a86370c5218bc120946504c625b413d49f3914e27cc7fc94db21351dc62068ec50a26467c9d68a330fea3f843b882d0881b229c2068a18946719ac9d6419d833a08e479f4a19874e4eb2206c8a7081a28645198f92881b229c50c8a7701760c94289923f15ce079c1e0804b081a2b663388ad8881b39d4206831711f52b9e338929e95c30aa472a4ad9a946417a53bca771503375c7934a7797f6146c60d4a33864a144c247885f18450c7e169873f208a0c9467d8239063e05ec57344bb89764ec401b4a1994323c4c45b8ec49433229c4f98f131d8a3d2c56c832d143214d47978f5a9433229c4f98d1b1e9527ce562851b15ad12f60c284bd28c925e6575851b15dd25de50a851b14312466590851b166524169fb8a8116a923d6192827b04ea02dc73848a78c7a1a9445388f50a26467a47ad2771e25229e33883250b8e3fe445392c52135229e56a851b1585227e32583390d12205c3ab93c724a24172428cf13210a2d7c845926f23090d1e1a3949e872f058407742638a664e7c47a850a849f3dc433982a90e9240ec6b683c0817b02f45c0824f18560e5c1318b3b0652201c2d943498cee2e0a1a0c6730ebe3ab40f38f7106320aa411c94fa84c7093c615865b072e02f45c0897910a20c9c1a4834b064a0d04131885f12323ab47b881e7055242ec06b896a900f40ec09482d30e7e3f848228765100e0c621a0c397049e30ac42f834090a3093c69c8c2a8e631d947ee4521914e066a1cbca77049e30ac612936d05a21d1439987cd15c2179405e8b81218208e467a85830b41093e05e8b81065a0e5c16893890e8a1cfc7f082390f9a3d643b2824f1132168461243978e6202f45c0832d0a420c643af87570eca0e5c1318c1e8a43079c29082a90472092ca7d8ae08a4302f45c0832d06ba1dac05e8b81065a0d7487a876503ce3f843ab82d3063204a411c85210ce6094c5708cfb0681148611c81e70a4233ec398d36d184914865f089190a3e3a4a1cbc0bd17020cb48468fcd13e63f0c5ff851b0ce6093c9c4825715c20c941cb83418a422f82127c0bd170242341548239049e2b84192839704ea4fec5f080bd17020cb439f87491fc23ea4822876506320c6c846817b0682246433985218bc630921a0c52128a60d02290c24f04c62b82247c32d01760e5c3b28fe10eae0b4c781831a872f42341548ae7078205ec9964341a05a304a131c2630d56182c51942638d56038430e84990b9d02f61cb8c1f0682304c13186ad29522ffc25282c3184a02f459d897914ee31cc90183270e7e1d1c7ac87a72896474461592a117710e5e13186ad2952309405e8d8114ee2f8444f81f10bc638121a0c2630682359c5ff434184c630944bc917f17c2178c28f885084c70d0429686af06462b844bc8397184a1cc43a28733091e45547b480a501660984131823920b249ca1cbcae1184a4cd45f08ae10bce) (ReplayFast.packedGroup 6 0x14bc4c2832d1d5a093c2494609932240244c18493115914be4c88847132a14bca6089828a5f211c4ca8841132e3f5484a90770fea079c09486088a470a7459e40198d4a20b46b884ad0a462624297801910d65224672813918b60c2a291c9910b8e264c2e680450d4a107c2f18f8121961f2c29194531319232e2a2898c919341ec464416182c2232a48bc1a72189237e90c8fd69193179488c48c18b1e3b1a1dac5310769036618380d8914f42748bf42fb8c5e0bea093c2cd024d036e06d8c7e90f73774939401381ce004a432c517226d1b660dc81228bff081c8bd4577807a476a2aec62f24e915361918c6c85f718a417d41d9864a42ea009c0e9002501160ec8a23008a00941968a4283b307647ec859886cb0c8c354863d0a5a354a0ecc59903b2288c3548a11008a0c9c43283651486378429fd49f0bfd0d9619c804483b32844194804586ca28440ec8599008a261c6f38a231f8601c451b85c7060a28fc17b8a35100e27f42f2853e86cb16640228363130d01160ec8a3b0b3201141b28a370a6212b426a8fd902524c84511404582ba076451d8599142201142a68faf1486157451b812f0aee28e429388c9230515760ec8a3b142216643298531095a13a40a293eb0d76460c36c454d808a05742cc865306ca28dc29884ad09aa42ac274436583b2153451d40459422011451b812f06ca155476f43658a6a290c4198fce808b1574022815d03b228ec2cc86530a6244e425684d5025208c4990838127aa288c46f802506ca3afa2aec045038203a42ae83568aef4a74979454d825e4c8451185990d520c8c31e92ff24ee28e22a4d4e718e501162cc8549008a3a2a2a4c40702ba166432984df09c208c49ac938b146d07662cc81d9144613ee86a852d064618f486b41d98b324d94521856303b2261c39e8fc32592284451b85350a821f8c9428e1314721aec07e8817094a145c82d87ad244e13ea0ecc3590b3238449b2852d02ba0c2c2bb832513fa076417793c127da152443d81911c46153447e81fd1b7521ee2cc852d02ba46d446341d98aee0c944fe83590b3238440ae830b0a5a46d49b28a4310f63844329863d025206441698e23080e1cfc7f084df05d641143b2863b063242340ec82a91b4d21ee91a8917146e1bee097931e8aef4d842cc45498a92380c2bb41378cee04da36cc5391471166637d83051aba166451a8a410df6079c18285e3004a290c36c8a231faa1fcc3ff87f71eb21dac68c908d28a614d415488f514711bee5208599146a534c18246d98b32290402481e705a21d243ff909520a6199c5218a110c8a528451f459994820c14a608a8113f9151e4cd89b30ee2261a0a9c03d10f6054a182c8c10a8e1b64580859916920c8c18286fb05a23ea470b92f910e61f9a2ccc5470db22c0451e86a5176e0cb49048aa9064a4bec5d194a917324bfc2cc46d9976e0ce44538b49171a1cfc16881e70db21d343ab8319047243845d846d98db22eda5c6c2db0e962e5a36cc6d90a8d229e2a388a7176e205c40e8fe10eae1dac1688f53211a079c4318b8c914f2edc709853525922eac45390e8972f151c5db8b010db328f436c85c717651bee0f38305147a171c0f68aa9058638b48708df70df5151e5db8bb5212a079c5cb8b490a8e2ec698b8aa8972f2edc5da86430cce1ffc3b587f50eae42540f3832d1dca42347058b8d84720aa45c648c1976e2e5c5a4832d11822ed432190951dca1b0c0f382390552092c5c6d4fb155123065db8b9716920cb44608bb7172e2d241968807064a2e3497d8fb4972f144c5cb832111c22e5c5d88bb4972f2edc5548b9717731ab4289863d1f452ec65db86430cce425483b87f503ce04a43ab819d00912e5e5da931721292e26193920a8de30c143784b838f421eb41394b81869623ea59ed16b226a2cf25b0d19309792d160388e28876712b41d948f19706439409488c982f6311a451d4dd119102469328091289223c238fd07905a11c4e0f69079259916460f882ad22061c7a26dc6a51edd0dbe2c88cc50646228c1b786a31f86136c0df923689b72d14298863f0ac2464c25691ad240e136c5d84591914614c431f9193095a46b47e186e5240e017409c81590e2616421b2c63f0a460d925afc51d26952d3e0f88a64967727bc599c1f113292c6693087f48a5314a48654aef89ce18cc2dd8d1295cf192494145e78bce1f9a56cc0f50bf12afe572832d153929de33082f894ab171c8ba4a33a8fa27e40fa8a1a9457453453a81ed15bd124e7de8492943300645a74979a0ae429a4bbc0a5086d25b6a1d82bc924f499415e4101838e04049fe4925865a457a490c4a523c1246630092111d3924161088ee2914f171c25a86530b9a4452139c4a504e5202e84a8fd503ce1fd4304c757033b14cc19280bb033a33ea25ecbf1101618245cb85c717e61a9425e8abf0c7a01c47c58f6f1781227e671918c90a31b3c6d4827490171734304ca5517e22fd42c9850f0c122f022c9cbf50b262d8440585e9277617dc5fb480b97ea164c5b0880b17ee2fc4428823929562fcc322945714a921465fa859316c2202c5fb8bf10cb6249c42885e31782180499d8b3d064e2b82428cbf517e2528c52a480b97e23ddc196881303523d6c7ea87ff0ed60d7449084bd08ca249414280fd28461cd22c9cbf5097a)) (q (ReplayFast.packedGroup 6 0x204c84685e90a6a0aa4a6583a8801f4b7c9ba85e929963f543f98f591c2614f429a87fd0f86519c198944b0ffe1dac3a587fb0fb2143c727810126ce0714154828507522f3c486890b0e6a08441e5800f05bd0ea6192852711ea423c1d44911957629fc7ea83310fea204c3ab85350a722acc436c52728ba460a2bac3830a1e53045ec8ab5076612f42e484d78a1e2c34198891112262f547f588131eb61ffc23285ed0ed60d7484180fd03523e3438443838052143c2d941498a1e530455a8ad524d213441ca83a316c102e62998149089e02e4209433f867e21b20c4c797040105e61c092a8811706242988325033212b48c88325076614c47e1818909ae022c09c8847032e05e4a548313064a48fc1d680df07063494954438387060e042ec860f0ae9066e15b83d88117022c081819a8313062430b94a8831337a40c4832504f6050409c809f13162c9c01b471f864a4c0c38f498ba14a09ea1d9c325247e0ebc31f85310766090ca6585fb0f2e44949bb87008f2f00d42cb82430f2d26269498200930b02dc13d4929996634841f18d56908f0c9429888e08fa70a6c2e74549840248a21b4c1c50e85065e25687d306d20b342a482cb032e247c05180370712525c861419786d218dc2ec8531064a18fc0cb48238bc60d02209c0a308251f4e0a0854989b215223cbc5db280a177a38fc8fb04f515261b482cd059618dc19284ad0a9248a401b91b3123e0e042ef82410a6252a41a4892903320b346669393200115261b482cb04010da66f4866102720c94256863f06d248a40a0842689f700f43cb44b99f564fa2223c60b0bb11086908840791f639f21bbca650eaa296a1b2c6191f650c262c291d485cb034c06a80cf058e122c73e42bd9ef60af2119d0b721c5056e91d8d5a803b1aa48fb8309003a00647ec815b108e08cc172812f0b9a13ec4618a49229d0b967ec86a923ee0c2411984fb097908ce4c28dca82b7173400e815b108e01142b186a91fb2372c1db88c3148a11fc79e860b222e171c4c48f41044a296489f8eed0b5e3ce20adc01d108e146c8fb8309003204bc25f88c3229d04ae1de805904f500762e3801d23ee0c2435485cd108e372c1db815b0a920d9411982e514f6186409542e580e200141828b9b03e2273498742338b9a171c411415b8b8e17344c486531fb2056c8f383d882b747dc1b385cd05ca056c11942e58ca6262427590c709ce12d417285c70b9a26249e791f70d52372c191830927d24c442968df485cb12d42378d16832719343a587d322860b942da84a3028a3ffa00ec5cd108e18f4191918b0d52372c1db8513003a262c0c9815b0586186453d830510e6443a0adcfd923ee14b4293865306460c243548fbf2146056c25c84e50256101ca494193931647dc2d4801d0a4e26243548dcb076e194c18484e7218e1c0c0c9842123ae0dda210c52d0a4e1aa4095854d080f33bc223861c86ef16a47ec8ecb0255064e8fb83091fb20aa41b382c31b52183430c871f1bc229ec463840706ee064c210498b8b52208e4c4882313811c7e0fe8005092635342ff871e9047208c89f8e489313194c8fb83091fb218f415b8fca803b1734354832323ee0c247bd85491d7a45e40478c6b0a4e00749c649858ca626124c3c27b00a207524c2d193095a4d641f7823093070ce46b949499af6475a47fcf431e9e16bc77948f79e8e3d041ef8d68919724b40758697052e1872118c4ad04610a666f0927f053120e63068de1052e0a6241ad32b06624a141148c6680db01b475e91b28ca30e8471d45cb825e3eea26dc651161a136c7028835073e2cbc2e58afe8ca3136c41a8b2f0ca219bc2e58aff1c0a0e541d084bd108e4b1c1854835a2c2136e31e85e30bca2c3426d8a84905b454c6a448278352119461d45479f2a0b4a1a8c5851e5507460948e0880fb0014a36852d0d4e171c4d281fd1f7a483c4d491b50c92238403e91eb092a267486583b7073e3b2203ec9a508620d448a491311342425c6ef87ef133e12944a44005860a074403e899b0bca00144d981f517723ab2119c32311c1074603e899b004a272c9a389c880fb00944e5807d2986272203ec00513660c8447f8513003207c475685e325f226fa002c359004a272c2a383c5004a272c1248839106a0cb487a82d1271242043a187450e7e08e413f81a301fa1c847ac9413138e19248f2868b0bd6409439a82d503a21b2c002807d04651a3e7b88ead0ce60aa40f3875f0c43502413a43c583e20062127c5e30a3a443a00cc24f0032265c310868f1312147428c898f078a2632347c019132e215400c89970c42167c127882d131e14544c690090d1d00662cf80190f97167c12780710d4e262c28f89890c7a145c4c68f6f0926260c4c8867105a21d1439f87cd0e663d648228847104e26141ca8609865a383c2d2459f932a093c33889910c12264c2c286451fd613443fa87f3072a1f2c2cf898a8f97093c33888f68c43093c4c580710a2e232a304c59f1316265414d89908b3f093c25f851f0a2e01c44c491a91319093e12786090d4a17346e5824f1312264430485cd008a178c2cf898a8c13265412789911312178c71489971d5a124c34f94a913163f24310424f9322093c4ca94c11502260a297c32d100d093e304863d132214cc12785e513060c9443e424f932e) (ReplayFast.packedGroup 6 0x4b9c73480c7023e3994006800b0066032208fc43d08ce26c42ed85271add00ce04b80990065032604b8095013223544b388a112b246ec3ad873304c1031e04b80991cd217a400680970132396c06385670c163992063c097013223544b38e2b017f19242e3825e8067159c72d400d801a17dc87c400d801a002c01980bf012e026473340bfa5ba193c31e8097012a1c542eb85d51bc20704a3a88fd0a0602cc6c28d9709ba3ba46e88d8c80670034327800b0c7a00cc2ea90f91bc21414a3a4033801a02fc341863d0192031c04a80990066141c0dd8505030e33340918ff31aee047c2e88d751b7a36742f882708067193c31e809501323ebc87c8e3903720d344108db505ce493a006c69d001618f40068033018a002c04b809b0132398c14e85f71c0d0316327916a817f1a7431e8033831a063c340400d8c9e18f404d8095013236e46c7800d1f5e378428285d3053d003604a809b013236e46c78725006212e2005c63d0136025404c83b3207e00cc14c8db91b1e002c7d790f927d21b64092871880170e941d982991b1e025404d80991b72002c6e493c11815002e04d8299012a0ecc0068dd5207e363c0c38d7d0066374c00580c9018a031c34288eb065217c40a7400d874a40fc1d982991b1e061c019809b012a3aec6e484e7013602546c781871afa02646dc800d0b9a174c1ec86330989003605f80c9013602542d485c3001a36ca1d2d03f07660a640198095013602646dc8d8f01ce400409281230c7a0e942e98e3c874b363c0c38f850bb10a66019903f053203a407392dd08e60d4c20e840f0749107601990f9207e0ecc04b809b012a36546cb8d8b0d0a211c20e4299853210be19292f8853340fc9f184ed1d2a00ce81f83b30ca600cc07381bb037e363c692939c806740fc32983b30c7a025c04a809909660a6423887030ac200cc92d88a3199a361c6c485d505ce378214cc6530c7a026c04a80991b72363c80081230a0a00c431d84330ac221a434e842f0ba60a644ac88db1256409c44888488867025404d80e908f211d42c7843304bd12ce804856108e211ac89d44b1812a02641838db48867373c1108db2876740fc1d9869d017610cca54842f80e2025c04c84b1085e533c486442f812e026c21744b1812e0264a67890688670ecc34e80970136250c8c0875d29521ecc8b1892a87670c9497d86a52952025c04d83b3083b254c217893887670c9497d86a5295201c405d83b3233a10cc48688050bc6250a1d9c0970136026446a893f097a3b848dd43a9838225921d2c18709da18f432987c509de1074073882083df51b406d936103de4b2429a873d012e02649b283a5111622cc443864b06390e9604b8099074907be0f783b3012e02641d483a5112d0ea6906852d0d4e46b46ef8191031616047b98d8e874b39640fa81ed10e907be04a8099105e46043ad873304c2212206dc01d03de0e949b9862907520c9c29683230d5e024c16185f9234a23c409480db20b203aa0f7c881115e25bc0f78097013239621d4d1810eb23ea47e088af259a22021d2c09b012e0e9400e894f075224cc217c7b522c50ea600e842f074a0ea400e894f0867025c04d87b509f910be6868980876704bc8d243a9803a258a1d2c3a506461aa431e9276874b25bc04d8095013246043ad87330f26098445788a71ace246c499807108650e0e0e291c8828f052404583830bc653040a4800f028e2a9c1cf84d105362b520a3c383001e051c28e888287075304014850f070629fc55a86470cce1fd43f987570e96191c5488fad12ba3aa41948e87299a494c2db4383811605220fdc4b3095e12c43cb84d9006d0526007850f005201c40a48383097a4ce40fd8b0d12263d5c3fa87f30ffe1f243d0874b0ed616cc2638bd90c46135c94693751f064d9c2d18f9b0b521194393438387061bf4007814707060e8436286230cd61fd43e485a303ce05243ff876b0eae1294287802929820e941929067161616cc1d48b14874b2acc41e89108707143c0fd8b091eae1fd49bd8a4483f707ec007814683f701c4441414980e2003c2878029298205240fd8b5115d62d0c2f183a50c8e11fc268866516ca1fd43c89471085d07ee28780290dfa2a444688ae916820c9432386c519d2199431184a50fea2d4c1c187c90eae149c18b857f16ba168c47d81e722fa09d20a4c02900e2143c5aa91d9097a178c73f400f8706003c1d981490aea17240fd45758bc653047f5902f1ec21fd43ff83a303ce1d5c3b58b45158e450459041fb8292003c1c1850f1e4601c40fd41498766003c2f1838329823f0c04585312326404c0a491ad072a04a42688ae315122d1c4d243b3801e178c01494c10766022c8c99013072a134454d43b3801e0e0c01483b316f21bf45b443b380e2003c0fdc5e31c51003e01483830a1e53040078b5d16aa2a4457483b31faa1fcc7ac87ed027e512c29a8b5303f62d64a4e8e84801f0e0c28794c10aea003c7e1808b0a62267455d8a7f079746b40948b46801f15d41c183db0a1e530403885c9001e2f8c7f587f51fc206b69018a50801f143c488800f178a2c247f583310fea204c3ab85350a7221b45df400f8a1e00a47ea87f50fe61ff43d68f590f86003c58888bd117e0ea458586e10f1226ac8e4947f0bda06b436e43a99faa1ffc3b587ed1eb6))) (q (q (ReplayFast.packedGroup 6 0x636351818d068614fc377418d8cc640c2070c18f004a392c0708b6d033a079c5e68c0525820bcc60686450bee251434f866720fa1fd43ff8cf70eae1dac1929067164a196c92f8c2f0319067616887490ffe03841798feb181903860ce8b530bc6038495785c920fa19145b7419d81c2051c32d8601243245ac4008327185e08e45708e7c81c3190433387f51fc20b4424c8e7d01c24aaa0c7c025031e2db42e48b6f208207c4514418f8b92063c2878b25181a3edc530418f8922196c0c6d16b1cfa0c9c15485f283173014a608ac88247048c60b818b0b9a2ea2091cc110246530456841239822251c091905317de065c595418b94ce062c60b866b0fea3f849018c108317171c6088a6703e2062c5688c1114ce305416887450f9a4bdc1d0884717dd062e6088a670cd230520bec1c5025e049437f92b4824b04bc89e412394ce048c0f88d3f182d048e2e68ba90742299c90187450f9a171c97b8c14824304841288255198d048664f824d194104561c483910b89009e0b2802680830bc427b402781e206a440794a50d9a1b4436b870f1bf2072c28e8027022a09440924027804e048c0d480f1294a1b4438781cb0ace203c020900b06b20924449827d05560482092d4a50d9a1b5ca4781a901e21b4438781cb1bf2147429b943922dd048678a90871e9d009e0d480f1294a1b4438781cb0d9a1b5c6fc851d101e009c12a8115880a179a013c1a901e25294368870f0396159c013860b1e49009e02081a92016529436686d71bf2523c07886d10e1e072c28e8f710c1a04540d480f1294a1b3436b8df9083e1b2c37980412016412c40780a5004e0494230845d04e2397466d8dbb1e1e38fc78881210ba213b4284817d19b6138c0ab863b03ae0b3a0bed3eb05d63fa2092c32700c60a243ce4115801606a407894a50da21c3c0e586cb21b201048058115065614dc2294027a94a03c43658063004e0a341e685d51e21009ea5286cb0de6009c2308271024a3c3a013c1a9294a1b2c37987730082402c449832f004e04947878edd1c7e0bc42ea86cf1e2216a41bd41259dba38fc0ed82f11c29048e00581a901e25294368870f03961b3436b8df90a3a523c020900b2096018c232882711260a447b8411f9316536206ecc290a8a306a06dc23927f653ea05fc0711d5902564f78b3b017e27ac04a89d50a3a03262f18eac812b2cec04a89a70b3e0b443a287490f9a032420a9483017a36c44f740c9934e279405f89eb0a2a19cc2f289ee812b02fc4f58095137a1ab44298321058642bc420911113ca391c4ef82d10e7e1eac975817b04060f0429990571c6d02fe04a89bd017e031e2958495213102fe4f789d50bc6167c0f882d10e8a1f3481c80bd0b922a1c002409b913e347a04ac09501364dbc4ea80bf13dd026e04d89f70bee031c42f89a724122652063c3272676156a04dc00b065a27bc04a89e5109e201c4d382870bca420416893890e8643d475684f302fa1cfc11c823b01fa14547ac94130e121a342f580bc812b27bc04a89f70a8a27ac04d89d50a3a02fe2f18b331d59026e04a910b13ed026635e86251eca1cfc2ce82d0812f04a40ce4095932a0cb490489a7012a201c4ea4095812a178c4f74095865a48244d380970a3e025431f89de812f0cb41a040958a3a27ac1928176812751fc05e4033970603743df9186802b500c5a6400b801646ac750400d9fa24232005c00b233a1cba005c00b001a22bc06d88e7012a25bc0ff8880801b002c192800d01b6239c049809b012a46043ae87b30066253c2a28981065a005448d80bb082a098c6e48ebb1b1d00560059181208a022c499851f002a2012019c00b012e026c8b1808b12650036005800d115e258c04b8099234a04a481d891b0a3a45bc00ac5e312dd00360058097013239640f688808017036c0f78033017e0054006800b012e02640648307018e46ec19687570eca0d749e8811f055a22840e2882e823f21bc7e6882a8193025c04d80951b8a047c73640bf801a005405f834f0c7a025c04d8095019223341948e6f1b9206340c7887c8193003400a80bf069e025c04d8095065a39bc08f8dc8817f025c04d88eb11aa22e419c905d0eba1d7c3d9881d09fa3f3c9f988d2802b0054019c00b1116025c04c8032802b032400a8535012e026405f831c806739640f68860802b00cc00a811f831e06344704015806600540648653001a025404c811f1b6e0d3c0dc84b1104236d43c684e8823f002c08f832d1115047e08f832d10c1047e04b80991d550326006800b018f22cc04b80991d56221200ac033018e032408f85d7001a3d3400585d50c7a02542e3825f0c32173447480151042048c88b865323dd048e31e86b3024638f200ac5cd03fa1c54072930b048e4be400f818b1efe35d409285af1b8e37046cf881f002a3422092cda31b5a366c6d7835b041d047e2eb80330016175435282930c3a091c01881e115b2407c8009505066903262eb800b0baa0322063c5d70016175406485d5012a3762019c0330baa00cc0058097012a175c0638d950193047c06440c7824a031a0a7c43d0f61049604b80951b26047e233843d020e173425040c78066175c0058097012a031c6c880c98d4a1874149909e818f00cc2eb800b001a1a940648097012a159c30e8293213e360a019c0970132) (ReplayFast.packedGroup 6 0x19ac3fa8305004a091429680051d32104410f877d064a012c74782bb1c3244bc5cf42bb860a1d5c7f0823b168244bc1c8423b865a1de210fc02510e608ea106d4c10609031e43480e8802b037c00a8ba7060a031c5d7851510ae087c5568015004a2ef41928ba7120614cc05d848f169a1ab416193231316001497f83b51739031e012821f155a031c5a686d5041a201c5c8420d804a1b545a68305043e2ab400a8ba70a32208a063c21f155a00545d3832105863a3c1068b9d25da1d540638836843f087c00a8ba7060a17940fa8ead0a2e145428c8b9d175e2e4424a9472843f2d3401286d5016b48240224015816a2ab418281f50bca00945de82d11fc21d94756821f00e2468c00a421f816a2ab418281f50bca3ab41688fe10eca00945de821f002b00542cc421f8d56149c191857b235244b205ac0b517220c9415d83050bc6087c75642bb972244b428e88ab175d02d60128903235202d210fc1f10b3105ce80f80f527ea05ca0eac14901d24d945fd414981d22fec0ea839102922c6c52b85c717f222ec56090090b650756074801d17f505260748bfb0d3a409c0748bfb02923f641c8414993b612f40e28a5702922b041d992cc8293276c25e81c514ae0c940a48025113e062e03c8d22829303a42e68bfa81d351540ea814900e2004c32c869f0bee45ac34a81c10a6a45648fc91c301d20a7473e9413223e11ec3c384010cce1fd43fe87ad0f8620f410f8569097a21940c541d583aa196434f85f70d2a45ac1a586010cd61fd47f082bb08d64fec0ec42bb8bee4864981840683ab51540388e270026515432c869f0bee1a5490c86010cd61ffc3b587fd0f861fd43d687c900e207541c88b3d178507562fb8e07080214d4432883d002614d4341818b01c215a423d8e7d11de28a454a935d16d9067e3038c62810716342c5836b002d01ae4ae886310223eb2011c52d1ed9008615481e711e9004e35183470026487c2ac8013004201ac011402186463e9405993fe80270c8c2ac86a301060dcc1a280130c4e18bc73086911ede176491f897d1386119c15d80210162075472f401386e60d14041806b0646156400988410f2e067c15d80eb00920d0c8ae80b10a99103e7ce866a8107020c7e043738ab21a8c84e8c7310820aec30389570d2e157434d4083a13a020c06b892d1c910d0e6bd8048833f006c2a44083857624c4058810f06461a8c1b985590cc6103c2a1816f010601240ea819e80d71c14686806b0dde0d0c19186a3243e14cc924853e8257473c095441d8d461a5c4918930881f0c8c3518be6880f1a7c92f8b810c3910166fb8e2c879b1dec64b42059e0e384c23283310ed61d24363835d06be0b447cd80fd035208121d9d16921210e465138b6303e20e445b28a27076619a454943b387222d942c283b316a2178c42143b39a7e10bc5b343a596c62a4c2f2839116ca343c513439196c6171c5b3866b0fea3f8416881f1144d06f62af81bd293d098e0d38283122e1c3c131437b80e24c3425e436d8c02196c075896b121203d21b2c4b707125252005c00b22350d6e00590f2866b002c74d432f80161b22195c00b0aed0c76005870685d7002c38442e780161b9a172c00b08a5033600580cc85af002c82442cf80161b8a102c00b04090a66005836c8523002c92e428d80161ac2144c00b1c890a1e005901a84fb002c36f427180161ba2131c00b21990986005903684bf002c83740178016005a128c00b0d6d09360058734848b09140f88044848b093414d8244849b42540128b9f025e0b5a122c025212610b211dcaaf15423874551421f91fa176c4d886291edd080e68e8850831b2a549848ac880db06340fe85c7255601b4531818d00da087c501406d80da1a0c00e818d27ea407c07a80e10406184c34e864f119604248f5420380da063400e80f50d0603841ed869d286e0f6401a80211cd61f9475185ff1a5d01b60c692ab040601b410fc5e522c101b610f8683031a280c95581fd01c20f6c7be8307134201e43288d2f00da2af210fc18d14064aac0fe82030b8e253454182111d45080e2e3801d031a2dbc56681f503fa298c1568eb483ff179412241ef99c237ea0c6d009031906e66fb8986831b1a0c0c680e107b61a74327863d26060c9491f88e10b8e06e481380110337232c47d80b1130e043a008d303043e066c00841b98d060c9498181ef242206e20f7d23f080d063634180e10c9e21a40678f7d037206348b540cf87b6033c98585510c1643e2067c3db28aa076c083810d019e1a746f39027064a1c7c3058365131637848b894e0831b0f6c0c641db89424edc741418d860e4c0c192818d09423bbc083827b1af62524a5a41b98246193c0c7419da406294a0c7c01d23b90636327863d1c2244ac2a5901d05de2bbc2bc40e18246038401285cd181e06742e681b91c9601c490c85c9017a17dc34f93031a22413c0c78e7d185e06320dcd21905ca2bd20cec0250b9a303ca7f85cd181248642e48a6503e206745b8818d0cb61804168824f1fc22f443b28b3c831b45b40c6419d8b9a29940f892190b9202f49508acf0a9e0b420c7c95111f62b3c1848a64831b02f4532830d120a2ca2070c18d01c1008e0118af4831b00940c792190319063e035802914c22c947ab87f50fe63f843a592cd159617247e08b891819)) (q (ReplayFast.packedGroup 6 0x11a403d863d07a901ee313862b07b213a42d485c101f2018c31e8cf31986341c01f82e719da0bbc188830d02ba0d6403d40279a0a037c62580410c7e0edc22283ed070242c48e780ed18c231d40138c9a81ff002c66d40ed8b82015206fc6270c5613941f88040819709541cb40419896002c33a861d0c4e18aca6480cb01be3404076800b0c7a001408083ef19b634146738cf308ae0c44020803f05de330c07f8cec8203189c31584e481ff06d4141822d059d03ee0058cb9045a334206fcd010016032c0ab94c901f609b406f94f881f7002c33a861d0c4e18ac076c3e319e61c6c27240df9a0a115c0ae816b1c4a31d424290b52795032e313862b09d102d62dd85ce815f002c26440ad8176102202ac055015a30dc1168c9c815b08bc4444055801630f4650822b1969010e005867d03a6010a022c00b0242315c628824b18a9010e58381fc801701540058629015e02d4021804500aa02b40ac800b07ae0f4c00282c303fa18644798caf246221640db85ff198502d602280ad02ae002c05a83d329ce312a05ac055001618a4057c60d1dd102b602a80450086002c313862d05fa0d9ca584055801618ac2e08055111d02260ae863f02ca058c632894918ed0156022804b85e2339a022c043001616a415486290c7a012c15f82c703fa488457a85c90c1a1864673836729ae015477483d701d601140568f19005228ac31e8f191faa1fd418b8fe10f421eb404440ad991a4a9c63b8ca51962327422c80fe811319ec33e863f0f2a359419b8a61259a2b2a02ac04306ce00140fe800b0c7e3d8c62785c1003e00d41de8929019628cc19c8a2a8087010c0258afd0c7a0c3431f81fd19463c641078a3301d24da4515833119b9010e57e86270c5a18f40218297052a0be2021c2db001618ac02580f5210e427c0fe82c927ea317c07680af02ba055ca6b86e5000a01546168c37186a30c462480430f2a069423f814d0159015602580af02ae18ac00586e5000a421c9fa80f50c4e18fc082813b1a0213ac1f1903519e5002e005804b0cf6189c33e863d0c7e18ac30c8f790b9e0fd42758ce702da0224227896c808b19f431e815502b20c44a5c400b808a002c0574025a49a1f72005c629058e002c6ee8af4801718f402581fd01be012c012863d03fa0aa490f841f00aa30dc64e92a71946018c30685cf01f60d9c65883db191a3294147800a80ab012c5159279008a012c41884928017069c005404580aa011491082c715ea009405a40df9e3232ba05ac60d0c32012c0ae81fd1a02339c6578cc31896341c07d845906ce28cc1158a2b007a0a3c172833d19d901561368045804a012c154867b0c5a19d431e863f0c563fbc17f81fd06060a5c8e993f5203e427c07a80ed0b9e18341ed949522620f3c85c93ed01d21edc78c8cab254e054465340258096009414a86270c561bac084801f005a02347cc82250592055c3a983d1067d00968f682950096189c31f862b044a08848fa82db003e00c401a8ce705e213a427593d507b600940a188c71896124c6468c7702c231a2012cce70c520c0c2ef8295213e19ec33e862b02ae46542908172802b0cb48144005802a007408080551696001400a8055004a51b45554025804a0cb405a402580aa04040128bba800b037c02a8015000a04047ec8b4a800b0aec06f8055002a1a940128305204e011490180051fc207143b293d10b8e2eea15dc055002a171c5d640338a7200ca122c5390575037e00a85c701bd04062e3801481bf009402a8bbb16062eb418280df1696040404583310c96015455585e51bb62e94257917703ea0da4002410180aa2c0c06f8b4b060a00945dd8071020201120b3c7dd0ce6205c10241018662015400a863d03e248247568aab0bc61a947b78b8e814f14cc2474055808a029c012830500aa005431e92c50bc61a947b78b92814f011400a86a500aa18f47b78305014e091406f93d71681029e00a86a500aa18f40228023002a1a9402a863d1ede00541828245221e178c02a86a511da2e2c0f580a7032e409c5c38005038a049409786ff0eca1efc0b38fcd02020f242b881b1066614ec13e42bb894a47fa053c0150c7a443c2f18f6f15f101560128245060a0aec0228309155e19244468015221e07c40fe887300aa07ac53e8345014e3a9a1a2c1f121ea2aba053c5e9002a1a941549061154e0cb400a9027068a001405387651f990d1600a9027000a04bc4358aa283d707c432487b904220cc40f5881524b20e9c1a28fc683d70cc4324858523ca4ca440b8819103a07dc0f58fe10e3a1d3c3eb876b0b620b4c08b91af06be0df40af81a506b5097e806825e868f19cc3a487dd102e1d3432485851eca3c1c1698331235e40a49458345822e17b42f5815f05310aee06f8245151e0c141848044848b0c14022821f8ce24b12106c51f0b95037e00e801581be00541068025043e091415d83451502005433587fd0f861fd43d687a1004a2abc5518aa7151e0d1c55284a50a72134c35f4347924a00521a2c533002a19ac3568f691ed60c8c1a280bb058638b4991942e868b2abc5518aa71f4e248455242bba48a065c1828025002a22345578a8f0c860cba122c015043e083433587f5060a09140cb8aa124c22a9a122c015043e19ac3fb830500e21f9c2f18e19002a52b42cc421f841a) (q (ReplayFast.packedGroup 6 0x4d1c03bc055001e19ac3fa8fe100962b2c5b692cd007e0b4202ac08b001e19ac3ff876b0fea1d5c7f08055211a0aa406d8ed880ab000c192800f0cd61fd43e4804b16da0e443be8b6b0dfa2d4c29980bb0ada3bfc86b844f11ca0f02026cfd50ffe1dac3f98f590fea1d5ca008ee51eee346484693bb035e0a2c07e846505a9012e00183230096003c009812328560122025c5332315003e6078b4f001e2f4460785e31d5a003c025808b17d9012e0078bed17a2147495e8513181e254456781f50096001407082d10e7e3f847ac874b208a1d940268b2914ca087ca0180bd16e21abc49790d5091a0dbc24d833e809b192c19c813f20ba1a2403b82e28097303c56781f5001e2f442f18a86801f000c2998dfd001e2dc4196804b100e2b3a025c00f16e20cb4026400f8096048c4348055181e2b3c686867103ea2dc416887451fc21f343b2895f001e02f203dcdd7063d012e025807100ab048c42f8acf2696303a026d20914c9012ea2a8122808b1cfc7ac93dd1c25010e56681eb140501061d08004807f1ffc3b587f50eae4f44846804d1db100f603c8590807717340024039868e059a017c1f10ca1009e9238cf70bca2aca007d4ab0cae02a4291893480171d843dd82710522019c16f400781fa06a412640038006001c08583fd000637dc046804f0e15001e003800b0cea1872003c007000637dc0018ce7001e05bc385400f800619ec33e863f124d001e003847919ce000c005867b0c4e18b433e86750c7a219c1b8800f02da05bc043870d03324b6418081bb054603aa007c0030cf619f431f82bc800f339c31f80030cf619f415e80030c4e18ac0b684e88007002c33a802f007e003c00184990c3a0ffc15281b70911000e0078003007e19ec313867d0c7a18ac01384eb000e0bbc98d8310800f002c61f8ccf005e010c1ed804519d6001c7714027804e003c0e080030086002c33d85e908f202bc34982a50c16437c2ea835727820b6c1ac8039187e333c77187e9199100e61ac862b007e525416d800f0006002c177810f022200f401c8cd919aa334c6438c93007631ea01ec003007e18fc6228c311892310c61980ad186a0ec46bd91d7101100e60018043007e00e465e8cbb1982323c63c8c850077058c1d84039805e0f6c11681530fd200640448c90801f003c021862d0c7a00e453b807a8073002c0078cd1008632e41408c4101f203ec01783db0c7e0d6415c873920960f1c8a38081007632940ae894918dd003e0078d030c1600e2007c02f0cfa00fc005863f001e12641ff804b001e010c02a803d0c5a010c31e8a77144100f6406802e801f189c021862d0c7a003c17c800b0cfa19d41b8400f805e19f4005867506e2003a01cc00b1cf9000e01380030a0e189c01f862b030e13aa001c039005e000c01f83fe807318a42234003805e030c1fb867b0c7e032c0058675005e0fdc30e85e91896010c02a803f07b6009c29a800319aa32f46548281007a4a0412480408007002c01783f7004e06ec06186750c3a000c62594c9007202cc06f40398086015401783db01da01fc01c803d18a103b60218055005e0f6c0058cd7197e32ac62e8281007a095494040df801600bc1fb8e7d004e06ec06186750c3a000c021805518960f6c33d863f00b20efc2c08375193213c406f8cfd09f632aa06fc45b0815032e59390a108961022061c6290bbd02b60138535001619f461b82750081012e02f8b2703fa02b4853400788c6001a022c03f19f1010e01780c3093a009c2358629008637b443d404380860114005802f01861264013867d0cea070462083710096003a021c043008b012c01780c3093a00fc31386750c5606f42e48227005a408c2454043809600bc061849109321274013846b007e0f6c005867b0c4e19f433a863d0c5613ac0df8ded12ca0a842e482230086080c00f80310f6244a4022815d18e61fc41868c58801f18f4228800f0df1012e01f86270c56012c27540c3807e00bc1ed80270a6a002c33e86750c7e18742e485bd0bd24ecc8ba91f504ea007c01a8041186e32b46508ca91d66327c651806308aa09fc17882ed18ee32940d88de304fa1ddc20f83bf0d72329a020c63d0c7e3c640748040807f312c01783f1007d02be34982a5075101ee1868cdc807f00bc1f78cf31a0200fc0618caf015e02ac03d8cfe8187002c66d802f0b920f6c33a81fd1aa209248318cc280f7002c33a861d0bd2009c29a867d0c7a17dc2ea82751e32010635a8a2a805f312c013800b0c7e01ec23a802f19b633cc1db94bb070242f4270841f18c242c48e78c8318ea03b40658cae805f002c66d807b000a0f8c680802708ea002c33d867d0c7e037c0178495008203fc218843d0ff216a42e08c611986030c4bc8cae81ff00141f18d0101be182c6838285083e18f467f83790b9e16a43c540418c16010206fc00507c6009c03d847500c614d43138c9b0c1613846838c83050a058c0d280df0ac615049ce8cff08be0cd206fc63d0c7e03fc700407b800a18fc03d80de81ff01c42078e0c81bf0edc412407b800a209467c863f0cf600bc00283e1083e009c00586270c56340466d84950872111407c8cff18c200e403d84eb1eea13c43b6929a80f7182c013846b0083189c20e891904d9009e313862b09ca03fc0208c4b01be009c3058ce71a0a) (ReplayFast.packedGroup 6 0x54148868b56811348e432390f10ed63e0c9ba8331102648549b38465050a06a407e8e2104c1021e04380e90df200a43fa87f30ffe3f843ab874b0ed60b441698047011202367908b3881130d7432392e9045201aa043c0e9064a1be401487f50ffe3f843ab876b05a20d740f382a90c4101b607e824c80ab008c07480290fe61d2c3fa8fe100aa190c0368249010e133458d8f870721021e01487ff0ed61fcc3a58f590fea3f844d7884520d626ec70982d125d24d9c1408229063901b607480550c8600a43fa8fe10ffe1dac3f98f5900da26bc422906b13b6268c4dd8e1305a20d747ad8e4f0352095c15882ab08ca41fc175406d8c8603a401487ff0ed61fcc3a587f51fc213341c88b1b235e41940bf405581d22ce44f88f8d17f9012e29980438006462a017c003080500a67ea843e8047000c01185331bf9008e90f80290026008c59c866b0fea3f846f2864728520122011c0270cc600bc021831101163f543f98f59000a0edc78f80231c19010e7e18003000a009c7ea87f31eb21fd43d0802f00521ab401186a117a612f4978800e805f02ec0178deb192900be33183111c2d009e00193728047000c19186ad0586082493b800f801e00bc0118b6d00da048c0138aed008611ec3528339069e171c52a8a2927de3b9a021c02f00462db400786a51452012c4db8043000601540028079005e008c1c883a1262a0fac54a877f064a1e848978f672335012e02a8005004600bc514800f004e2bb402583910742194c2e38b6f0b0a084497b81930f8d012e0138023005e2bb400791770b8e128c3dc8b6e808700bc011800f0a62211c8c991ad152a0e540e8402f803a003a013c00f003a008c02a80051452009c4db802f004614c48c9808b235a0e5454a81291c122db2017c391005e2db2013c363001d008e007802700da048c0258087004600e42f2889b0b8e010a011c0870096003c013806d0246008c0ae92ab015e4ca492c932b102a03f42b281a908ca0a1403282ea810f022428980868113009c007806d0246012c01c80890bc6021c299890b03d6291a044c0270bc6003c8cf85330b8e2f3a043d19f001d012e007802306c6012a03bcfc300e1012e01180271f86285c0f8804b16162c5c064404b801e009c0368123142e0cb440392091505009e0118fc3011a009c198868305b60d640078a6124122b2c19285c7181a080c108834f1dcd009e00781230096048c0118a6101c202340138acb117648247268c0c804f003c5f48a6107b60b6c8048bcd019e0edc25d85c7073a11fc8db8eea8047022405385630046009c04380771649021e0118027164a14c404380a707960222011c087014e0714011808903ea50fa053c0ad004e2c940538531015a02240078c050d4e0114a0e40a7815a009c0598b25014e2fa2059c0ad004e022403b8b22814f003c353852d010e029c04440ad815a003c2e38087004607d400780b3252a030c328803a81872fac6d88a528167008c0fa93310fa21d2423e40ad80460224196920914bd008e0448087001e008c056808b00ee023405984bd0b9a00140178a5e816702b404580b3010e071404481f1287d02ce04381c501121bec52940af86621d0a056c02306b2063456592ab03fa39da011c023010e003c565852d0b9a001495581fd140601e48da8d2e8047000c00786a70045029e0228f0c811b009c5924089801e048c036802706b24b52043c00f0112021c4d0832d24120062043c249064a023404380a7139d021e4d0808b083e003ca3689e125ae023403b89ad010e009a046c00f0113048c03689e2810f03240f887ca80ff0cb4347407780e20cc403b807f13b2021c3a68765102e46bc7cd835d06be384c140853b0532046c0898fe6810f0cc47f087570fba0b44169808703ce04b4044835d04ae45044d04089838e070c3b387630ed21d3c7ac87c3235e3e6c7839467051e0a1a043c2d3025a0b44023883f0662192c3f18fc706be14f495f87670e9e46bc1ad84a7268a166c4f1407f86622d1c7e6812f0eca3f840ce8be880ef0cc449d84bd13c23c34097873f1fc20e9c7ac87651e0e384c1ae835f051e06a423280fd0199009e0078077004e51b45654077804e301403b800f14c21a94565808b204e2fa40be89e280ef00ec00740558b9a003a025d3651809009e53081ed055a009c87a8122804f003c530865510b5003e0078055024603a4434807f0cd61fdc02580270fce514485f404b801e01dc02a812300fe2c9433587ff0ed6196c300804b16da251459e407f80aa003c09180e910d2012c03f94c1152901fe03f805501c2003c32286670fea1f247c087ff0ed601dc09180e910d2530444e8a8315660206300865b167901fe02a8123001e03a4434807f05365304566407f80aa048c00780e910d2012c5b68acb181a19ac49a87f50ffe0c9c7f087570ed650441ae407780ee01fc02a8123001e03a4434829b2586414a03fc00300aa048c00780e900960b6c2fb886901c20f6c2d489c100ee143c0a3926b06aa18bc1898cf504721b3c0fe8ee3119e01fc3ac8f5300aa048c00780e910d2012c989407fa56e003a03bc0550246003c074804b0c8e21a425f8b6d1596414c194921320ea07cc7ef917302be044c099405580ee0154025800f00fe4d1c54a407f801e01dc02a864300fe226c197407f801e))))) (q (q (q (ReplayFast.packedGroup 6 0x37461491cb004206f4045851f17f503760e38bdd036e0c5c25a802f16fa149c4b886830a8a155463880dd02f6147400a81c91f760c9c09486990e560d2449641c7836e12d40178b7d0a4e071c2a2855518e205ec8dc81c9837a311c9aa8070838f00bc5be8c292396201c56e802f16fa0cb40e1d20914e506de25a802f038e523488581c328ca472c0bd81b6838f00bc5be832502861a7c61481330019070e06e8015116e30a20dfc143064a22dca4641bd9ee23ab44028673208a1d2418c877904960c9456e41bb8d5a05ba0d8c13f16f9049e0458bfa80ef5154614402196fa005460d8add17ba52343cc8021238a2fec8808f710ebe503c756402197ba146428f800f03622fea00ad48d17ba147470d8eac801b00341968c1b12e2022c5fd852f17ba00540e289ef064a1984010835d055201dc29384b5062e050c2bf809303ce032c8479081271205ec11c81270835024e836824103b101de192800f0f2e522c00285c9160e02f411c93a328fd00863b287630eae39447ac83190a4e08e40079413012500562978bdd011601c45fd832d18364f4400a87650ed21eb43e18021001e3ac425284f9084634c2010c757064a25c429383170afe23ec3a193270631003659b864b065a306c00685391bb6512c942932b102e20740f382570eae2b741929032801b0cb41ac800f2166149c25a85350a1a05ec0dd8077001a411c010948c837705ec03b81b796fa0034403904704ae2b7203bcc1b16fa05eca008fe30ebe0714339807713dd06c660d80dd238e04a40d8873f05a506c6822902d0a8205ec497940116f9012e5fd804b16fa06c46148b7d038a1bea0d8cbfb0cb21a7c448404b8646012c5fd851b291a172a0d3c5630a6212b4045948d034e06c40e28b7d036b0c8c02141b18ad61efc7f08f1905a1069e29a91991d6230a432c808682f327bc97f8e5717f505be1928142801b0034a00407b80f6079c168873f0e8e1eac3d38272829707c42f18005073e169c3e7878302f207c42f18005073e169c3e88723083e069c75c81b100e6352c0b7816d021608dc0ae8def09ce38c473993b7034a03f42b1814a836300140f8839f08f606d4192861901b609ec2898976834f107c1fc83b7011606d20bcc41f08f600141e181b107ce069c1db81791bd1069e30c85c1034e3aba0dac1f1000a0e7c0fe8ec903e207f4002841f073e178c2d387cd0ff606d42e386190c2a19741db946f095a223c7e1866b012a01e46938315070e415433f41b583e200141cf841f03fa06d46948d27076e173c3368dca836b173c352847b1a823b241db90ed0a52445c11041b188f600141e1913f07da0f9c1c68eb90b9e18642628eaf03ba069e1168e9e833b067477e824b1d9106760ce83df1dfa092c766419d9a5e092c6a1419982de3af20c6ca7b07fe0012066c0cd255100ee1cf803a812f07d4464401185a20b4c0f380968007000c008418180060ada09bc003026d05fe00185be82fb000c7b64177800631320b9c0031ce9059e001896882cb000c3504163800605da0b0c003084d057e001850082ab000c255415380062c120a8c00324d5053600187748287000c93b413f80063bd2099c0030ef9048e001829e8243000c63e411d8006337a08dc003234104460019124821f000c9cd4105800651d2080c00323dd03fe0018f6e81f7000c9d440ed80064c12075c0031fd10386001838a81bf000c30d40db8006435a066c0030709032e00181d68187000c34040b3800618ea056d2f51eb9029e8fe85db023a0c5417d408d800618d449b406b800619849df863a80c3149400740559bee347a011c029028e0014011866300aa018428783b7011a3f543fa87a100d60e848268e8d015a003a035c003005201540a3806b0efa43ba035c029011a3f543f9874b0fea3f8403581470ac60cc432182d105a607dc8d786c3061e45ca046c0550052018428780e900d619ac3fa87ff0eae1dac0468b2117925304a699165158d02367f0912f1e1a275a030c05500d60014014802300c20226001877d028d018603090ef0a1e2f6c87f808d1d4101860ae80e90c8e199c28787f50fe61ffc3e487570e961dac04480a7073e40bc2d38061121e0d7417087e11ea5029e32386670ffe1fcc7ac87f501d2029c1d084d12206081455d40a7a2062ac2044c6470cce1fcc3a587ff01d20224401408da20629fa035c029028e0234053850f00d5005e2be801680d7022c972846d00d5029e002802900460e441d08147011a1514053850f076e01845ae8545069e1fb479640ad8a8a0c4c1a787ed1e2d029e321864715ed023600280290046003c02a80e907223a343d387fd1faa3d5c57b40558052051c02a81410272143c045806b9bbe0eec876891f246501560149235028d00a6011805500522bc4045820f20a500a602a8fc300aa14c4014865900d646b411890ab09c2436a043c5f7039101ae0018659095a14c48d69191046223042748139070205e46ee863b27aa28640f094aa8053021c04680a715be191c014905324721fd43f987ff008e07b43ab874b0ed601aa053c08d20ee1bdc68d408d811a021e04580558046001402a815d01d2021c1c888d715e22dfc01492390fea1fcc09681311fc21d5c3d0874b0df24ba44098f5b242a0a3c95f8535036617a405386bf07320d6a053c00f0302) (ReplayFast.packedGroup 6 0x47a008c01100ee172401440118022012c32f805501123e44956920d17290226099801080ab004402582cb04ce504c2fa86ab27e24182008c66b0fea3f843ab8055002201542fa9157001e012c16682cb2906104ca0986390cd61fcc7ac87f51fc2197c01f842b020a1c549f882472676039478e8175041219dc33c82cd0596036c98080b880ab012c16586390cd61fd43ab8fe10cbe163c01f808900aa487ca0985f51f22041412392ad0b924cec88b852705261f7433c8163249901560258325290617d405482cb0c72197c04d86770162015417481150c2e26140b340558136185c02a40b1a11e080202ac325290602a402582cd059609ec05880b712ea24541c484170b92128402a80048137012c19294830cd61fec390865f007e030c04d820705d202cc15482c5046a01cc29385c909da001421d922d1a3d02ce33587f51fc20c94a4185f50c3a40f42e484a1020e4fec13d409b864a030c2fa858f0b8a149c956408980960b2c31c866b0fea1d5c28980710112026c03b8071282621a411c929901023b645b9409b80960b2c289863900e2022433587f51fc210ac3c080808097012c540804b0b1e405c075865f0166128c04d8411238219aa04dc58f001e03a433587f51fc2478451582d08097163c07590170cbe02cc2518179013603a4007866b0b1e012c57d91e12499026e2c780eb202e03b432f80b301521e5c090858f0c0a03ec05b809b0092478c09dc05b0a99026e05b832500ee408400784a30cd61fd43d694830b921004237897d076e13fc0bd809b0276065204dc0050cc60c5404d41798266163c075865f0166163c90f94830d562b649f14023875e008a0bac07702e34b3456f41638476057e03b9122810301dc3388080828f01dc0a38c1d28062b4a0a3c077275607148488ade8103147494c90cf16ad00fe0a3856300ee0204074807114ae29d46bf8129007e14cc4058a0727b206d4516403f80ee02040748a75212a079c7ea8049007e28b2040c077028e14c40af8a750102292c28e8e1f10d21cb2040c07702be29d40098a2d10ee0ebc011866b0ffe1dac040415f9fb63f520abc53502ab44240074147828e01dc0aa8157145a01dc43b866b0fea3f84168803f109a29d20abc1550d5e009c093921e82ab01dc534414780ee00a4a718a688113262402440778112022c03b408980ee02240aa81570cd61fd43d080e9028e198c0af800502c6003c746839102e2164c0ba90a9179105d658c866a82e3055c33587f50f42057c0028163001e3a341c880e900ee051c19287571fc21fdc296883b04762f220b1c15f028e19ac3fa8fe102c6480c46141638cc601dc0a3832502c605c42c9815f0286149c33587f50e820edc002861701b6173c13d8f091e7a1fac23f8d5f045e29120b8c077064a058c038815f000a050c33587f50f420e842678129069201dc1928143220e185c13a807704821c020afd4e301d201c40a3815f1c52528c52e861f14a1057e0a3866b0fea3f84074815f0bc606b20afc1570cd61fd47f0814705a252b401f8e8482af051c024815583ce34fa09ac533064a33ec81d80df048604d409d9166828f2a0403bc077243e04f63568127864614cc061411b8a16003a068c53102aa12bc068826f032242e203bc147024e530409e811b0cd601dc7504147829a04f6a608157027a486445a413d82ae5304331813d153e03a41d787d2827b04f40ab866b0ffe1dac75080812982051a0abc66b1d423f840ab41278cd63a847f0812702af0b44a56803f041d049e093813d245e2134a608ea1028f3f849018a0c824f04f43358ea1028e440c09380779fc20b44901803f249a01dc4bf829b15c5051e2a2865b02a101de92680770fb9049e7508127152104f601194e3028d049e8fd94c1225e0e9414d897f1535046ea608a970cd62c6454840dd8bc6206a03dc3af001e037403d8e9913a21fbca29407b81ba0ebc85f87e715f601ec3f740dd8a620ebc0fd879711f101ee00783af10321ebc8bb8279094618c431a8e4102a2493203bcabb0a3e2b1a025c00f0cd61fdca298e272042145ca6d8a44805f4c0c1ed869d10d20c9491f80c311f640240dc80cf1a9d00861ce8004802b120c87e400d802a00340d840158042005403d4021802a025460d800d16fa49140254015805e0084007800d16fa0c0c0ab8077000a005460d8c2906463f0c5fd948b25fa2f7409481710da501de0068b7d12e200bc1818077043a02149684077802a30a405e800d16fa00bc1818c1b0042003c191817502520b4c39f8f5928fe0c9c899402f802a30a459b83390c96306c0068b7d005e3f0c0078bfb048a512c2528583102e1d5c3d68319047a08e420085de801b005406e8359239630a4006807681bb14b406e83250235037600a8359239601de0e18adc802b00543418076802b00840078015012a306c95d92ff17f6069c00a8021001e4aec0bc407b812a008400792ff024d00567e19455183601ec00a8021001e19645fd80dd28aa306c03d8bdd16fa25c48b58087064e070429a83611fa608e412080050632122c3ab87311cf901ee42a80212576003c0af813d00f62fea09ec0bb064a04f46b1415f95ba03745be865922d60c9c0e140dd81ba196441e88df02a103764b885f710823f0494b85cf02be0bca010c527005e2df40db81c717ba)) (q (ReplayFast.packedGroup 6 0xbc32d80b5017a0bdc8b5808706c20c9c11c83190eb23ea4901804c807700ec06280b5017a1a7c08180ff10d2003406f82f70721040e01d80c5016a02f4056800d020316140ff40c59d1200ba01dc03b018a1bc401740c5807621a434f80ff0b9a00140628ce9064a050c0078391094a467c28980b528aa00bc08091d11dee409c4dc41018f4a1ea43e6874905a207c4517878f1449031601d886907221a7c1928143001e17348cf922d01fe0014a2a8b7316ae0e7423f8f3d019e4bfc4dd403b8b9a193c05a81fd005e18047ec820f0076031419385f713820b4439f9045063208e467a891d0b2a05dc46c82ef279d00ee017864f016a083c4718b7b15361794702916b072a00ec1a58b5906da24647f640e7873e0012061c6351ff902661278022807f1e54756402f807e193c0c7803f0b9a001408180c3107a003c32780b50d3e48044a680e700063a04080802f024e13ac0b681870132043ca2383bc813307f48f8945500e2193c05a8d2d084a20b46f088f7020a06745008a09140e12942d585ad0131049e093803f0b9a193c05a800301861a7c740850502be37dc0ca415f807e173432780b50006030c34f8e8109be049c6299200824f00fc2e6864f016a000c061869f1d0204049008e431ca613aa081c0c3007e193c256917723b904060c093d481cf030c41c803e8187007401fc0c310be00fa061c659243217dc01f80b5010e45ac0e085cf092239f414b91c3033e107201fc0b5017a00fc02680e501862414186802701c64b343a287cd1b620032061c0b522d900fe00685e301ce051c06181f1004e00fc02483290681039e00685e3016a458405e40b5816a1e02061d4550d3e52a403840b58d3e03fc49a80b5052e195c6fd94130202137430140b5926a07bc2fe869f0c3a121c24b88fd282502960a3901880b711fc002404383e20122014c5e30019009e01386ad01fe010c014911726160b0c02d932318e606ec2e782f306ad00a616186ad0086022c07f83b7014a0c840148404814b187405a818c80b71ab4190808b0086227c0618095000a06ec07f922d024e357c03c8023025e057a021c321008614cc02d804d02ca016e0b8847b0b9202f4081817504820614073909d05861ab4639833f0642010c02d8e2d0376003c299808b014a144c006816703e212943dc80e5074610da0b8c1790b9202f40068585020605d412081850322039c84e82c30d5a31cc19f8321008614cc30e85e902e206ec007808b02ce07c476d41798b9202f40068585020605d412081850322039c84e82c30d5a31cc19f8321008614cc30e85e902e2059604581650045016e08181750482061416186ad04d605e402d818883234274950418998d631ca0c2d09d1a6505e60ba826b192905d61908043213a0b0c13b827500ae05d40dd818882eb015c2208d7b1741040e16183210086040c24e91a68207040c4c3417181ca01344c1808882cf003401181f105a21d143e6800d0d5a022c01180ff01d2178c81c85c90179059600681650f9a17243c780bc82cb00342f19144802b0614007401180220052006c0110019058e00881be812b004404a415f80220dda0a8c011157d053600883fa817b004405e414780223c6209dc0110431049e008883682430044a46411f8022114208cc01128f50456008933281db00449c840eb80222dda074c011178d03960088b1281c7004455c40df80222d6a06dc01117ad031e0088b1e8173004453640b7802229e2059c011158902c60088ad6815b004454e40a980222b92053c0111161026e0088b30811b00445c2408980222f92042c011167d02060088c0280ef0044545404d8022293a025c011141501260088a30807f004450f402394b60046011801105861ab4093816500920d0c0c480b7027500460118325002214cc05d887f01be09ec9fc90a6802702ec07f8533064a184430781110d81004601183250096003c01f8081009a01dc3cb80130022198c3358e7b064e1be4854909503ce3b540458a77072218dc49040818266008a026c023049201dc4aa8b731dca42540e7804c807f008c0258797001e01dc0098011007e25cc6138bdf16fe19147f58fb7026614643fa8b39183a41d483e87a10f5a04a4040853501162ff478592f113e200149d79195010a0232040c00f0a32004c03b8011184e1914040853117fa038c4324081802601dc0078081235a2ff2040c023064a1294056404b80ee004c0118325002248fc0408c271fd61fd47f082d103ce0c940a185270095020601183250a4e48fc0a1909503ce012e2bf8317004b23ec0494023804614cc0da866b0fea3f84009803f00ee057c02581708047004c33587f50046487c0128fe1007e012c0af402580ee3fdc012404b8cd61ffc3b587f51fc200fc03b9403114a012a03dc3af0b9d008e29881b500460ebc0444023802619ac3fe87c30fea3f843fb803f0046003c04494ff0856447444a924d00f61fbc1c1815e80f701dc0ae807a80470224009866b0ffe1dac3fa8fe1007e507ca7f842b01021f743f7814702bd004e0088663002603a406380230136196c29885f70c02021c2e78e07075e0544281941f09aa0404053409b8046031c0748531003e05042fb860109aa091c48e402381d2008c063814c8113004408c405581fa098a025c2d103d20132014cdf70dda) (ReplayFast.packedGroup 6 0xf406880cf004900f6061811b001e03b406c8024802b0ca419280110006004c006923f0bc60224061817d016a42cc29a811b001e03b40bd80d9208e23ec0f380928027009c0088003002600a404440138026004401480e88027004400980290266036a009c00d0bc6037c1968175017a520c2e4840100821e8a008c04b0006004c0068671002202040208dd7229d0046208800d0ce2005401e80bd2826520c11c840101f2004418c85390eba1d7c3d9881d1ff613e200ac0130096009c2088115065a0054075403d8c92012c0138411007a1a2c8de8816807b14bc01e404b8822000c009800d0bca19c405980a9016201040259483017a1614324806b00c218942518155020614d40bd80770cc2048c31b81b502a605441604077829a41a47f2406b8c9219c49ef404b88021e8c07c40158a6605c407f80bb064a03e40358173089a183c3c2812a8027004c00185c9017a012c0138015010a02dc0468d45242d00560258325023a004c0018027069e047c2e480bd08861244101801500c20554067890100ee034447d85fb04820a9a00ac0bd001a161404a801501360914063409581720914011407781f2055477c816e8097000c009800d0b9202f422185850bca02a40a6807700960056108920b18ce1d3429a93db02a9004e09e8661001a0e4c2f280030922172405e85850026029c0598151015219242998dbf122a10440588245016a03e4081801502c1004e04a80fb0922004c9cf8dbf0902532c48f40958922165c9cf8df10bae33ea048c04d00e1022e01086be80d70184225405d80c203e4224404f8c963f1a026c08b03fa013c026808b1f86000c9228313023e0d3c0a38eb6809f01343298fc3031d01362988197095a46b4094804d22720074035805d009e027c01680a3115223740818fb1012251444b988772462501a048c84b003a237404e895b038a145412c92311b31013e8d6804f227101ae04880cc80bb01748d6804d095a160c89c80951ea2013c03580a101461c6c2f040958d4a013202ec095009a44e41ca801d235a04a40cb80031f86252c704801913f62814a758a0c809f04e402e8661032e12b462d83ad009e048a066d027292e0fbc09b4095809a198470884110b9a0e1a026d1ad0252003409c8141009a065c6788c5b288635ac053404da35a050409c8197024201348c983ab072a046462d404da48a3f0c04a91ad0cc2065c256814703fa0c5475e80031a4e013403c8ddf1b4204ec06684eb05ea3ada026c095001a051c0fe8ebd02c6012c0268b5f0171046600681191c0905de0fa8e0482eb19242c28244812f04bc04b41718a2a00ca0b7c0cf01a225920b3c0410019059646289c482c701e4693415f83e20032002c3e9000905261f2800482870f74002413587be0012093c3e1000901d603a800480f301e4002410f87360012082c4f12001003e286800e8207144400740f9882a003a076c419001d03660c1800e81a3154c00740cf8aae003a062c541001d030e293800e816b12d400740a5826a0f0204cc6ab20c102466f380d8810f07545fe407b81f20caa027c365071d00f629a910901d900ee00186a50b8e182c1f983fd00761254085865324020b7427580c309cd00ee1f98f7f009e0ff46fb810b0ca6480416e84eb09ce12d4235821b0ac100be2d78ea2800701ec0178601007a000c3058f7f1bc243e400d8e2e800700ec1ac8003005e180401e90e71cf900f6001802f00f607f42e68005007602d4a2a869f138200f48f58795127a0714052403d800600f42fb802f0c0201ec05a864f010e48640fe861912321cb4061817723e1000e03d85cd000a0c9434f80ff0122033c91f919f0c9e02d498190270006066a048c32501224c0c91f8421005d0246434807b233e1a7c07f83250b9a5154305861903b6041c6f092e124ce35ec8eb8828807b00bc03d85cd000a00ec05a94550d3e026404884bd2952409c3ca842b0e8a1f3401e8ad313ce29a415680790e2500f64af8ad514d600f44f44091813201ec01d94550d3e02448cf88690a260524813864f221e369400c409180760264300807b0b9a001432780b528aa1a7c06281490a62409c0688877003215bc0e28da50122292a068c07b0d3e409c01d85cd000a0344a248103092607140c5410380f61a7c04c9455018a052481385cd01a2512405a943703fa00ec0028ead23d6147428a860b001e497c90d83271232482455b40d181325154062919302910316a2a80c503e2443c702914b00e1031603d803b013218042e680050c9e02d434f80c5140221642989027003207142b78da513fe024628a8919001e024406894371279031601d807b0c9e1a7c813910300321d943e08fcc8133515401d807b013212fc038864f0f820d0204cc03b28aa12fc038807b0c9e1a7c01f80991122029681384928133515425f80be80f702d4a2a80bd013200342c2807b097e01c4052945500f612fc038803b005e026406286010cb61a7c0b185f724322cf4043800f1c0e1d9429a84a50802456a03dc0c50132003405a81030bca01ec05941038132051c05a80bd28aa00340628585203201ec03840c58132003405a80bd024203144f980e2818b026405a80bd28aa00342c2814712be40643e8851d0e9210aa04cd4550d3e03fc434800d018a12f404c80e8818b1a7c0b780ff001a))) (q (q (ReplayFast.packedGroup 6 0x1d24786800480cb19c426184c102b60b4a002c149239a0012027c04d0056010406240098202000634180010012092416d80f5018e0b4439f874b01f6482a007c22323e1002616d868301660cc40009209049217ac2f686490b5202640fe815d00123e6c8d785ab0b5e013c071800f04723b0406c802b030211da027c3310eb21d5c7d487df0eca0b4c08b835f05320d72007c33124120b6c82e886301c605ec3b2824b04a61c749428f71094613d429a8513001d00263a6874f1fc21d5c3b3886305a1000616d85eb0bda16a434185e90002084404c815d00120cc441a9387009e1d343a781a91fc21d5c3b382d106ba07a415482b300f6019405980cf0c3a00ec69a83250405019645282d50631002605f82db0132057410886490b521a0c04694cb044603ec90585470e9a3f843ab82d100124f1c18d81e9047e06ac86e400985b6026434182d103d202cc9e380fb0d76002471a80db05aa39e407b8d34801306bc82e4001818e17b43248331020e01940008009018243c440a874f03f21d9c388948706b9041e06c83310bd617b432480071f3646bc2d5806d828a041c29a806d0eca1c7425184e880db0d7c036835c820f1f8c942806d834a01b2003c6c70e9e20743b3868b06be001c1ae41058b0a0cc4324804f05c2319c0d4874d0ea21d3c7f087d90ece480c2da835d00d201b2071ca1b1ea6031a02fc05f1c6d00960cc802481bf0bc401240db82da009206bc16b0049035606f802481a70bb401240ad85de0092006c00d1659024e198932b1c26319c35d87e303ea205c10a81a501fa3f8416990651c42521a047c0411ea9018681d849280ab030c0884053809a0312028c03529d2010a016d0d100a200b410040359e6a35640938f30805b00d400f80d7005a042c0848003019e00f41ec808f00c2401c026805300a9018606d809301be023a00ac061002901560ae8043023a3cf479c8f091d2201a422a805480873cc479a81431e5900c678480d31a9100b6026801f006a035c01e83d929ca06340868107005a429c19281fc805b00f406b803507b2010c02680ad0006036c067809329ca06340868497020e00c4305802d05e2082a016c635003e00d4016891501ae03540f2949904b6078a018c01f006a00b448a80db00620582056d307006a013406b803d07b2038c2b9852b0159038e24f8dfe81a704d478740ad87720632021c0d7006a00f41ec800301aa089406980ad0062010c08280c3022207f404c90c929ca0634013810d23e2046204cc0cf0132038a021c0cf0006035c01a803d07b2013406c80e329ca010c0c6849f020e4814105411f8006012208ec0ed008203ea010c0c50082008405c401d803a34aa006c4db001901f603e800c823700747f84119803a288208ac01d085104468cf800c8207007450740fb803a1be207cc01d0de903d600e820e81db007448740eb803a03d2074c01d27d9039e00e93c081cb00748c740e3a402003206fc3070019036e32a800c81b3194c00640cf8d4a0032066c01d16e9032e00e8ae8818f007451640c5803a0e4205fc01d11ad02f600e8a24817700745ac40b9803a2d5a05bc01d06a502ce00e834e816300745b940ad803a0d32054c01d1369029e00e89ba813f00745bd409d803a2bca04dc01d15e1026600e830a812b007451740938cde0032046c01d1531022600e89fa810b00744cc4081803a2a6a03fc01d16fd01de0068ac10186467a02ec01d02ba0c2c012404b824e3b32024c04b001a01dc0248a6f0a36173453a804100ba10d48cf8a2a80ef14cc0618a51094a3ca453a406b80b63f12024c00d0822294453a85e30d4e14b40be8a2b0092506452e404994ea10447e180490031017600685e5233e2832024ca510092012e0268a5c8093178c1064043831e003201fc79b003b0074006403d8b8e003201dc03b001900ae2e6800c805304bc0928168804f3cb479881351ab10096911800c804701e411b40118bc60042006c04d0019004607394be801b00340138011028e02fc09f800c802b03e4225400d801a008c03880110029008e0088029001a01c400183251d5a1a3c0af813a801b00a40068023004a02ca011c003001a020401481150045006e28b80c51a750036014801b002200ac3a2873f0e923f843e68f59208a1d940069101026600f4196908d055200fc0718d3b281a026201fc1f50c1100f600680031e3602a2015c00d0006480c05b802900220034901856305a60b4409781f5007a04cc015403d8ed61d7c9e8908d28023b6407e81a304fe0ad439d81ca8057440420880e28053006c0088029001a04cc0bb80ac8053004403886730e92003402182d08037006c01480ad072200ac01e80de8053006c1c883950022059c0148749220219cc06f851709220172014d2cd0091006e001801b01020cb40128023016500960018081065a00441a0813300e1008e90480228037000c008801b064a0094038802b005200f61d1800c80570e548c48166805301fc0444025801a538c020401b8022006c006804129c60044038803e8037146c00ac1471d59004e108922a8023004409080270026004400d80150052037a00dc3250142006c015923d23fa030c088401580260054061802502f9005600a83250026004401480b503ce000c04480e50cc2032c9c490f504720aa45834025816a) (ReplayFast.packedGroup 6 0x14cc96285e502fa2a32017c04d00060074006801b03e22c5480880c8801b0bdc00680010c92006c0f8801d1d4e032a006c0cf0002192400d81f1003a161406c937b0faa205c2d88687078614d42728411016a14e40064027803600ac2c280411295006e00d8019025e00bc338802b0082356c3e787a7004d00be00d8019005604bc020914e8037033c00e80d505ee284c00d934b01fe27e200dc04d003601c200ec02b008200bc0008031019e08cc3268585003a1f2438e878f017e129496980550126055c4ff401d800200c4119864d0b0a1f5440b85b11e0e0f0c0448035201e178c00e403581b2128c8d884e480634dec3ea8f96805f01042c28003009207c4a62402d80024d149b140278082132c032914e803f14e47e2401d81fe02f200bc0c70662286a00ac33105a61cfc7f08f590e961d947838e13235e0d741af800108ca0a140d98014801f073400b400b83e200749944005807a0014000800b001e0444538809f106a030c29c81331831002e00280010016007c04a80cf004e29342f180390a2605f2013c0950662201a00fc00b00020014067801f0bc6009c07f80ba804f0074002401f84920004341920303e21d1439f87cd1eb241142d080f90b123f3c38b93c68017000400280cf0d06004400e808101ea03e432592030e7e1d2c170828f05c63d643a287330f9a17940008fcf08ca06cc2d085ef1132002c11c82af04b900761988001240607c441a873f015e4964232874b03520a1400ac0fd001617ba008c095141217940fa90e3007202bc99585130aca0114535400f94e2027c4bd8ada800b00040028009807a2cd2002c0010bd21a0c059803d143a027407c81f124124e241e681df1dcd0006015804d0002001400480110132057434185e9001e285442e8a1b00820bdc5098785003a007c4fc8a3306a2005424a8070803f0294509401d8b5217a487b81fd1af6007412494cb006e16bc07780571b99003e0028009002216a40398683001e43dc00e818d045a1864018400f8bd216a40028001001200440ef80730d0647c430c818d002a0edc519800f058a03ec0598050803b01cc68e80b3004e0474776401580963b3a007c5e90f0a0014004801100e61a0c059800f031a00d41ca83bd01da016497b80150f9e145c252924a801f001434180b30b520024008807308f6186424a8071001e009c342811526f6465a007c07329ca43dc00740118b5200ac2f480050021002601585e90b5200140048011813210c406788e90bb2177430e86371182007406b832504d2524a004c5e90d06000400280110056007c01680b30b5217a45198119299635541118008805b033c01d861d1ef202cc08c8042803f00ac0088005019e17a400f803b0c3a3de434180b3008607c407d401f8022001400085a90d0617a400f809b1466532c11180b3065a013a00fc1f1002300440158005005a1a0c0fe85a91a3a17a4a6591bf0166009c037804d02390046008800500b9004600280010bd617b404c802b1a5e036c6fb8e771c6636ac0788288800b00ac00280d50b52004424981fd003e2704766401f8b5217a42d78ea323ea037c46085da803b033c06c88e901c2187407583d8802300140fe85e900c217ac2f685a90d062704008832d01ea3b34697813500f2014c0448097018d00462d489c10bd2018400e8079002100766b08d590b5e034c69e40118b5227040fe85e900c2033c03180750022034c05680e90c3a00740178ecc803b17a400e8725053a039400f8e07034225040a780f31a15007600e85af1e1e1cdc780401d9dba1cdc76b40118b5200d47988ec30c3216bc7828ee70e6e47d477d4005819e16a42f4802b000a018400e88e9009a10c430e85dd0bb205f413285951182144c9ea80ad0af232dc7998ed100f2004419692db1e6a02ac1bd4011818e031408d801100f500762f48061000a00aca6585a9003a01e46b085af00ce34f200ec5e90b5200ac2f685eb00d2017c2d7801c80d3532c033c0df1182332a00ec06900c200140158249019e1a0c69e8075026a049c77688ff0c323b74126833b1dce039c00e840d02f9017e2f485ed0bd600040308005005609242d486831ac2018c03a80671de2017c00e8f310d0a3d14068804d25fe00fa033c0d30b723cc4787833b0499017e0308249019e1a0c6a38f010142090402f86191e1e09340d0833b016e3cc202fc18d0c3a017c47d8ecd0342097c10b406180560354067905129ce1872002c0d5299600142ed85dd005618dc31a817f0146036419288c109ca2c1c0ac847111f5001601580cf0b5247d411c8019000a0cb49c48ed921f61d5c0948765009a0c940be908d00c2227c114822f245a059469b4005800a029a027cd55001316bc69a40078bc64b12002c58503e20b443a287cd009e168a000c5eb0bda19240008585001203640028331020a019c108800700da46ba002c64900021614002871d0e9a43c43dc802b268a1d64875873f0ede002416d85ed0bd2040c17082e3278e0b4416982130b5e044c11c823f03ee1774394840104a2043c1bf400580a603640008585000a16bc0c987c7009e02fe3c780650b0a4bdc03d85a2800b161432480050b6a1f6c363833905c100160328585042200ac02084a7095253140fb828d0d96001436d807ba29e04a407a903b017900163e787d10f06)) (q (ReplayFast.packedGroup 5 0x287443c80150c964b4c783932912c20044098812d0502205c02a800f094a161c38e4011819e0042010c04d1789007e02689dc803b013458e4019809a2b0a00bc04d17f1004e0268a58801b0134600400980020022003c03d009a033c0008007002607c400680c50a660b443a287cd005601046bc817d0101004e01e800101290036015800d000e01340628041000200f4099823301010036000800d0026016c01e80ba8027000401e80cc801b01341db8007018a0104000803d1e7a025405d81f102963b6c02a81fc800f000401e809e8003001c00680010056033c02680c50006015403f8517026603fc05880b90042016c00f4001803a006406a8017001a001c01286490002004c02680cf00aa2c6c59685390d0e205c3d080ff161e00ac0454025809a033c003808700e2006406a815d002e0034001805516724bf4098812d01fe0094108864d094a131c312879f0b1616343a582d6804b00ac0474019809a005c00680070006006400e8025010e30740e280270051009602682490c92000401284bd038a1ef403b40258002049440b9382803b04cc00640198006003400389f1026600ac02689e700e2276c02a81710a7227440b2806a802f0034003801d023e005c50d80d5003204bc011d2fd00a9005e43880c7000209247839329102e3f841698047025a015404184a5005900360268007001a047c00b80d500062b7c4f8808700fe28ac09782ad05b21d14390802b0045005e006811f000e000c56f807f11762ce2006c04d000e1924000800d004a031c503802f1436005c969932904ae4014038851f0822292a017c0d5003204bc01788330d1100be19680c6804b009401780010c9200c4a3e8ea680630094003800d01aa0cb4000864915ce1a241568817024a268a012c04d000e03d4006802f01360354053812f03fa00042d48ed30056182c6f989c1004a3cec0c6402f800e0ce4000821112c2482c3a68fe1259a0232009c33100250076026800714ad0036018804d1aca001e026800d018a001c3248001003a0134017800d000e00043248683148a178c018912700aa146401f90048063013406280010c923a9a017c04d000e0004324800d018a14bc8938ea6803b07c47534007801a0074003801b000601343348ac6800f0034003801c804f00ac03c401d809a000c52e4007809a000c0038bc88037033c07f400d8036009c001800d025204bc06a801d0cd226a417b903b13ad007600e80010c92003406a8027025e006c0f882d11d4e1d1492a8084803b009c094903b0002192400680d5004e04bc00d81f105a23a9c3a280a90f9a1e3a006c0cf0006006c00e800d005e) (q (ReplayFast.packedGroup 3 0x2400f80d50026002c00e4009800e00040028003001a005c00981f100f2164400c80091d5a178c00d80208013015400085190a5e0082002c003000200140048041001e27d41e2823300fa269404889e900aa032401989d2801f00240208001025e4bfc02a82d3229e1d143a386710f9a1e9c265862324f61692004c005000227b40978023000229c461380070ee22b6a002c001000a309c08f8041240607c43a282330f9a2b8c06e801b17c5001606a8007000200140078a7100124b4c994822912c1003e06a8005000e000400781f100160044048851f279212545884011800222b40648a8900362c42007c0d50002) (ReplayFast.packedGroup 0 0xac01e80070002001400b8003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30646 : (runProg 6 (evenMask 217) (s30646,get4 s30646 0) p30646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h44 h64 h78 h80 h84 h90 h93 h107 h108 h114 h116 h117 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5063 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1871,Z5782,Z1871,Z1871⟩,⟨(R u120 Z2860 120),Z7120,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z166,(R Z4183 u84 84),Z166,Z166⟩,⟨(R u7 Z1135 7),Z5212,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,Z6214,Z2048,Z2048⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R (R Z7430 u44 44) u80 80) u108 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4506,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,(R Z5448 u114 114),Z1393,Z1393⟩,⟨Z2323,(R (R Z6674 u44 44) u108 108),Z2323,Z2323⟩,⟨Z3441,(R (R Z7669 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R Z621 u14 14),Z4731,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1689 65),Z5645,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R Z6913 u44 44) u108 108),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3903 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R Z5101 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1925,Z5846,Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z7164,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4227,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z5247,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2078,Z6358,Z2078,Z2078⟩,⟨(R u126 Z3293 126),Z7494,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4561,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),Z5472,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2377 126),(R (R Z6783 u28 28) u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3512,(R Z7749 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z705,Z4776,Z705,Z705⟩,⟨Z1726,Z5680,Z1726,Z1726⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R (R Z6942 u44 44) u80 80) u108 108),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4018,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1053 117),(R Z5136 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1959,Z5994,Z1959,Z1959⟩,⟨Z3018,(R Z7250 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z303 7),Z4330,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1222,(R Z5271 u114 114),Z1222,Z1222⟩,⟨Z2141,Z6430,Z2141,Z2141⟩,⟨Z3328,Z7532,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z484 78),(R Z4626 u114 114),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1585,Z5587,Z1585,Z1585⟩,⟨(R u107 Z2428 107),Z6817,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3564,(R (R Z7814 u44 44) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),Z4839,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1764 u114 114),Z5710,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u116 Z2649 116),Z6985,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3760⟩⟩,⟨⟨⟨Z88,(R Z4139 u84 84),Z88,Z88⟩,⟨(R Z1101 u30 30),(R (R Z5166 u84 84) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1995 7),(R (R Z6086 u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7313,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4451,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5305,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u107 Z2233 107),(R Z6542 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3384,(R Z7590 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z548,Z4666,Z548,Z548⟩,⟨(R (R Z1631 u28 28) u64 64),Z5610,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2451,(R (R Z6865 u44 44) u108 108),Z2451,Z2451⟩,Z3613⟩,⟨⟨(R u65 Z854 65),Z4876,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,Z5745,Z1825,Z1825⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7049 u44 44) u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z919,(R Z5068 u84 84),Z919,Z919⟩,⟨(R Z1894 u53 53),Z5821,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7140,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R Z188 u84 84),Z4196,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1143 7),Z5217,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,(R Z6254 u28 28),Z2061,Z2061⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R (R Z7449 u28 28) u44 44) u80 80) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4516,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1439,Z5454,Z1439,Z1439⟩,⟨Z2339,Z6724,Z2339,Z2339⟩,⟨Z3469,(R (R Z7708 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z683 78),(R Z4757 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1698 65),Z5655,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2516 57),(R Z6922 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3978 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,(R Z5119 u84 84),Z971,Z971⟩,⟨Z1931,(R Z5862 u114 114),Z1931,Z1931⟩,⟨(R u121 Z2951 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z266,(R Z4232 u114 114),Z266,Z266⟩,⟨Z1182,(R Z5252 u114 114),Z1182,Z1182⟩,⟨(R u57 Z2093 57),Z6374,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3303 126),(R (R Z7508 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z440,(R Z4566 u114 114),Z440,Z440⟩,⟨(R u29 Z1554 29),Z5486,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 Z2386 126),Z6798,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,Z7769,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),Z4783,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1739,Z5686,Z1739,Z1739⟩,⟨Z2613,Z6952,Z2613,Z2613⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4027 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R Z5141 u84 84),Z1076,Z1076⟩,⟨(R Z1971 u118 118),Z6010,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3029 57),Z7265,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4362,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1229 u84 84),Z5285,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z6454 u28 28),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3341,(R (R Z7542 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z514,Z4631,Z514,Z514⟩,⟨Z1597,(R Z5592 u114 114),Z1597,Z1597⟩,⟨(R u107 Z2432 107),(R (R Z6835 u44 44) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3570,(R (R Z7837 u44 44) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R Z779 u14 14),Z4847,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1788,Z5716,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7003,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R Z5172 u84 84) u114 114),Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z6114,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7340,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4466,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,Z5432,Z1369,Z1369⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6558 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3390,Z7605,Z3390,Z3390⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4674 u114 114),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1639,Z5616,Z1639,Z1639⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z6880 u44 44) u108 108),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3618⟩,⟨⟨(R u26 Z866 26),Z4884,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5762 u114 114),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2825,(R Z7077 u80 80),Z2825,Z2825⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,(R Z5090 u84 84),Z926,Z926⟩,⟨Z1902,(R Z5827 u114 114),Z1902,Z1902⟩,⟨(R u120 Z2913 120),(R (R Z7148 u44 44) u108 108),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z192 u84 84),Z4207,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1149 7),Z5236,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2068 120),(R Z6302 u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3255,(R (R (R Z7464 u44 44) u80 80) u108 108),Z3255,Z3255⟩⟩,⟨⟨Z387,Z4525,Z387,Z387⟩,⟨(R (R Z1444 u84 84) u90 90),Z5459,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2346 u125 125),Z6745,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3491,(R (R Z7719 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4762 u84 84) u114 114),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1704 65),Z5661,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6927,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5125 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1946,Z5962,Z1946,Z1946⟩,⟨(R u121 Z2956 121),Z7207,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z287 78),Z4248,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1196,Z5258,Z1196,Z1196⟩,⟨(R u121 Z2117 121),Z6398,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,Z7515,Z3317,Z3317⟩⟩,⟨⟨(R u26 Z460 26),Z4582,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1560,Z5492,Z1560,Z1560⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6807,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3530,(R (R Z7778 u44 44) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z722 7),Z4811,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1751,Z5692,Z1751,Z1751⟩,⟨(R Z2634 u52 52),Z6964,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4042,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R Z5147 u84 84),Z1082,Z1082⟩,⟨Z1977,Z6046,Z1977,Z1977⟩,⟨(R u121 Z3046 121),Z7273,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4428,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5291,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2180,Z6498,Z2180,Z2180⟩,⟨Z3355,(R (R Z7561 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z522,Z4644,Z522,Z522⟩,⟨(R Z1602 u93 93),Z5598,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2437,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2437,Z2437⟩,Z3577⟩,⟨⟨(R u1 Z823 1),(R Z4853 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1796 107),Z5730,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u117 Z2757 117),Z7017,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4165 u84 84) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,(R (R Z5178 u84 84) u114 114),Z1116,Z1116⟩,⟨(R u71 Z2018 71),Z6138,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3191 62),Z7378,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4472,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1375,(R Z5437 u114 114),Z1375,Z1375⟩,⟨Z2295,Z6610,Z2295,Z2295⟩,⟨Z3417,(R (R Z7614 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R Z593 u80 80),(R Z4688 u114 114),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1656 u80 80),Z5630,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6895,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3635⟩,⟨⟨(R u26 Z879 26),(R Z4893 u114 114),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u116 Z1850 116),(R Z5768 u114 114),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2849 u53 53) u56 56),Z7090,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R Z5095 u84 84),Z940,Z940⟩,⟨(R u117 Z1911 117),(R Z5838 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z7154 u44 44) u108 108),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4216,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5241 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2073 120),(R Z6330 u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3260 u125 125),(R (R (R Z7475 u44 44) u80 80) u108 108),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4546,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5466,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2356 62),Z6761,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3501,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4771,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1714,(R Z5666 u114 114),Z1714,Z1714⟩,⟨Z2566,(R Z6932 u80 80),Z2566,Z2566⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4003,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z5130 u84 84),Z1023,Z1023⟩,⟨Z1951,Z5978,Z1951,Z1951⟩,⟨(R u121 Z2963 121),(R (R Z7223 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z291 78),Z4319,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1207 u56 56),Z5266,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6414,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3322,(R Z7523 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z473 78),Z4587,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u29 Z1566 29),(R Z5498 u114 114),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2404,Z6811,Z2404,Z2404⟩,⟨Z3547,(R (R Z7799 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),Z4831,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,Z5700,Z1760,Z1760⟩,⟨(R u116 Z2643 116),Z6976,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4124 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1092,(R Z5152 u84 84),Z1092,Z1092⟩,⟨(R u7 Z1987 7),(R Z6062 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7283 u44 44) u108 108),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4446 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5297,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2187,Z6514,Z2187,Z2187⟩,⟨Z3375,(R Z7578 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u107 Z538 107),(R Z4651 u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1606,Z5603,Z1606,Z1606⟩,⟨Z2441,(R (R Z6852 u44 44) u108 108),Z2441,Z2441⟩,Z3593⟩,⟨⟨(R u65 Z847 65),Z4860,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,Z5737,Z1814,Z1814⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7033 u44 44) u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3789⟩⟩,⟨⟨⟨Z161,(R Z4169 u84 84),Z161,Z161⟩,⟨(R Z1127 u118 118),(R Z5192 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2023 71),Z6182,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),(R Z7414 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4490 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,Z5443,Z1389,Z1389⟩,⟨(R Z2316 u61 61),(R (R Z6638 u44 44) u108 108),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3427,(R (R Z7639 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4704,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u1 Z1666 1),Z5637,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6909,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3647⟩,⟨⟨Z887,(R Z5058 u84 84),Z887,Z887⟩,⟨Z1857,(R Z5774 u114 114),Z1857,Z1857⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7100,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5065 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1873,Z5788,Z1873,Z1873⟩,⟨(R u117 Z2862 117),Z7121,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z178,(R Z4184 u84 84),Z178,Z178⟩,⟨(R u7 Z1137 7),Z5214,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u56 56),(R (R Z6218 u44 44) u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3211,(R Z7437 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z361 71),Z4508,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1426,Z5449,Z1426,Z1426⟩,⟨Z2332,Z6686,Z2332,Z2332⟩,⟨Z3443,(R Z7690 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z629 78),(R Z4751 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1692 65),Z5646,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z6917 u80 80),Z2507,Z2507⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3931,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R Z5115 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1927,Z5852,Z1927,Z1927⟩,⟨(R u57 Z2945 57),Z7166,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4228,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z5248,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z6362 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3294 126),(R (R Z7497 u44 44) u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4562,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5481,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 Z2380 126),(R (R (R Z6789 u44 44) u80 80) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3515,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z707 7),(R Z4778 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z5681 u114 114),Z1729,Z1729⟩,⟨(R (R Z2584 u52 52) u58 58),Z6946,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4022,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1056 117),(R Z5137 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,Z5998,Z1961,Z1961⟩,⟨(R u57 Z3019 57),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4342,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1223 120),Z5272,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2143,(R (R Z6434 u44 44) u108 108),Z2143,Z2143⟩,⟨Z3333,(R (R Z7535 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z490 u90 90),(R Z4627 u114 114),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1586,Z5588,Z1586,Z1586⟩,⟨Z2429,(R (R Z6825 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3566,(R (R Z7823 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z768,Z4841,Z768,Z768⟩,⟨Z1765,(R Z5711 u114 114),Z1765,Z1765⟩,⟨Z2658,(R (R Z6988 u44 44) u108 108),Z2658,Z2658⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5167 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1996 7),Z6098,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z7337,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),Z4452,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1364 u25 25) u28 28),Z5306,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u107 Z2235 107),(R Z6546 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3385,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z551,Z4667,Z551,Z551⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5611 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R (R Z6870 u44 44) u108 108),Z2454,Z2454⟩,Z3614⟩,⟨⟨(R u65 Z856 65),(R Z4877 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z5746,Z1831,Z1831⟩,⟨(R u62 Z2789 62),Z7050,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z921,(R Z5071 u84 84),Z921,Z921⟩,⟨(R Z1897 u53 53),Z5822,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z7141 u44 44) u108 108),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z189,Z4203,Z189,Z189⟩,⟨(R u7 Z1145 7),Z5220,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2062 120),(R (R Z6278 u44 44) u108 108),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7457 u44 44) u80 80) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4521,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5456,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2342 u125 125),(R (R Z6727 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3470,Z7712,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z684 78),(R Z4758 u84 84),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1700 65),Z5656,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2521 57),Z6923,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3979 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R Z5120 u84 84),Z973,Z973⟩,⟨Z1936,Z5868,Z1936,Z1936⟩,⟨(R u121 Z2952 121),(R Z7195 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4235,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1184,Z5253,Z1184,Z1184⟩,⟨(R u57 Z2100 57),Z6378,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7512 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z444,(R Z4567 u114 114),Z444,Z444⟩,⟨(R u29 Z1555 29),Z5487,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u126 Z2388 126),Z6799,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3522,Z7771,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),Z4801,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,(R Z5687 u114 114),Z1740,Z1740⟩,⟨Z2626,(R (R Z6955 u44 44) u108 108),Z2626,Z2626⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4028 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R (R Z5142 u84 84) u114 114),Z1077,Z1077⟩,⟨(R Z1974 u118 118),(R (R Z6014 u44 44) u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3031 57),Z7266,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4366,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),(R Z5286 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z6478 u44 44) u108 108),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3351,Z7547,Z3351,Z3351⟩⟩,⟨⟨(R Z515 u43 43),Z4632,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1598,Z5593,Z1598,Z1598⟩,⟨(R u107 Z2433 107),(R Z6840 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3572,(R (R Z7839 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R Z780 u14 14),Z4848,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1790 u43 43),Z5725,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2700 116),(R (R Z7005 u44 44) u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4158 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R Z5173 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z6118,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7349 u44 44) u108 108),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4467,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1370,Z5433,Z1370,Z1370⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6566 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3412,Z7607,Z3412,Z3412⟩⟩,⟨⟨Z575,(R Z4675 u114 114),Z575,Z575⟩,⟨Z1643,Z5625,Z1643,Z1643⟩,⟨(R (R Z2477 u44 44) u64 64),Z6882,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3619⟩,⟨⟨(R u26 Z873 26),Z4887,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5763,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2842,(R (R (R Z7078 u44 44) u80 80) u108 108),Z2842,Z2842⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,(R Z5091 u84 84),Z932,Z932⟩,⟨(R u117 Z1903 117),Z5830,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2914 120),Z7151,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z194,Z4208,Z194,Z194⟩,⟨(R u71 Z1158 71),Z5237,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,(R Z6306 u80 80),Z2069,Z2069⟩,⟨Z3257,(R Z7468 u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z389 1),Z4527,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1445 u84 84),Z5462,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2348,Z6751,Z2348,Z2348⟩,⟨Z3495,(R (R Z7727 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z696 78),(R Z4763 u84 84),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1706,Z5662,Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R (R Z6928 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5126 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1948,Z5966,Z1948,Z1948⟩,⟨(R u121 Z2957 121),(R (R Z7211 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z288 78),Z4251,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1199,Z5260,Z1199,Z1199⟩,⟨(R u121 Z2119 121),Z6402,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,Z7517,Z3318,Z3318⟩⟩,⟨⟨(R Z462 u14 14),Z4583,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1562,Z5493,Z1562,Z1562⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6808 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3531,(R (R Z7783 u44 44) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),Z4826,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,(R Z5693 u114 114),Z1753,Z1753⟩,⟨(R Z2635 u52 52),Z6965,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4044,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1083,(R Z5149 u84 84),Z1083,Z1083⟩,⟨(R u7 Z1981 7),Z6050,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7274 u44 44) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4439,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5292 u114 114),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2183 u108 108),Z6502,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3357,(R (R Z7563 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u107 Z523 107),Z4647,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1603 u93 93),Z5600,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u107 Z2438 107),Z6848,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3579⟩,⟨⟨(R u65 Z840 65),Z4854,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1799 107),(R Z5732 u114 114),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u117 Z2758 117),Z7024,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3784⟩⟩,⟨⟨⟨Z141,(R (R Z4166 u84 84) u114 114),Z141,Z141⟩,⟨Z1119,(R (R Z5181 u84 84) u114 114),Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z6150,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z7403 u80 80),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4474,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1378,Z5438,Z1378,Z1378⟩,⟨Z2299,(R (R Z6614 u44 44) u108 108),Z2299,Z2299⟩,⟨Z3422,(R (R Z7623 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4692 u114 114),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1658 u80 80),(R Z5632 u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2482,Z6896,Z2482,Z2482⟩,Z3642⟩,⟨⟨(R u26 Z881 26),Z4896,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1851,Z5769,Z1851,Z1851⟩,⟨(R Z2850 u56 56),(R (R Z7091 u44 44) u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R (R Z5096 u84 84) u114 114),Z943,Z943⟩,⟨(R u117 Z1914 117),(R Z5841 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2924 120),Z7157,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4221,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z5242,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,(R (R (R Z6334 u44 44) u80 80) u108 108),Z2074,Z2074⟩,⟨(R Z3261 u125 125),(R (R (R Z7479 u44 44) u80 80) u108 108),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z4547,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5467 u114 114),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2360 62),(R (R Z6775 u44 44) u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3503,(R Z7741 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4772,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1715,Z5667,Z1715,Z1715⟩,⟨Z2567,(R Z6933 u80 80),Z2567,Z2567⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1025 29),(R Z5131 u84 84),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1952,Z5982,Z1952,Z1952⟩,⟨(R (R u121 Z2964 121) u125 125),Z7231,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 Z293 78),Z4322,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1210,Z5267,Z1210,Z1210⟩,⟨(R u121 Z2126 121),Z6418,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,(R Z7524 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z477 78),Z4621,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u29 Z1569 29),Z5501,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2409,Z6812,Z2409,Z2409⟩,⟨Z3548,Z7802,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z746 71),(R Z4832 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1761 u114 114),Z5701,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u116 Z2645 116),(R (R Z6978 u44 44) u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4130 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R Z5155 u84 84),Z1095,Z1095⟩,⟨(R u7 Z1990 7),Z6074,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3057 121),(R Z7295 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4447 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z5298 u114 114),Z1341,Z1341⟩,⟨(R Z2188 u108 108),(R (R Z6518 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3376,Z7581,Z3376,Z3376⟩⟩,⟨⟨Z540,(R Z4652 u114 114),Z540,Z540⟩,⟨Z1614,Z5606,Z1614,Z1614⟩,⟨Z2443,Z6853,Z2443,Z2443⟩,Z3594⟩,⟨⟨(R u65 Z849 65),(R Z4862 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z5738 u114 114),Z1818,Z1818⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7043 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3792⟩⟩,⟨⟨⟨Z162,(R Z4170 u84 84),Z162,Z162⟩,⟨(R Z1128 u118 118),Z5209,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2030,Z6190,Z2030,Z2030⟩,⟨(R u126 Z3205 126),(R Z7416 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4492 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,Z5444,Z1390,Z1390⟩,⟨(R Z2318 u61 61),Z6650,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3428,(R (R Z7656 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z599,Z4706,Z599,Z599⟩,⟨(R u1 Z1672 1),(R Z5638 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6910,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3649⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5060 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1860 116),(R Z5777 u114 114),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7102,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5066 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1876,(R Z5817 u114 114),Z1876,Z1876⟩,⟨(R u117 Z2863 117),Z7123,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z182,(R Z4187 u84 84),Z182,Z182⟩,⟨(R u7 Z1139 7),Z5215,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),Z6242,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3231,(R (R (R Z7440 u44 44) u80 80) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z363 71),Z4510,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,Z5452,Z1427,Z1427⟩,⟨Z2334,(R (R Z6690 u44 44) u108 108),Z2334,Z2334⟩,⟨Z3445,(R (R Z7701 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z632 78),(R Z4755 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1694 65),Z5652,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z6919,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R Z5116 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,(R Z5855 u114 114),Z1928,Z1928⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z7167 u44 44) u108 108),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨Z247,(R Z4229 u114 114),Z247,Z247⟩,⟨(R u71 Z1175 71),Z5250,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6366,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7502 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4563,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5482 u114 114),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 Z2382 126),(R Z6790 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3517,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),Z4779,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,Z5682,Z1734,Z1734⟩,⟨(R Z2585 u58 58),(R Z6949 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4025 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1062 117),(R Z5138 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,Z6002,Z1963,Z1963⟩,⟨(R u57 Z3020 57),Z7258,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4346 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1224 120),Z5275,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2145,Z6446,Z2145,Z2145⟩,⟨Z3337,Z7539,Z3337,Z3337⟩⟩,⟨⟨Z493,(R Z4628 u114 114),Z493,Z493⟩,⟨Z1588,Z5590,Z1588,Z1588⟩,⟨Z2430,(R Z6829 u28 28),Z2430,Z2430⟩,⟨Z3568,(R (R Z7827 u44 44) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z777,(R Z4843 u114 114),Z777,Z777⟩,⟨Z1771,Z5712,Z1771,Z1771⟩,⟨Z2665,(R Z6995 u28 28),Z2665,Z2665⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4144 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5170 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6102,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7338,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4462,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1365 u25 25) u28 28),Z5312,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6550 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3386,Z7598,Z3386,Z3386⟩⟩,⟨⟨Z557,Z4670,Z557,Z557⟩,⟨Z1633,Z5612,Z1633,Z1633⟩,⟨Z2458,(R (R Z6874 u44 44) u108 108),Z2458,Z2458⟩,Z3615⟩,⟨⟨Z859,Z4881,Z859,Z859⟩,⟨(R (R Z1839 u44 44) u52 52),Z5752,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u62 Z2790 62),(R (R Z7072 u28 28) u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z922,(R Z5072 u84 84),Z922,Z922⟩,⟨Z1899,(R Z5823 u114 114),Z1899,Z1899⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7146,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R Z190 u84 84),Z4205,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),Z5221,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2064 120),(R Z6294 u80 80),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7461 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4523,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5457,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2344 u125 125),(R Z6738 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3471,Z7713,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z686 78),(R Z4760 u84 84),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1701 65),(R Z5657 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),Z6925,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3980 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,(R (R Z5121 u84 84) u114 114),Z976,Z976⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨(R u121 Z2953 121),(R (R (R Z7198 u44 44) u80 80) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4246,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1193,Z5256,Z1193,Z1193⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6382,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7513,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u26 Z450 26),Z4570,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u29 Z1557 29),(R Z5488 u114 114),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6801,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3525,(R (R Z7772 u44 44) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z719 7),Z4805,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z5688,Z1743,Z1743⟩,⟨Z2631,Z6960,Z2631,Z2631⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4030,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z5143 u84 84),Z1079,Z1079⟩,⟨(R Z1975 u118 118),Z6018,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3033 57),Z7267,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4367,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z5287,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2161 u58 58),Z6490,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3352,(R (R Z7548 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z518 u43 43),Z4642,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1600 u93 93),Z5596,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u107 Z2434 107),(R Z6841 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3574,(R (R Z7843 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),Z4849,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u43 43),(R Z5726 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7009,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1113,(R Z5176 u84 84),Z1113,Z1113⟩,⟨(R u71 Z2013 71),Z6122,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z3115 116),(R Z7356 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z334,Z4469,Z334,Z334⟩,⟨Z1372,Z5435,Z1372,Z1372⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z6586 u44 44) u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3413,(R (R Z7608 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z580,(R Z4686 u114 114),Z580,Z580⟩,⟨Z1650,(R Z5626 u114 114),Z1650,Z1650⟩,⟨(R Z2478 u64 64),Z6893,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3620⟩,⟨⟨(R u26 Z875 26),(R Z4889 u114 114),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1845,Z5766,Z1845,Z1845⟩,⟨Z2843,(R Z7079 u80 80),Z2843,Z2843⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,(R Z5092 u84 84),Z935,Z935⟩,⟨(R u117 Z1905 117),Z5831,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7152,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4212,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z5239,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2070 120),(R (R Z6310 u28 28) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z3258 u125 125),(R Z7469 u80 80),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4532 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5463,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2351 62),(R Z6754 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3498,(R (R Z7729 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4766 u84 84),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1712,Z5664,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6929,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4001,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5127 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1949,(R Z5970 u80 80),Z1949,Z1949⟩,⟨(R u121 Z2961 121),Z7218,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z289,Z4252,Z289,Z289⟩,⟨(R Z1205 u56 56),Z5261,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6406,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3319,(R (R Z7518 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z467 78),Z4584,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1563,(R Z5494 u114 114),Z1563,Z1563⟩,⟨Z2401,Z6809,Z2401,Z2401⟩,⟨Z3545,(R (R Z7787 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z725 7),Z4827,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,(R Z5696 u114 114),Z1756,Z1756⟩,⟨(R Z2637 u52 52),(R Z6972 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4046,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z5150 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z6054,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),Z7275,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4443,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5293,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R Z2185 u108 108),Z6506,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3372,Z7571,Z3372,Z3372⟩⟩,⟨⟨(R u107 Z526 107),(R Z4649 u114 114),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1604,Z5601,Z1604,Z1604⟩,⟨(R u107 Z2439 107),Z6849,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3589⟩,⟨⟨(R u65 Z843 65),Z4857,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1805 107),Z5733,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u117 Z2761 117),Z7026,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3786⟩⟩,⟨⟨⟨Z159,(R (R Z4167 u84 84) u114 114),Z159,Z159⟩,⟨(R Z1124 u118 118),(R (R Z5182 u84 84) u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2021 71),(R (R Z6154 u44 44) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3200 126),(R Z7404 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4482,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1379,Z5441,Z1379,Z1379⟩,⟨Z2308,Z6630,Z2308,Z2308⟩,⟨Z3424,(R (R Z7627 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4702,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1659,Z5633,Z1659,Z1659⟩,⟨Z2488,(R (R Z6897 u44 44) u108 108),Z2488,Z2488⟩,Z3644⟩,⟨⟨(R u26 Z882 26),Z4897,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u116 Z1854 116),Z5772,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7097 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R Z5097 u84 84),Z958,Z958⟩,⟨Z1919,(R Z5842 u114 114),Z1919,Z1919⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7158,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4224,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),Z5245,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2075 120),Z6350,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3291 126),(R Z7491 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4548,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5468,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u62 Z2362 62),Z6776,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3505,(R Z7743 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z703 78),Z4773,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1723,Z5670,Z1723,Z1723⟩,⟨Z2579,(R Z6934 u80 80),Z2579,Z2579⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1028 29),(R (R Z5132 u84 84) u114 114),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z1954,Z5986,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7241,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z296,Z4325,Z296,Z296⟩,⟨(R u120 Z1212 120),Z5269,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2128 121),Z6422,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,(R Z7525 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z479 78),Z4622,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1572,Z5502,Z1572,Z1572⟩,⟨Z2411,(R (R Z6814 u44 44) u108 108),Z2411,Z2411⟩,⟨Z3550,(R (R Z7808 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z748 71),Z4836,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u114 114),Z5707,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u116 Z2646 116),Z6981,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4132 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),(R Z5156 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1992 7),Z6078,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R (R Z7303 u44 44) u80 80) u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4448 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,(R Z5301 u114 114),Z1358,Z1358⟩,⟨(R u107 Z2226 107),(R Z6534 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3378,(R (R Z7584 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z546,Z4654,Z546,Z546⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5607,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2444 107),Z6856,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3595⟩,⟨⟨(R u65 Z851 65),Z4863,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,(R Z5741 u114 114),Z1819,Z1819⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7046,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3818⟩⟩,⟨⟨⟨Z163,(R Z4171 u84 84),Z163,Z163⟩,⟨Z1129,Z5210,Z1129,Z1129⟩,⟨Z2035,(R Z6194 u28 28),Z2035,Z2035⟩,⟨(R u126 Z3206 126),(R (R (R Z7419 u44 44) u80 80) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4494,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,Z5446,Z1391,Z1391⟩,⟨(R Z2319 u61 61),Z6654,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3430,(R (R Z7663 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u29 Z615 29),Z4707,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u1 Z1674 1),(R Z5641 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2504 u80 80),Z6911,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3651⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5061 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u116 Z1863 116),(R Z5778 u114 114),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 Z2856 120),(R (R Z7103 u44 44) u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3874,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R (R Z5067 u84 84) u114 114),Z917,Z917⟩,⟨Z1893,Z5818,Z1893,Z1893⟩,⟨(R u117 Z2865 117),(R Z7130 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z185,Z4195,Z185,Z185⟩,⟨(R u7 Z1141 7),(R Z5216 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2059 120),Z6250,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7446 u28 28) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4515,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1430,Z5453,Z1430,Z1430⟩,⟨Z2336,(R (R Z6698 u44 44) u108 108),Z2336,Z2336⟩,⟨Z3446,Z7705,Z3446,Z3446⟩⟩,⟨⟨(R Z651 u93 93),(R Z4756 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1695 65),Z5653,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2515 57),Z6920,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z5117 u84 84),Z969,Z969⟩,⟨Z1930,(R Z5856 u114 114),Z1930,Z1930⟩,⟨(R u121 Z2949 121),Z7181,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z263,(R Z4231 u114 114),Z263,Z263⟩,⟨Z1177,Z5251,Z1177,Z1177⟩,⟨(R u57 Z2091 57),Z6370,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3302 126),Z7505,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z436,Z4564,Z436,Z436⟩,⟨Z1553,Z5483,Z1553,Z1553⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6796 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3519,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),Z4782,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,Z5685,Z1735,Z1735⟩,⟨(R (R Z2586 u52 52) u58 58),Z6950,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4026 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1070 u93 93),(R Z5140 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1965,Z6006,Z1965,Z1965⟩,⟨(R u57 Z3022 57),(R (R Z7261 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4350,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1228 120),Z5276,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6450,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3339,Z7541,Z3339,Z3339⟩⟩,⟨⟨Z496,Z4630,Z496,Z496⟩,⟨Z1589,Z5591,Z1589,Z1589⟩,⟨Z2431,Z6832,Z2431,Z2431⟩,⟨Z3569,(R (R Z7829 u44 44) u108 108),Z3569,Z3569⟩⟩,⟨⟨Z778,Z4844,Z778,Z778⟩,⟨(R Z1787 u43 43),Z5715,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7002,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4146 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,(R Z5171 u84 84),Z1104,Z1104⟩,⟨(R u71 Z2007 71),(R Z6110 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7339 u44 44) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4463,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1368,Z5431,Z1368,Z1368⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R (R Z6554 u28 28) u44 44) u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3388,(R (R Z7601 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4671,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1637,Z5615,Z1637,Z1637⟩,⟨Z2463,(R (R Z6878 u44 44) u108 108),Z2463,Z2463⟩,Z3616⟩,⟨⟨Z864,(R Z4883 u114 114),Z864,Z864⟩,⟨(R Z1841 u52 52),Z5761,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u62 Z2792 62),(R Z7075 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z924,(R Z5089 u84 84),Z924,Z924⟩,⟨(R u117 Z1900 117),(R Z5826 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2912 120),Z7147,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R Z191 u84 84),Z4206,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1148 7),Z5235,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2067,(R Z6298 u80 80),Z2067,Z2067⟩,⟨Z3254,(R Z7463 u80 80),Z3254,Z3254⟩⟩,⟨⟨(R Z386 u80 80),Z4524,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1443 u90 90),(R Z5458 u114 114),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2345 u125 125),(R (R Z6744 u44 44) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3472,(R (R Z7714 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z687 78),(R Z4761 u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1703 65),Z5658,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6926,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3983,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R Z5122 u84 84),Z982,Z982⟩,⟨Z1945,Z5958,Z1945,Z1945⟩,⟨(R u121 Z2955 121),(R Z7199 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,Z4247,Z270,Z270⟩,⟨Z1194,Z5257,Z1194,Z1194⟩,⟨(R u121 Z2115 121),(R (R Z6386 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3306 126),Z7514,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u26 Z456 26),Z4571,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1558,Z5489,Z1558,Z1558⟩,⟨(R u126 Z2391 126),(R (R Z6802 u44 44) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3527,Z7777,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z720 7),(R Z4807 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1749,Z5691,Z1749,Z1749⟩,⟨Z2632,Z6962,Z2632,Z2632⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4041,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1080,(R Z5146 u84 84),Z1080,Z1080⟩,⟨(R Z1976 u118 118),Z6026,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3045 121),(R (R Z7268 u44 44) u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4422,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5290,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z6494 u28 28),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨Z3353,(R (R Z7557 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z519 u43 43),Z4643,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1601 u93 93),Z5597,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2435,(R Z6843 u28 28),Z2435,Z2435⟩,⟨Z3575,(R (R Z7845 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z817 1),Z4851,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1793 107),Z5727,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z7016,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4163 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R Z5177 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z6134,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u108 108),Z7364,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z335 7),Z4470,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,Z5436,Z1373,Z1373⟩,⟨(R u107 Z2241 107),Z6602,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3415,Z7613,Z3415,Z3415⟩⟩,⟨⟨Z586,(R Z4687 u114 114),Z586,Z586⟩,⟨(R Z1655 u80 80),Z5627,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6894,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3627⟩,⟨⟨Z877,(R Z4892 u114 114),Z877,Z877⟩,⟨(R u116 Z1847 116),Z5767,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7087,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,(R Z5094 u84 84),Z938,Z938⟩,⟨(R u117 Z1909 117),Z5837,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7153,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4215,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z5240,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2072 120),(R Z6322 u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3259 u125 125),(R (R (R Z7470 u44 44) u80 80) u108 108),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u1 Z396 1),Z4535,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u29 Z1461 29),Z5465,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 Z2354 62),(R (R Z6760 u44 44) u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3500,(R Z7733 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4767 u84 84),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1713,Z5665,Z1713,Z1713⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6931,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4002,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5128 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1950,Z5974,Z1950,Z1950⟩,⟨(R u121 Z2962 121),Z7220,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4318,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1206 u56 56),(R Z5262 u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6410 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3321,(R Z7522 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z470,Z4586,Z470,Z470⟩,⟨(R u29 Z1564 29),(R Z5497 u114 114),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2403,Z6810,Z2403,Z2403⟩,⟨Z3546,(R (R Z7791 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z742 71),Z4830,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1759 u114 114),(R Z5697 u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u116 Z2642 116),Z6973,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4122 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1089,(R (R Z5151 u84 84) u114 114),Z1089,Z1089⟩,⟨(R u7 Z1986 7),Z6058,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3055 121),Z7278,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4445 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z5296,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58)⟩,⟨(R Z2186 u108 108),Z6510,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3373,(R (R Z7574 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u107 Z529 107),(R Z4650 u114 114),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1605 u93 93),(R Z5602 u114 114),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2440 107),Z6851,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3591⟩,⟨⟨(R u65 Z845 65),Z4858,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1808 107),Z5736,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u117 Z2764 117),(R (R Z7031 u44 44) u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3787⟩⟩,⟨⟨⟨Z160,(R (R Z4168 u84 84) u114 114),Z160,Z160⟩,⟨(R Z1126 u118 118),(R Z5185 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2022 71),Z6178,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3202 126),(R (R (R Z7407 u44 44) u80 80) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4486,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1388,Z5442,Z1388,Z1388⟩,⟨Z2310,Z6634,Z2310,Z2310⟩,⟨Z3425,(R (R Z7629 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z596 u108 108),Z4703,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u1 Z1663 1),Z5636,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u108 108),Z6905,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3645⟩,⟨⟨(R u26 Z884 26),Z4903,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u116 Z1856 116),Z5773,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7099,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R Z5100 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,Z5845,Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R (R Z7163 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4226,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z5246,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2076 120),Z6354,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7493,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4558,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5471,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2365 62),(R Z6780 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3509,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3509,Z3509⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4774,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1724,Z5671,Z1724,Z1724⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6939 u80 80),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4017,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u53 53),(R Z5133 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1957,(R Z5990 u28 28),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7244 u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4327,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 Z1217 120),Z5270,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2136,Z6426,Z2136,Z2136⟩,⟨Z3326,(R Z7530 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z481,Z4623,Z481,Z481⟩,⟨Z1584,Z5508,Z1584,Z1584⟩,⟨(R Z2423 u43 43),Z6815,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3563,(R (R Z7812 u44 44) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z749 71),Z4838,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1763 u114 114),Z5709,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u116 Z2647 116),Z6983,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4138 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1100 u30 30),(R Z5165 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1993 7),Z6082,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R Z7310 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4450,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5302 u114 114),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R u107 Z2228 107),(R Z6538 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3382,(R Z7588 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z547,Z4655,Z547,Z547⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5609,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2446 107),(R (R Z6859 u44 44) u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3596⟩,⟨⟨(R u65 Z853 65),Z4866,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R Z5742 u114 114),Z1822,Z1822⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7048,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3823⟩⟩,⟨⟨⟨Z164,(R Z4182 u84 84),Z164,Z164⟩,⟨(R u7 Z1132 7),Z5211,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,Z6206,Z2041,Z2041⟩,⟨(R u126 Z3209 126),(R Z7427 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4495,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,Z5447,Z1392,Z1392⟩,⟨(R Z2320 u61 61),(R (R Z6658 u44 44) u108 108),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3433,Z7668,Z3433,Z3433⟩⟩,⟨⟨(R u29 Z618 29),Z4730,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1680,(R Z5642 u114 114),Z1680,Z1680⟩,⟨(R (R Z2505 u80 80) u108 108),Z6912,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3653⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5062 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1866 u108 108),Z5781,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2859 120),Z7110,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30646 ok30646)
