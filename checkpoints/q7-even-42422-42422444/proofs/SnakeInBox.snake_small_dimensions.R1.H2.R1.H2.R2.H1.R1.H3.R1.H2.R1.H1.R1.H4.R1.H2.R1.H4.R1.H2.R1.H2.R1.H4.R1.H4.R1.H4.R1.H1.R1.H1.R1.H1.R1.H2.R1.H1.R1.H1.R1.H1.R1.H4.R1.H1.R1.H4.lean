import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s32063 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 6644129827) (lf 7822320292945868685340) (lf 6644129827) (lf 6644129827)) (node (lf 114912455598217) (lf 123157785346106) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 1130514569895690302) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 102263909990454) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 954868679756480552) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412365) (lf 112156897656908) (lf 53331750412365) (lf 53331750412365)) (node (lf 1153058410315284712) (lf 5534689831825006821388) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10403111059) (lf 1138788) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 7822320301741961707564) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900407449987383320) (lf 1032292) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260687) (lf 693636811892932630) (lf 3260687) (lf 3260687))) (node (node (lf 102814874558611) (lf 9150539907251877609496) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602264933595545776) (lf 954875276826345526) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258181) (lf 137998776336406) (lf 7047258181) (lf 7047258181)) (node (lf 3440961) (lf 882802289893998640) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1008892084881145884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 927853687049044106) (lf 918839885556187200) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1076488969238724782) (lf 1130525566220091472) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 139275) (lf 918836587893719098) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 116554944118824) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322158224) (lf 1008922871206723668) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105581) (lf 7010456379322219577356) (lf 2105581) (lf 2105581))) (node (node (lf 117108525670547) (lf 774702701744554008) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911211163) (lf 8634031084182186917932) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869853) (lf 134702523547656) (lf 6241869853) (lf 6241869853)) (node (lf 3195163) (lf 765696604954247194) (lf 3195163) (lf 3195163))) (node (node (lf 12684861595) (lf 136349643374616) (lf 12684861595) (lf 12684861595)) (node (lf 55530505183301) (lf 126450683035702) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007335) (lf 1130496976098770982) (lf 15504007335) (lf 15504007335)) (node (lf 3178833) (lf 1071971072872398928) (lf 3178833) (lf 3178833)))) (node (node (node (lf 565253) (lf 1053925885017407512) (lf 565253) (lf 565253)) (node (lf 7046766601) (lf 10470015004) (lf 7046766601) (lf 7046766601)) (node (lf 114912724082885) (lf 1035933475868033088) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056437) (lf 675614716802023432) (lf 2056437) (lf 2056437))) (node (node (lf 1433759) (lf 105562445217856) (lf 1433759) (lf 1433759)) (node (lf 35737416605737) (lf 126452293746728) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133264076821) (lf 128657088397396) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248821441) (lf 1044912086343942156) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256632915856673923078) (lf 837753097467379736) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 35738356211743) (lf 94566456524844) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913288357382577569822) (lf 1130494775330652172) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162411) (lf 855785095410728998) (lf 3162411) (lf 3162411))) (node (node (lf 1564831) (lf 7527046286976412385308) (lf 1564831) (lf 1564831)) (node (lf 954875284611965122) (lf 126452293746742) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15638249672) (lf 1130511270018580522) (lf 15638249672) (lf 15638249672)) (node (lf 3391835) (lf 936859779073704010) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760605869319544422404) (lf 128652189450280) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6862972516324592599178) (lf 116553870131240) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 1008916274405441608) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 882806691161735176) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 14227767307) (lf 11879456905) (lf 11879456905)) (node (lf 450611) (lf 94566456148012) (lf 450611) (lf 450611)) (node (lf 2023575) (lf 16643981402) (lf 2023575) (lf 2023575)) (node (lf 3547567) (lf 792714904183635988) (lf 3547567) (lf 3547567))) (node (node (lf 10268876937) (lf 9150449835259330035736) (lf 10268876937) (lf 10268876937)) (node (lf 1581121) (lf 1053944574500094006) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 138001058529300) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 855785095679164458) (lf 3359031) (lf 3359031))) (node (node (lf 15100780689) (lf 7084387479601361141788) (lf 15100780689) (lf 15100780689)) (node (lf 44535120437257) (lf 900822186095870010) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407546245347) (lf 1130525564072607792) (lf 131407546245347) (lf 131407546245347)) (lf 3457381)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 900805695837372444) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1035930177333149754) (lf 1663051) (lf 1663051)) (node (lf 130307833036972) (lf 1103509464806129726) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 81000833945388945089052676) (lf 116557561364534) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 105561572507688) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396644407632502292496) (lf 112158642487372) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1040507) (lf 6493920523659648335884) (lf 1040507) (lf 1040507))) (node (node (lf 14161240211) (lf 16643981323) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261784) (lf 900814491930394668) (lf 136352328261784) (lf 136352328261784)) (node (lf 51133398278171) (lf 15704506474) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195157) (lf 792716003695263766) (lf 3195157) (lf 3195157))) (node (node (lf 837755303000948874) (lf 83571340165144) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5570650179) (lf 1035940071326974006) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616163) (lf 1130494776270176282) (lf 61029942616163) (lf 61029942616163)) (node (lf 3178821) (lf 8781695110963702595632) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 126455515504802) (lf 85770363420700) (lf 126455515504802) (lf 126455515504802)) (node (lf 1053955576127045770) (lf 116561118134336) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1007735) (lf 134705744511064) (lf 1007735) (lf 1007735))) (node (node (lf 253963) (lf 102261292744715) (lf 253963) (lf 253963)) (node (lf 11879702695) (lf 116556688949288) (lf 11879702695) (lf 11879702695)) (node (lf 6107586627) (lf 1117009263874228308) (lf 6107586627) (lf 6107586627)) (node (lf 1941693) (lf 792710506137124876) (lf 1941693) (lf 1941693))) (node (node (lf 702645114753925252) (lf 1053925882802274328) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224218816401005428890) (lf 1008900880974168108) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241820749) (lf 1130514566271811592) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 7231979445490303877146) (lf 3375389) (lf 3375389))) (node (node (lf 12684861581) (lf 837755296490520604) (lf 12684861581) (lf 12684861581)) (node (lf 97926090784102505085681668) (lf 8456454198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394278) (lf 138001058676774) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342673) (lf 1044957171689521246) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 864776899690758172) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 864785690750451752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 12885934144) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056439) (lf 828753600028393480) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 105561572507659) (lf 1187857) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 16643981352) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544200349672429731860) (lf 1117009264277127252) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3195139) (lf 7010456383720266088468) (lf 3195139) (lf 3195139))) (node (node (lf 86871620378770) (lf 10200989720) (lf 86871620378770) (lf 86871620378770)) (node (lf 69823216672799) (lf 9150638997438796218412) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 1130507969470382092) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 101166210547750) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 8633850931400998748188) (lf 14966579355) (lf 14966579355)) (node (lf 954875284410613892) (lf 16643981366) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030211084363) (lf 1130525563669954602) (lf 61030211084363) (lf 61030211084363)) (node (lf 3211615) (lf 1071971067906162768) (lf 3211615) (lf 3211615)))) (node (node (node (lf 109960827576452) (lf 8456044555) (lf 109960827576452) (lf 109960827576452)) (node (lf 8633913991695749628042) (lf 442408) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448523) (lf 109959619313736) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 1071957875511640072) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 6711623691) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 7822257251347178405932) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 1053965465221365856) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227913) (lf 101165002588180) (lf 3227913) (lf 3227913))) (node (node (lf 828746454143238280) (lf 900803495069286424) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575613) (lf 918839882200645686) (lf 12953575613) (lf 12953575613)) (node (lf 7181492323) (lf 1130525562193559572) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 882798991359115306) (lf 3359035) (lf 3359035))) (node (node (lf 15101075609) (lf 8633913981795782049820) (lf 15101075609) (lf 15101075609)) (node (lf 57730333810761) (lf 112162668904506) (lf 57730333810761) (lf 57730333810761)) (node (lf 129207851638955) (lf 134702926594110) (lf 129207851638955) (lf 129207851638955)) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 6778363945) (lf 112160655638556) (lf 6778363945) (lf 6778363945)) (node (lf 58829979639883) (lf 136351925076026) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 1130525565414785092) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112710479093893) (lf 9328951350) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 954875276826345512) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 1053954470105088076) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056427) (lf 7453151215494289850380) (lf 2056427) (lf 2056427))) (node (node (lf 5704425491) (lf 136348771008632) (lf 5704425491) (lf 5704425491)) (node (lf 1531963) (lf 8486421102795223040044) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 1130484879457419272) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 1044936278686892054) (lf 3162391) (lf 3162391))) (node (node (lf 51129237069845) (lf 9150593950447406153752) (lf 51129237069845) (lf 51129237069845)) (node (lf 14161584323) (lf 116554273030198) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 138001058578458) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342661) (lf 1044939579503476798) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 3288670247) (lf 1035913683048103964) (lf 3288670247) (lf 3288670247)) (node (lf 59928820162635) (lf 1116998268757950528) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007715) (lf 5460866824533992112136) (lf 1007715) (lf 1007715))) (node (node (lf 81605370723245044590002182) (lf 12483387450) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 8456454184) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8634085149367948017748) (lf 14295916739) (lf 14295916739)) (node (lf 69826975096895) (lf 7453340366678639755276) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 954848892909928580) (lf 774702704831594520) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685107357) (lf 11543461932) (lf 12685107357) (lf 12685107357)) (node (lf 69825498701915) (lf 1103509461182251016) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178789) (lf 909811793030365210) (lf 3178789) (lf 3178789))) (node (node (lf 2080595991) (lf 85768618180636) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115943860034904068) (lf 126450683117622) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500754985) (lf 137999850078246) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424597) (lf 909831584239665214) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 1053928084040663068) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 1008900880973791272) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062963875027697860) (lf 112163608428616) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056403) (lf 8781397851398063046664) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 112159514902604) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 918828887084285996) (lf 106114751783085) (lf 106114751783085)) (node (lf 134154714497220) (lf 128649974808666) (lf 134154714497220) (lf 134154714497220)) (node (lf 3260675) (lf 7231871355800711905300) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346057) (lf 7822257240352062128152) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405487) (lf 1116987274044571692) (lf 106115691405487) (lf 106115691405487)) (node (lf 12986944728738600517712) (lf 1103509461450686476) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244337) (lf 855775194571587622) (lf 3244337) (lf 3244337))) (node (node (lf 12953313437) (lf 918820090991263772) (lf 12953313437) (lf 12953313437)) (node (lf 15503843529) (lf 7822284280641524072506) (lf 15503843529) (lf 15503843529)) (node (lf 59930564976683) (lf 134702523875376) (lf 59930564976683) (lf 59930564976683)) (lf 3318163))) (node (node (node (lf 106507) (lf 94564711235595) (lf 106507) (lf 106507)) (node (lf 59926672416811) (lf 954865381221548072) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695947) (lf 1117002667207360584) (lf 1695947) (lf 1695947)) (node (lf 2040055) (lf 8781505937789120135176) (lf 2040055) (lf 2040055))) (node (node (lf 5570207763) (lf 737291) (lf 5570207763) (lf 5570207763)) (node (lf 20669939732) (lf 837764097147093036) (lf 20669939732) (lf 20669939732)) (node (lf 66526963769417) (lf 128657893703776) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 7674728321559367811092) (lf 3178765) (lf 3178765))) (node (node (lf 50029725442067) (lf 900803496814116888) (lf 50029725442067) (lf 50029725442067)) (node (lf 17248559295) (lf 1035933474257109046) (lf 17248559295) (lf 17248559295)) (node (lf 15504007363) (lf 1130488178931875862) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 882806693846089776) (lf 3522875) (lf 3522875))) (node (node (lf 1008911880251736208) (lf 7527136358968959959068) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12101532535098593320968) (lf 8634031091878768312378) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 9224435015574619766954) (lf 134704134553680) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3457387)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 954848889621086236) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 918839883140268096) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411994831) (lf 138002265997386) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7526974222789667537028) (lf 136348770959414) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 1117004865827602472) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322191048) (lf 1035940072937799756) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105595) (lf 8559955859918876213260) (lf 2105595) (lf 2105595))) (node (node (lf 5704491029) (lf 702645111464624152) (lf 5704491029) (lf 5704491029)) (node (lf 11585104751532957909034) (lf 918828890439909420) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584816600607743361050) (lf 1130494775062216712) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293463) (lf 936831191771381782) (lf 3293463) (lf 3293463))) (node (node (lf 10478164980977407000588) (lf 83571340247064) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1859779) (lf 14227767350) (lf 1859779) (lf 1859779)) (node (lf 131407277777063) (lf 137999044771866) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244363) (lf 111063023157322) (lf 3244363) (lf 3244363)))) (node (node (node (lf 106501) (lf 702645114081869848) (lf 106501) (lf 106501)) (node (lf 57727649128487) (lf 85770363502620) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162629) (lf 1035933474257403968) (lf 59928820162629) (lf 59928820162629)) (node (lf 811059) (lf 7010429355525432049672) (lf 811059) (lf 811059))) (node (node (lf 1695889) (lf 954868683447631936) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 128649974808616) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1053958868151599188) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902398014) (lf 8781559983183671934988) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 30238650327059) (lf 8633850929201975492632) (lf 30238650327059) (lf 30238650327059)) (node (lf 864795044787617948) (lf 123156845821996) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913153249393756454942) (lf 666609718919331852) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 828755801064947750) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 85770363011100) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 8456536118) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500509225) (lf 1130534359494672422) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227993) (lf 909834882774548548) (lf 3227993) (lf 3227993)))) (node (node (node (lf 40134926082057) (lf 3624206347) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167038635) (lf 1116987273641295912) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062963875027648652) (lf 9150539933640156676168) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1728691) (lf 7231916385199915925512) (lf 1728691) (lf 1728691))) (node (node (lf 1187981) (lf 116557561413716) (lf 1187981) (lf 1187981)) (node (lf 97318457409680) (lf 94564711317548) (lf 97318457409680) (lf 97318457409680)) (node (lf 1827027) (lf 15435874394) (lf 1827027) (lf 1827027)) (node (lf 3350935) (lf 6494019607249497178132) (lf 3350935) (lf 3350935))) (node (node (lf 84122774184073) (lf 864774698050256920) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935583390) (lf 954865381221548086) (lf 105565935583390) (lf 105565935583390)) (node (lf 17248821471) (lf 1130494775867523092) (lf 17248821471) (lf 17248821471)) (node (lf 3424565) (lf 909818390100131878) (lf 3424565) (lf 3424565))) (node (node (lf 10537345169) (lf 85768618295324) (lf 10537345169) (lf 10537345169)) (node (lf 126457663258818) (lf 8633941019886220738618) (lf 126457663258818) (lf 126457663258818)) (node (lf 58830516477995) (lf 1130514568956166192) (lf 58830516477995) (lf 58830516477995)) (lf 3490145))) (node (node (node (lf 1155211) (lf 11543085067) (lf 1155211) (lf 1155211)) (node (lf 7315267629) (lf 12482723880) (lf 7315267629) (lf 7315267629)) (node (lf 1958095) (lf 8486457149184428113996) (lf 1958095) (lf 1958095)) (node (lf 206716307161192) (lf 909801897425715208) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10134659219) (lf 9329164378) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161687) (lf 8486367059599694495788) (lf 65425170161687) (lf 65425170161687)) (node (lf 12691900407449987481672) (lf 126452293746788) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326221) (lf 936830092259754004) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 8265096191712208519192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526449) (lf 105561572507702) (lf 12953526449) (lf 12953526449)) (node (lf 1053968771877191842) (lf 138001058545686) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3309887) (lf 1044936280431722544) (lf 3309887) (lf 3309887))) (node (node (lf 319523) (lf 864776897073512476) (lf 319523) (lf 319523)) (node (lf 15638077641) (lf 12482986042) (lf 15638077641) (lf 15638077641)) (node (lf 7315742797) (lf 138003608961118) (lf 7315742797) (lf 7315742797)) (lf 3260783))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 8265042150715703230492) (lf 11476983971) (lf 11476983971)) (node (lf 128106595131529) (lf 12483067962) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726093) (lf 1130517868430622782) (lf 15906726093) (lf 15906726093))) (node (node (lf 24740152582149) (lf 105562444922934) (lf 24740152582149) (lf 24740152582149)) (node (lf 103915728511117) (lf 1008911876090232872) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395977) (lf 1053954470105006156) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410315284664) (lf 5682263784414951669772) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013723795) (lf 15435874315) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184537) (lf 900814489514475564) (lf 136902151184537) (lf 136902151184537)) (node (lf 103972048137830297449857048) (lf 136347898544228) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293455) (lf 8191048005539336503318) (lf 3293455) (lf 3293455))) (node (node (lf 6862900449933387776138) (lf 954846692342661144) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 112156226453558) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1130525562327777302) (lf 7315693637) (lf 7315693637)) (node (lf 3506497) (lf 909823887658270768) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 85768618590236) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634004080183119200394) (lf 8265096213702441074752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407344681134) (lf 1103509466014089296) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 139271) (lf 954865381221548043) (lf 139271) (lf 139271)) (node (lf 7449468967) (lf 1053958868151468072) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229187940496) (lf 116554944168020) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105533) (lf 693631314334793740) (lf 2105533) (lf 2105533))) (node (node (lf 117108525703317) (lf 837753097467265048) (lf 117108525703317) (lf 117108525703317)) (node (lf 9224227824150620029098) (lf 116559775957036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321749) (lf 138001058430984) (lf 6510321749) (lf 6510321749)) (node (lf 3244315) (lf 792718202718519322) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 1116976278928293912) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 128649974726710) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577847527) (lf 1103478676869480486) (lf 16577847527) (lf 16577847527)) (node (lf 3211601) (lf 122058139484248) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 83571339624459) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 1116978477951549468) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323595) (lf 128655746220096) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007267) (lf 7010456377123196321800) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 12885426187) (lf 1695903) (lf 1695903)) (node (lf 26941055115281) (lf 15704342568) (lf 26941055115281) (lf 26941055115281)) (node (lf 48933972254741) (lf 1053958869493825620) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303889002688) (lf 1071933684510818316) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10256632915856606773254) (lf 864774695634255896) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956087) (lf 126455380754476) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321423) (lf 1130496974353940492) (lf 15101321423) (lf 15101321423)) (node (lf 3195179) (lf 882806693175001126) (lf 3195179) (lf 3195179))) (node (node (lf 1826975) (lf 7822194192156302082076) (lf 1826975) (lf 1826975)) (node (lf 7822338331541218279556) (lf 15704342582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16644907208) (lf 1130514568553513002) (lf 16644907208) (lf 16644907208)) (node (lf 3440987) (lf 1044946171204403274) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760605869320014209030) (lf 327691) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8633859947400709554314) (lf 6040240168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 9150593976835685220424) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 936849886690279432) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940553) (lf 116556688949259) (lf 14026940553) (lf 14026940553)) (node (lf 483379) (lf 7084387488397454164012) (lf 483379) (lf 483379)) (node (lf 135254830104726) (lf 1032282) (lf 135254830104726) (lf 135254830104726)) (node (lf 3383707) (lf 8560081965106489327636) (lf 3383707) (lf 3383707))) (node (node (lf 12416393365) (lf 864774699795087384) (lf 12416393365) (lf 12416393365)) (node (lf 175926223028272) (lf 12482723894) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 1130507970007253012) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 101166478983210) (lf 3408183) (lf 3408183))) (node (node (lf 15101075613) (lf 7822257242551085383708) (lf 15101075613) (lf 15101075613)) (node (lf 57730333745221) (lf 8633977048683239768122) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411962059) (lf 1103509463866605616) (lf 131407411962059) (lf 131407411962059)) (lf 3506533)))) (node (node (node (node (lf 286731) (lf 3375481) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 7822338307344378200092) (lf 15235113123) (lf 15235113123)) (node (lf 50033081294923) (lf 128655343566906) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 1130531062570352702) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 6040240139) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1008916274136809512) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632502259728) (lf 1008918473428697164) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007723) (lf 828743704692031500) (lf 1007723) (lf 1007723))) (node (node (lf 7748434236364146507923) (lf 16644137080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513944) (lf 7822338316140471222316) (lf 16644513944) (lf 16644513944)) (node (lf 51133398212635) (lf 1117021358905032810) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227925) (lf 855785094336987158) (lf 3227925) (lf 3227925))) (node (node (lf 837756402512576650) (lf 1008889886126374936) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 6644392003) (lf 1053954470104891446) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616103) (lf 1130496975293464602) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195205) (lf 909831590682116158) (lf 3195205) (lf 3195205)))) (node (node (node (lf 873787397950750852) (lf 3359103) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15436406946) (lf 1008892085149630492) (lf 15436406946) (lf 15436406946)) (node (lf 1679437) (lf 9150539929242110165056) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 138004682096728) (lf 974947) (lf 974947))) (node (node (lf 385035) (lf 1053944576715079738) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 128649974726696) (lf 12819243183) (lf 12819243183)) (node (lf 6107586579) (lf 116556688998484) (lf 6107586579) (lf 6107586579)) (node (lf 1153058959936815292) (lf 855785093665898508) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 7822122132367603810436) (lf 10200875032) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9224227823600260169882) (lf 94564711612460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 1130517864806744072) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 7453340374375221149722) (lf 3440925) (lf 3440925))) (node (node (lf 103914386137229) (lf 918820090991149084) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681079912863791333380) (lf 123152013983798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1130507971215212582) (lf 1908841) (lf 1908841)) (node (lf 3277139) (lf 1071984267011932264) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221601413) (lf 954848892238331932) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 918828887084204072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 1116998269160849472) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 7010510420318724866056) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 105562445430848) (lf 1140957193) (lf 1140957193)) (node (lf 11215841098488869093392) (lf 1032232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544200348022960848916) (lf 123152013983834) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3219847) (lf 693635712381304852) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 1116976278525100056) (lf 1253401) (lf 1253401)) (node (lf 96111964126363120197550110) (lf 1053936879261270060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690051161) (lf 1130514566540247052) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326251) (lf 999900283486847014) (lf 3326251) (lf 3326251))) (node (node (lf 12819095703) (lf 94568469331996) (lf 12819095703) (lf 12819095703)) (node (lf 954875284611965060) (lf 1032246) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 61030211084331) (lf 1103509463463952426) (lf 61030211084331) (lf 61030211084331)) (lf 3244383))) (node (node (node (lf 109961364447364) (lf 94567328563244) (lf 109961364447364) (lf 109961364447364)) (node (lf 1417261) (lf 136347495350312) (lf 1417261) (lf 1417261)) (node (lf 1712335) (lf 9150639012831959007304) (lf 1712335) (lf 1712335)) (node (lf 8523800631) (lf 7231979435594699227144) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 9328951386) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 837764094731173932) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 15033204832) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 7453340371076686266388) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 8633977029991542095896) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 954868679756480566) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459523) (lf 1103509461987557396) (lf 7181459523) (lf 7181459523)) (node (lf 3391803) (lf 909820589123387434) (lf 3391803) (lf 3391803))) (node (node (lf 864778000343957648) (lf 102265050841116) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 48933703852041) (lf 954865381624414266) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444023324234498250) (lf 138001461477438) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3342697)))) (node (node (node (node (lf 548899) (lf 3473785) (lf 548899) (lf 548899)) (node (lf 827433) (lf 9150503880653881835548) (lf 827433) (lf 827433)) (node (lf 58829979607107) (lf 12483280954) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538449985582) (lf 1103509465208782916) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 112711552835717) (lf 128652189450294) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 1008918473160097832) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 13691027532) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056379) (lf 7674512144379207122956) (lf 2056379) (lf 2056379))) (node (node (lf 1946361877) (lf 702645107438092312) (lf 1946361877) (lf 1946361877)) (node (lf 34638576115739) (lf 8633995055385167888428) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357961290) (lf 1130485978969063432) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211543) (lf 855766398478565398) (lf 3211543) (lf 3211543))) (node (node (lf 51129237069837) (lf 1053925882802765848) (lf 51129237069837) (lf 51129237069837)) (node (lf 15235326147) (lf 1008922871206674486) (lf 15235326147) (lf 15235326147)) (node (lf 15638257891) (lf 1130507970409906202) (lf 15638257891) (lf 15638257891)) (node (lf 3424585) (lf 936856486981271620) (lf 3424585) (lf 3424585)))) (node (node (node (lf 73733) (lf 3506559) (lf 73733) (lf 73733)) (node (lf 2751782921) (lf 1053928081826021404) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921869) (lf 105561572720704) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007699) (lf 630578720528236552) (lf 1007699) (lf 1007699))) (node (node (lf 1187979) (lf 102263037575175) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 123152013983784) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 123159530176596) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 855760900920426508) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954848893111279748) (lf 8264916047727113371672) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12953559213) (lf 94566456442924) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701855) (lf 1130531058946473992) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227941) (lf 936833390794637338) (lf 3227941) (lf 3227941))) (node (node (lf 4228112411) (lf 1053928081825529884) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342723) (lf 128649974808630) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500738633) (lf 1130525563401519142) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490133) (lf 936853182003937342) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 10469212171) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 94564711235624) (lf 129204361732267) (lf 129204361732267)) (node (lf 936861435992506508) (lf 8265096218100487585864) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056371) (lf 7231889363602151653384) (lf 2056371) (lf 2056371))) (node (node (lf 5435957257) (lf 112156897542151) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 954857684640120876) (lf 106114751766673) (lf 106114751766673)) (node (lf 134154714497172) (lf 819290) (lf 134154714497172) (lf 134154714497172)) (node (lf 3293443) (lf 7674593213570546450452) (lf 3293443) (lf 3293443))) (node (node (lf 48929945329673) (lf 837753100285984792) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691405471) (lf 864793387331960886) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457348696) (lf 1130534357749841932) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309873) (lf 8560145025396877279270) (lf 3309873) (lf 3309873))) (node (node (lf 15100797085) (lf 954848888547098652) (lf 15100797085) (lf 15100797085)) (node (lf 1892553) (lf 864793389076840506) (lf 1892553) (lf 1892553)) (node (lf 61030076801099) (lf 138001058758704) (lf 61030076801099) (lf 61030076801099)) (lf 3342687))) (node (node (node (lf 221195) (lf 1053936877918584839) (lf 221195) (lf 221195)) (node (lf 3020251149) (lf 102260621656104) (lf 3020251149) (lf 3020251149)) (node (lf 14966972619) (lf 954875277229064268) (lf 14966972619) (lf 14966972619)) (node (lf 2023655) (lf 7453367386077380771848) (lf 2023655) (lf 2023655))) (node (node (lf 1812127763) (lf 136348770959450) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 7527136367765052981292) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287234073) (lf 136354475212896) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195149) (lf 882786896731209748) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 918817893578801176) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557171377) (lf 1053947873035026486) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 1130494776001740822) (lf 15504007331) (lf 15504007331)) (node (lf 3211583) (lf 936849889374634032) (lf 3211583) (lf 3211583))) (node (node (lf 1008911880251703440) (lf 7822284264148849655836) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 14027399365) (lf 116560715481146) (lf 14027399365) (lf 14027399365)) (node (lf 9224444022773874507946) (lf 138002669437008) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3506539)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 116558702215196) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 8265060184905422045248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994799) (lf 1130525565817438282) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7527046280383705464964) (lf 8456159243) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 112158642372648) (lf 3154468903) (lf 3154468903)) (node (lf 8265082710607389065360) (lf 128656551526476) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056429) (lf 8781316788803793485836) (lf 2056429) (lf 2056429))) (node (node (lf 5704425477) (lf 85772107743256) (lf 5704425477) (lf 5704425477)) (node (lf 11585104751532957909018) (lf 954857685043019820) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 1130496974085505032) (lf 6510321755) (lf 6510321755)) (node (lf 3326231) (lf 999881586957287446) (lf 3326231) (lf 3326231))) (node (node (lf 1279072873654419468) (lf 128653061865496) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1613893) (lf 116556688949302) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1130525562596212762) (lf 16577798375) (lf 16577798375)) (node (lf 3293515) (lf 1071967774337515594) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630618117) (lf 774702708119928856) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 9150638988642703196188) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 12885721152) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 666607517547266056) (lf 679987) (lf 679987))) (node (node (lf 1302667) (lf 105559156588555) (lf 1302667) (lf 1302667)) (node (lf 8781505959783715651750) (lf 819240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369429) (lf 14227898452) (lf 48933972369429) (lf 48933972369429)) (node (lf 14093884496544365527102) (lf 936825694213242892) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 84022336846697872777953286) (lf 94568200896536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 12913288357932669026334) (lf 1130484879725854732) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3260711) (lf 828759099599880230) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 774704901438930972) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342661) (lf 1053968763756265526) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282128667113555558440) (lf 1130500274902138922) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277145) (lf 936856480538820676) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79790579942186610048679940) (lf 116557561364520) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082649251) (lf 94566456066088) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695823) (lf 954873080621727816) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 8560081958509419560968) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456909) (lf 1008922874092453972) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 1035922479140749356) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728663) (lf 15704342618) (lf 1728663) (lf 1728663)) (node (lf 3416479) (lf 765693306419363860) (lf 3416479) (lf 3416479))) (node (node (lf 101715094462613) (lf 8486367048604578218008) (lf 101715094462613) (lf 101715094462613)) (node (lf 864796144299262110) (lf 102260621656118) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 17248821457) (lf 1130496974890811412) (lf 17248821457) (lf 17248821457)) (node (lf 3473717) (lf 999890383050309670) (lf 3473717) (lf 3473717))) (node (node (lf 12953297049) (lf 10469425180) (lf 12953297049) (lf 12953297049)) (node (lf 1646665) (lf 105565599039546) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261609034) (lf 1130517867491098672) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3514795))) (node (node (node (lf 1269899) (lf 1116987274916986924) (lf 1269899) (lf 1269899)) (node (lf 103915728511147) (lf 102263037575208) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040845519) (lf 8634031101774372962380) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161176) (lf 936823495189987336) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403094675) (lf 15033171979) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 105564659515436) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691792317210304249880) (lf 15704342628) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162383) (lf 999880487445659668) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897477251082) (lf 954846690597830680) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197695665) (lf 109957874253878) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930430972003) (lf 1130507970141470742) (lf 59930430972003) (lf 59930430972003)) (node (lf 3350935) (lf 855780692129726512) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 105563585773596) (lf 352291) (lf 352291)) (node (lf 14027399305) (lf 102263037837370) (lf 14027399305) (lf 14027399305)) (node (lf 7315742765) (lf 134705745166440) (lf 7315742765) (lf 7315742765)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 900805694092541980) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035209) (lf 1116994970223149114) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726061) (lf 138001460691006) (lf 15906726061) (lf 15906726061))) (node (node (lf 42334217805837) (lf 112159514787894) (lf 42334217805837) (lf 42334217805837)) (node (lf 846773498580123788) (lf 105559827677224) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 101553310987325458780586000) (lf 13690945612) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1121531563521933496) (lf 6124985642184786214924) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161207443) (lf 15704342539) (lf 14161207443) (lf 14161207443)) (node (lf 12886417560) (lf 8633977040986658373676) (lf 12886417560) (lf 12886417560)) (node (lf 52233044189211) (lf 136354877866086) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326223) (lf 828753600967917590) (lf 3326223) (lf 3326223))) (node (node (lf 711654513434574986) (lf 83569595334680) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033730115) (lf 1008918473160097846) (lf 5033730115) (lf 5033730115)) (node (lf 13134568226422340206660) (lf 1103509462121775126) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522881) (lf 936845485422542896) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 10469720092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053955576194228362) (lf 954868680830386240) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131407076245678) (lf 1130534362313244752) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253969) (lf 102260621656075) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 14227767336) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1053958868151517268) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 828753600296828940) (lf 2007277) (lf 2007277))) (node (node (lf 117108257235077) (lf 954846689523728408) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150620029082) (lf 9150539918246993887276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321741) (lf 1130507969201946632) (lf 6510321741) (lf 6510321741)) (node (lf 3277083) (lf 855785094605422618) (lf 3277083) (lf 3277083))) (node (node (lf 10537312397) (lf 774704900767809564) (lf 10537312397) (lf 10537312397)) (node (lf 55531042086981) (lf 737334) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911015) (lf 1130500274633703462) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 127555697705048) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 85765531074571) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 94561624227880) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1053947874377547840) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 693629115311538184) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 12886040640) (lf 1695919) (lf 1695919)) (node (lf 35737416605713) (lf 1117021358502264872) (lf 35737416605713) (lf 35737416605713)) (node (lf 51132995510293) (lf 136353669906516) (lf 51132995510293) (lf 51132995510293)) (node (lf 3162371) (lf 675621313871790100) (lf 3162371) (lf 3162371))) (node (node (lf 10268893331) (lf 83569595039768) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956063) (lf 1035922480751755308) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321375) (lf 1130500272888872972) (lf 15101321375) (lf 15101321375)) (node (lf 3244331) (lf 909828290939273254) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 774704903854850076) (lf 10671579287) (lf 10671579287)) (node (lf 918844288368394372) (lf 1117021358502264886) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925227) (lf 1130517867088445482) (lf 1925227) (lf 1925227)) (node (lf 3490139) (lf 1071967769371279434) (lf 3490139) (lf 3490139)))) (node (node (node (lf 83572548509828) (lf 1138728) (lf 83572548509828) (lf 83572548509828)) (node (lf 8633913991695816810634) (lf 123151745204264) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 13422592072) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 101164197281800) (lf 8121147495) (lf 8121147495))) (node (node (lf 1450129) (lf 116557561708628) (lf 1450129) (lf 1450129)) (node (lf 417811) (lf 7379535393577343860780) (lf 417811) (lf 417811)) (node (lf 53332287332425) (lf 136347898544218) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 855785094202769428) (lf 3178761) (lf 3178761))) (node (node (lf 101715094446217) (lf 7822320290746845429784) (lf 101715094446217) (lf 101715094446217)) (node (lf 21475369022) (lf 1116994970222805046) (lf 21475369022) (lf 21475369022)) (node (lf 6778806339) (lf 1130514567077117972) (lf 6778806339) (lf 6778806339)) (node (lf 3424567) (lf 855777393594843178) (lf 3424567) (lf 3424567))) (node (node (lf 12953264273) (lf 837755298638151708) (lf 12953264273) (lf 12953264273)) (node (lf 48933166948361) (lf 918836584605384762) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962027) (lf 1130531061630828592) (lf 131407411962027) (lf 131407411962027)) (lf 3539301)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 827427) (lf 8265060165114212745244) (lf 827427) (lf 827427)) (node (lf 50032947060803) (lf 9150639005135377612858) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324327) (lf 1130534361105285182) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293082253) (lf 9328869430) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763674252) (lf 1053952271081603112) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912858317001) (lf 8634085144969901506636) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007707) (lf 7010429357724455305228) (lf 1007707) (lf 1007707))) (node (node (lf 1220629) (lf 1032199) (lf 1220629) (lf 1220629)) (node (lf 136352328261784) (lf 918828888023990316) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232909905947) (lf 16644030584) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277077) (lf 936849887629803542) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 8486511163792654336024) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 13690830902) (lf 1614019) (lf 1614019)) (node (lf 61029808365607) (lf 1130500273828397082) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227973) (lf 936853188446388286) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 15436464295) (lf 123155772080156) (lf 15436464295) (lf 15436464295)) (node (lf 44535388921925) (lf 954868682575216704) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 1130534363252768862) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 12482723847) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 737320) (lf 16040468655) (lf 16040468655)) (node (lf 12470404363979179180050) (lf 1008922871475208276) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 69826975227999) (lf 936849886958714892) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 954848893111279762) (lf 7379472332187444281368) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12953559227) (lf 1035922479141044268) (lf 12953559227) (lf 12953559227)) (node (lf 6241755165) (lf 137997836812296) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 855768597501820954) (lf 3490077) (lf 3490077))) (node (node (lf 846763051944411276) (lf 954848888546983964) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681115941660810297348) (lf 15033172022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 1130514568285077542) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342675) (lf 7674728344649111994430) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221666949) (lf 85771235835932) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 954857684640038952) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724033677) (lf 7822338331533634011208) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 7231871349203642138632) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 918844284475113544) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 837764092583657516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544200349672429617172) (lf 1053965465221333082) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3227907) (lf 6494001592850987663380) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 83571339870232) (lf 13745439023113) (lf 13745439023113)) (node (lf 96114251527134608856825886) (lf 136350985551916) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690018385) (lf 1130517865075179532) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 1044936279760633894) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 837755296490635292) (lf 14966841503) (lf 14966841503)) (node (lf 1646787) (lf 136347898544182) (lf 1646787) (lf 1646787)) (node (lf 59930565173323) (lf 1130531061228175402) (lf 59930565173323) (lf 59930565173323)) (lf 3277151))) (node (node (node (lf 109961364504713) (lf 837764092583575559) (lf 109961364504713) (lf 109961364504713)) (node (lf 3288703019) (lf 8456159272) (lf 3288703019) (lf 3288703019)) (node (lf 14966989007) (lf 1053952272424058952) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 855758701897170952) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 128649974726667) (lf 1543675923) (lf 1543675923)) (node (lf 102266595197074) (lf 8633913990591875072044) (lf 102266595197074) (lf 102266595197074)) (node (lf 48933972287513) (lf 1117015860944076896) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293449) (lf 855765298966937620) (lf 3293449) (lf 3293449))) (node (node (lf 32437673631771) (lf 109961363914776) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575609) (lf 105559156588598) (lf 12953575609) (lf 12953575609)) (node (lf 7181459491) (lf 1130531059751780372) (lf 7181459491) (lf 7181459491)) (node (lf 3440955) (lf 999892582073565226) (lf 3440955) (lf 3440955))) (node (node (lf 1008893188419813520) (lf 9150422815860589019164) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 57729796874249) (lf 8265096210403906191418) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234498218) (lf 134703329247300) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3391851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 827437) (lf 954848888949997596) (lf 827437) (lf 827437)) (node (lf 99739700883462732043010058) (lf 1116994970625966138) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538181550126) (lf 1130534361507938372) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112711552966797) (lf 442379) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 112156897542184) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 1117004865827799116) (lf 123709085556881) (lf 123709085556881)) (node (lf 893021) (lf 666609716570521612) (lf 893021) (lf 893021))) (node (node (lf 46731190542357) (lf 6862891440528599253016) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 112161729380396) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961242) (lf 1130488177992351752) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227927) (lf 8191210135125922136086) (lf 3227927) (lf 3227927))) (node (node (lf 1279072873654468628) (lf 10201366552) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1663171) (lf 116554944118838) (lf 1663171) (lf 1663171)) (node (lf 128108608643239) (lf 1130514567479771162) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162443) (lf 107764488273988) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 7046766631) (lf 10469802012) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 1008911876358930496) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007667) (lf 6124985639985762959368) (lf 1007667) (lf 1007667))) (node (node (lf 1302673) (lf 102263037575179) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 1035951066443415592) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 9150593983432754987092) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529118) (lf 7674755338759085572108) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237015) (lf 774702705502683160) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 1008900881242652716) (lf 12953559197) (lf 12953559197)) (node (lf 69825364451407) (lf 1130534357481406472) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 999883785980543002) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 10469310492) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 819254) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500738601) (lf 1103509463195516966) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539285) (lf 999903577189843006) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 1116978478823964700) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 1053936877918584872) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027697804) (lf 954873078876897352) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859795) (lf 828759097586614280) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 112156897542155) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 94564040228908) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098995421161226388) (lf 136347495727194) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3318163) (lf 747678907909849108) (lf 3318163) (lf 3318163))) (node (node (lf 1261056275853262868) (lf 837753102030815256) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 864796144299262110) (lf 900822184887795766) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401323098192) (lf 1130485979774369812) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375413) (lf 7674728331454972461094) (lf 3375413) (lf 3375413))) (node (node (lf 12953313433) (lf 85767947206684) (lf 12953313433) (lf 12953313433)) (node (lf 1892547) (lf 864793389747929146) (lf 1892547) (lf 1892547)) (node (lf 61030076801067) (lf 1130507971886301232) (lf 61030076801067) (lf 61030076801067)) (lf 3408225))) (node (node (node (lf 352267) (lf 1053936877918584843) (lf 352267) (lf 352267)) (node (lf 7315234859) (lf 1008908577555300392) (lf 7315234859) (lf 7315234859)) (node (lf 16040714443) (lf 8265096220299510841420) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 882780299661443080) (lf 2039929) (lf 2039929))) (node (node (lf 3422773267) (lf 8456454151) (lf 3422773267) (lf 3422773267)) (node (lf 34638307680279) (lf 7822284272944942678060) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769369) (lf 15033417824) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 7674755343157132083220) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 112160387203096) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559225) (lf 12885426230) (lf 12953559225) (lf 12953559225)) (node (lf 15772442819) (lf 1130496975025029142) (lf 15772442819) (lf 15772442819)) (node (lf 3244351) (lf 101166881636400) (lf 3244351) (lf 3244351))) (node (node (lf 1008911880117485712) (lf 864776896402423836) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 15638012101) (lf 954865384040333370) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 12349038680) (lf 1941613) (lf 1941613)) (lf 3539307)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 9150539909450900865052) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509478091) (lf 918839883811356736) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407344877774) (lf 1130531063375659082) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7527046286980976582794) (lf 9329164342) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 116554273030184) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 136353133035596) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056381) (lf 675616915825278988) (lf 2056381) (lf 2056381))) (node (node (lf 83418980732527781374738436) (lf 9150287705672744402968) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957843482) (lf 8265096202707324796972) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869909) (lf 1103478674856214536) (lf 6241869909) (lf 6241869909)) (node (lf 3522841) (lf 828753601236353050) (lf 3522841) (lf 3522841))) (node (node (lf 10537361557) (lf 9150638986443679940632) (lf 10537361557) (lf 10537361557)) (node (lf 46734143692867) (lf 123151745499190) (lf 46734143692867) (lf 46734143692867)) (node (lf 15638257831) (lf 1130531060154433562) (lf 15638257831) (lf 15638257831)) (node (lf 3342667) (lf 114361558040656) (lf 3342667) (lf 3342667)))) (node (node (node (lf 172037) (lf 954846693215076376) (lf 172037) (lf 172037)) (node (lf 3288670217) (lf 1053928083168247836) (lf 3288670217) (lf 3288670217)) (node (lf 59928820162573) (lf 1116998268758032448) (lf 59928820162573) (lf 59928820162573)) (node (lf 13651140118577370775602) (lf 8559955857719852957704) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1433739) (lf 105562445135936) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 8456536104) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 1117009263874310228) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018081) (lf 8781587004781436207116) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256524826167014998022) (lf 9150359763266782461976) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356244535) (lf 1053936877919043628) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424664121374) (lf 1130485979237498892) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309863) (lf 7010555472807673069606) (lf 3309863) (lf 3309863))) (node (node (lf 1302683) (lf 6862963500321660567580) (lf 1302683) (lf 1302683)) (node (lf 117111478853765) (lf 15435874358) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915977) (lf 138001058709546) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342681) (lf 8781587035567761784900) (lf 3342681) (lf 3342681)))) (node (node (node (lf 79791760533807327459983364) (lf 6711214091) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167055019) (lf 102258474139688) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465227) (lf 1053952271081750600) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 8781442887394336833544) (lf 2040053) (lf 2040053))) (node (node (lf 14026940557) (lf 116557561495636) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 1053936877918666796) (lf 105564995944592) (lf 105564995944592)) (node (lf 2023647) (lf 1117021358502264922) (lf 2023647) (lf 2023647)) (node (lf 3449251) (lf 7231916391796985692180) (lf 3449251) (lf 3449251))) (node (node (lf 10268893321) (lf 8633941001194523066392) (lf 10268893321) (lf 10268893321)) (node (lf 105565935485086) (lf 102261292744758) (lf 105565935485086) (lf 105565935485086)) (node (lf 140752589668560) (lf 1130500273425743892) (lf 140752589668560) (lf 140752589668560)) (node (lf 3506485) (lf 1044926379995103270) (lf 3506485) (lf 3506485))) (node (node (lf 15100780697) (lf 1116978477548355612) (lf 15100780697) (lf 15100780697)) (node (lf 48933703852101) (lf 9150449853951027707962) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261609002) (lf 134701986283568) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391845))) (node (node (node (lf 1400971) (lf 102258474139655) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 900825483422728232) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 116561923440716) (lf 1712209) (lf 1712209)) (node (lf 206716307046488) (lf 999873890375893000) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12013707411) (lf 123153758814219) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 9150449846254446313516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987481624) (lf 1117021358502264932) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3211535) (lf 1071938082557329428) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 8486457120597125791768) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17248559289) (lf 1053952271081603126) (lf 17248559289) (lf 17248559289)) (node (lf 7315693667) (lf 1130514567211335702) (lf 7315693667) (lf 7315693667)) (node (lf 3375425) (lf 8560145030894435418160) (lf 3375425) (lf 3375425))) (node (node (lf 2886000675) (lf 9150449837458353291292) (lf 2886000675) (lf 2886000675)) (node (lf 15638012041) (lf 1008908577824047162) (lf 15638012041) (lf 15638012041)) (node (lf 7315693645) (lf 138004682702958) (lf 7315693645) (lf 7315693645)) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 9150485866255372320796) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249731208) (lf 102263037919290) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906480301) (lf 1130525565012131902) (lf 15906480301) (lf 15906480301))) (node (node (lf 80999653353768227677749252) (lf 116553870131211) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062952877965025450) (lf 12885426216) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 12396576851988690042896) (lf 1117004865827717196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056315) (lf 6272559594774731063308) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 1117021359777448042) (lf 12013756563) (lf 12013756563)) (node (lf 16644571321) (lf 109962706092076) (lf 16644571321) (lf 16644571321)) (node (lf 51133398278219) (lf 136355146301546) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178773) (lf 765694405930991638) (lf 3178773) (lf 3178773))) (node (node (lf 837756402579759242) (lf 10201284632) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 5570601027) (lf 112156897542198) (lf 5570601027) (lf 5570601027)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 999895880608448560) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 11678310562) (lf 1116978477548650524) (lf 11678310562) (lf 11678310562)) (node (lf 1053954476615417994) (lf 8486457142587358347328) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1076488969238724782) (lf 138003608223832) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647185) (lf 102263910252602) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 1117009263874179112) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 14227816532) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 747674509863337996) (lf 2007229) (lf 2007229))) (node (node (lf 117108525670533) (lf 83569594925080) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150619963546) (lf 954857687458938924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321693) (lf 1130511267736879112) (lf 6510321693) (lf 6510321693)) (node (lf 3293467) (lf 101165405241370) (lf 3293467) (lf 3293467))) (node (node (lf 12684861589) (lf 85765531172892) (lf 12684861589) (lf 12684861589)) (node (lf 55531042021381) (lf 136347495645238) (lf 55531042021381) (lf 55531042021381)) (node (lf 16577781927) (lf 134702523793446) (lf 16577781927) (lf 16577781927)) (node (lf 3293521) (lf 130854232637528) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221568645) (lf 85771235541020) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 837764092583575592) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 136352327729216) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 6494001586253917896712) (lf 2007219) (lf 2007219))) (node (node (lf 927837191354318986) (lf 1116998270033264704) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 35737416572945) (lf 128651317035048) (lf 35737416572945) (lf 35737416572945)) (node (lf 12544200349672429731908) (lf 14228111444) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3187075) (lf 828747003763834900) (lf 3187075) (lf 3187075))) (node (node (lf 10671562903) (lf 1053925882802389016) (lf 10671562903) (lf 10671562903)) (node (lf 69823216705591) (lf 128654404042796) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160269275294) (lf 134702523580428) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260715) (lf 936849888703545382) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 774704904525938716) (lf 12819095707) (lf 12819095707)) (node (lf 954873085387358340) (lf 128651317035062) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030211084387) (lf 138000118513706) (lf 61030211084387) (lf 61030211084387)) (node (lf 3539291) (lf 1044949469739286608) (lf 3539291) (lf 3539291)))) (node (node (node (lf 900803498022609028) (lf 136348770959400) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8633913990596238000266) (lf 6711328808) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449862223) (lf 1117002666804543560) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 1044936277747367944) (lf 8121147447) (lf 8121147447))) (node (node (lf 1712273) (lf 123154631229530) (lf 1712273) (lf 1712273)) (node (lf 3959873587) (lf 7527109346167288709164) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 1035951066443448416) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 936849887495585812) (lf 3211529) (lf 3211529))) (node (node (lf 12416393353) (lf 8265042148516679974936) (lf 12416393353) (lf 12416393353)) (node (lf 21475369008) (lf 102263037575222) (lf 21475369008) (lf 21475369008)) (node (lf 6778806307) (lf 1130517865612050452) (lf 6778806307) (lf 6778806307)) (node (lf 3522871) (lf 7674728333653995716650) (lf 3522871) (lf 3522871))) (node (node (lf 15100747921) (lf 837755299309240348) (lf 15100747921) (lf 15100747921)) (node (lf 57729259970569) (lf 8633995063081749282874) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411765419) (lf 1130534360165761072) (lf 131407411765419) (lf 131407411765419)) (lf 3424615)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 368681) (lf 918820092602056732) (lf 368681) (lf 368681)) (node (lf 58829979623499) (lf 1053944575842664506) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 1130514570298343492) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95118293049477) (lf 123154631229494) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877965025420) (lf 13422362664) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 123709085573321) (lf 123158993305676) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007675) (lf 7231790286609372577804) (lf 1007675) (lf 1007675))) (node (node (lf 1946329107) (lf 1032203) (lf 1946329107) (lf 1946329107)) (node (lf 136352328261784) (lf 918828888695078956) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232909840411) (lf 1130480481410842632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326229) (lf 101165136805910) (lf 3326229) (lf 3326229))) (node (node (lf 15944730714125) (lf 123155503644696) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 112158642372662) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780391) (lf 134702523695130) (lf 65428391780391) (lf 65428391780391)) (node (lf 3260741) (lf 104465953390654) (lf 3260741) (lf 3260741)))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 126455515504802) (lf 9150593952646429409308) (lf 126455515504802) (lf 126455515504802)) (node (lf 51132727140427) (lf 12885639232) (lf 51132727140427) (lf 51132727140427)) (node (lf 974899) (lf 1130534363923857512) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 12482723851) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 136347495645224) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 8486511196778003169364) (lf 1745107) (lf 1745107)) (node (lf 69826975227967) (lf 101164465717260) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 954846693886673028) (lf 7822194189957278826520) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107373) (lf 1053936877918961708) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 1130525561388253192) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 8191210137324945391642) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 1008892084880736284) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 123153758814262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731273498665) (lf 1130517866820010022) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391829) (lf 882809986475393086) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 1008892087766876188) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 94564040146984) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 8265060189303468556360) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 8560036922513145774088) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 112156226453515) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681310224) (lf 864785690750533676) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 117112149942421) (lf 15033172058) (lf 117112149942421) (lf 117112149942421)) (node (lf 3252619) (lf 828753600833699860) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346069) (lf 7084387477402337886232) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251522628260181950494) (lf 11543756844) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332555800657) (lf 1130525561656688652) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211569) (lf 1071957877524906022) (lf 3211569) (lf 3211569))) (node (node (lf 10671595673) (lf 864776894657511452) (lf 10671595673) (lf 10671595673)) (node (lf 1695945) (lf 7527136375461634375738) (lf 1695945) (lf 1695945)) (node (lf 59930565173291) (lf 1130534359763107882) (lf 59930565173291) (lf 59930565173291)) (lf 3293535))) (node (node (node (lf 1138699) (lf 900814492802809900) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 864793387331960872) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 136352864600136) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 8560145008904202862600) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 128652189450330) (lf 1812111379) (lf 1812111379)) (node (lf 417813) (lf 102266124582956) (lf 417813) (lf 417813)) (node (lf 66526426865689) (lf 123153758847072) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 7453367392674450538516) (lf 3326217) (lf 3326217))) (node (node (lf 50029859676187) (lf 9150485864056349065240) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953575601) (lf 105559827677238) (lf 12953575601) (lf 12953575601)) (node (lf 15772475619) (lf 1130534358286712852) (lf 15772475619) (lf 15772475619)) (node (lf 3506491) (lf 855785096081817648) (lf 3506491) (lf 3506491))) (node (node (lf 1008911880251736216) (lf 837755301054070812) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 57730333745161) (lf 954865382295502906) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 138002266783818) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441003)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 10773348923201055637508) (lf 8265096193911231774748) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 99740291179273090748661770) (lf 7822338327135587500096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361574202983892762670) (lf 1130517869235929162) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 6346382602072256233604) (lf 1138742) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 13690830888) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 112158642569292) (lf 123709085524113) (lf 123709085524113)) (node (lf 208915397443676) (lf 8191020978444014092300) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 5704458261) (lf 7822122132363240767512) (lf 5704458261) (lf 5704458261)) (node (lf 32439015923739) (lf 9150503889449974857772) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357895706) (lf 1103473177297993736) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277079) (lf 909809594007109654) (lf 3277079) (lf 3277079))) (node (node (lf 1279072873654468620) (lf 1116976278525476888) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1728707) (lf 1053958868151468086) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 1130517866014703642) (lf 16040927463) (lf 16040927463)) (node (lf 3195211) (lf 1044942878038360132) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 105562444922887) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 1116978477548732444) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132727140421) (lf 123158187999296) (lf 51132727140421) (lf 51132727140421)) (node (lf 811091) (lf 6493920521460625080328) (lf 811091) (lf 811091))) (node (node (lf 1433745) (lf 102263910547514) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 15033172008) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 1035944469373681748) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529086) (lf 909804096448970764) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 30238650343447) (lf 8486276976612030644248) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 8634085127377715462188) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451359) (lf 1103463281961631756) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211559) (lf 1071941381092212762) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 1116978477548240924) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 136347495727158) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139051561) (lf 1130531060959739942) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178841) (lf 7674755369545411149892) (lf 3178841) (lf 3178841)))) (node (node (node (lf 40134926016521) (lf 85770362912779) (lf 40134926016521) (lf 40134926016521)) (node (lf 129204227498147) (lf 11543085096) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062962225558880396) (lf 116561655005256) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859763) (lf 7010555456314998652936) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 13690830859) (lf 9731940489) (lf 9731940489)) (node (lf 105564995961004) (lf 1008900880973873196) (lf 105564995961004) (lf 105564995961004)) (node (lf 134154714382484) (lf 8456536154) (lf 134154714382484) (lf 134154714382484)) (node (lf 3326211) (lf 8560036929110215540756) (lf 3326211) (lf 3326211))) (node (node (lf 10268893333) (lf 7822284261949826400280) (lf 10268893333) (lf 10268893333)) (node (lf 105565935583406) (lf 918836583665713206) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101321425) (lf 1130488178797658132) (lf 15101321425) (lf 15101321425)) (node (lf 3391797) (lf 882796792335859750) (lf 3391797) (lf 3391797))) (node (node (lf 15100797081) (lf 1008892084880850972) (lf 15100797081) (lf 15100797081)) (node (lf 1892559) (lf 8486367067296275890234) (lf 1892559) (lf 1892559)) (node (lf 61030076604459) (lf 1130511270421233712) (lf 61030076604459) (lf 61030076604459)) (lf 3440993))) (node (node (node (lf 614411) (lf 1053936880133685292) (lf 614411) (lf 614411)) (node (lf 3288702989) (lf 1053944574500093992) (lf 3288702989) (lf 3288702989)) (node (lf 1827023) (lf 954875277900152908) (lf 1827023) (lf 1827023)) (node (lf 1693419988264484952) (lf 8781532959386884407304) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5570256915) (lf 8456454155) (lf 5570256915) (lf 5570256915)) (node (lf 34638307581975) (lf 864785693166534700) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 15435874404) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260685) (lf 909808494495481876) (lf 3260685) (lf 3260685))) (node (node (lf 85231410240267290920763402) (lf 918817895323631640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559217) (lf 1116998268757737526) (lf 12953559217) (lf 12953559217)) (node (lf 15772442787) (lf 1130500273559961622) (lf 15772442787) (lf 15772442787)) (node (lf 3277119) (lf 999900284157935664) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 8265006121918684200988) (lf 1335331) (lf 1335331)) (node (lf 13490495625) (lf 1053944574500356154) (lf 13490495625) (lf 13490495625)) (node (lf 7315742821) (lf 134705074077790) (lf 7315742821) (lf 7315742821)) (lf 3244399)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 954848891365916700) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206375243971) (lf 112163071557696) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407344877742) (lf 1130534361910591562) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7527046286980775231620) (lf 864793392365174842) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 1008922871206674472) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 13691240524) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105589) (lf 6272586616372495335436) (lf 2105589) (lf 2105589))) (node (node (lf 117108257235091) (lf 702645113209454616) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104749883086422042) (lf 954857685714108460) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869901) (lf 1130500272620437512) (lf 6241869901) (lf 6241869901)) (node (lf 3162395) (lf 7010528444612839030810) (lf 3162395) (lf 3162395))) (node (node (lf 10537361549) (lf 1053925884144992280) (lf 10537361549) (lf 10537361549)) (node (lf 46734412161093) (lf 6711623734) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911075) (lf 1130534358689366042) (lf 16040911075) (lf 16040911075)) (node (lf 3391821) (lf 1044949475108126800) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630683653) (lf 83572212662296) (lf 4630683653) (lf 4630683653)) (node (lf 7046832169) (lf 136349911810076) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939107644646129676) (lf 105561572802624) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023669) (lf 7231799291609604079624) (lf 2023669) (lf 2023669))) (node (node (lf 1695883) (lf 105559827677191) (lf 1695883) (lf 1695883)) (node (lf 26941189365801) (lf 15435874344) (lf 26941189365801) (lf 26941189365801)) (node (lf 51133264076869) (lf 116556689080404) (lf 51133264076869) (lf 51133264076869)) (node (lf 17249018049) (lf 999876089399148556) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256632912558071889926) (lf 774702707247513624) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 69823350956091) (lf 11543543852) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357932668928030) (lf 1130488178260787212) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326247) (lf 8560081975002093977638) (lf 3326247) (lf 3326247))) (node (node (lf 1302679) (lf 7084324429206577840156) (lf 1302679) (lf 1302679)) (node (lf 117111747289221) (lf 1117019159478976566) (lf 117111747289221) (lf 117111747289221)) (node (lf 16644907238) (lf 1130507971483648042) (lf 16644907238) (lf 16644907238)) (node (lf 3359067) (lf 1071964470836396100) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605864921497911300) (lf 126453166161960) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167022243) (lf 105557411676200) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376005711) (lf 109959619231816) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 855785093397463048) (lf 2007253) (lf 2007253))) (node (node (lf 1187977) (lf 1053958868151468043) (lf 1187977) (lf 1187977)) (node (lf 1466419) (lf 11543167020) (lf 1466419) (lf 1466419)) (node (lf 1826967) (lf 128651317035098) (lf 1826967) (lf 1826967)) (node (lf 3514795) (lf 7674638249566820237332) (lf 3514795) (lf 3514795))) (node (node (lf 12416393367) (lf 105563317338136) (lf 12416393367) (lf 12416393367)) (node (lf 105015844126878) (lf 1035930175722176566) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859683) (lf 134702523645972) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 8781695105466144456742) (lf 3522869) (lf 3522869))) (node (node (lf 12953297041) (lf 85770363125788) (lf 12953297041) (lf 12953297041)) (node (lf 57729796874309) (lf 864793391492759610) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288167125515646877738) (lf 138000521166896) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3424613))) (node (node (node (lf 1663115) (lf 102258474139659) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 918839882200645672) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535523156041) (lf 954875279644983372) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303956185273) (lf 8781695088973470040072) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161191059) (lf 819211) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 864785694911365164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900403601361141784) (lf 16643981412) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3244303) (lf 7010456384819777716246) (lf 3244303) (lf 3244303))) (node (node (lf 102815008792731) (lf 116558433779736) (lf 102815008792731) (lf 102815008792731)) (node (lf 17248559281) (lf 109959619084342) (lf 17248559281) (lf 17248559281)) (node (lf 7315726437) (lf 1130517865746268182) (lf 7315726437) (lf 7315726437)) (node (lf 3408193) (lf 7674728336952530599984) (lf 3408193) (lf 3408193))) (node (node (lf 3422904355) (lf 864776898818342940) (lf 3422904355) (lf 3422904355)) (node (lf 128107132035269) (lf 8634085135074296856634) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693613) (lf 1130511271360757822) (lf 7315693613) (lf 7315693613)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p32063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ec311516b88de031a8b4c47b0a8d44f6231913ca2cf071c1af516581ae44728b1c2b922c31a44311508f8572423a8afc1cb029145760618622a2b7116c3115121a08244828acc24b21b302c486c87428e8320643a05157902e19e28aac27704da350a8a9c0d700c94546348914fa082370a363c053053202c437d86c70e9a1a4c1ab8361059d45364048738a29735d46ad8d1b2293053409d514781a2033468746e990121ba28a2c691208234a2896c053046e44b28a1c051027945062eb8daca27f1a44232913da08236b23a9c0510ea544ee06a80b0a27320b43b4513781860d7a89ac691208144ce8358678a26312440f9474f8e861d3c1655033808a40ca897c691178544b6018805aa24b206c379511ba1360b2a841c0d51fe636ba7f0c63d0d2e3f8440146b9a1061ae2371c6e31056415a85cc4df1c41422e26f8d4e8d9f01dc845805309be372434981b50d9e42e2845c0c901aa03440668dc51a3644946a146cf8396137c6e4850f036a01dc029909f04d61b2c05880c901aa03440668dc51a36350c88e83fb22351b2e135807700a61a4c37e86ff0d961b3c39087970e720884007801321160d7c0bc8415017a06342158085013a350a895c07500a607f4889824b22531cdc893c81b0e8544960ae8043216943e687c8738a247014c88951219b5a34a488980d12079447e37d88190de1447603c8043012d446e88c815d00cd446634e8043008a06b2857c469215d1b6605886d90e09445e37f80b0a22b1b54165511383fa0882857c0790d2242ba888c02504d1443e1588268a21b1a4c1ab836d1ba5442e3488465221341046ec509f80f6427a883d0411b29441602d800302750b3606a846105991d3e40d874ea20701fc880c469018d43fe87d80b0a1fb202438a50fb8e2a43e640486fe8ea702c437f86cf0e2a050a166c0b10e060b3436ac6d50ea543de03980751b1543d606a80d11a5543ce6c581b11ae9425603c81a5212943c640c8710a197014486550ef80b6426605890990dc943b63fd8724a1d71a4456150e9856a423a873c69306d60d5a872c2b106bd42e684e836106ad1cd685c8734a1c7067c86850e190321cd286fc81b0e41437634e869b051d436e058872121b3206c37e50d78382435634990d385560dbc1ad50d18d26433e03d8186a19b1b1c372805aa19703cc864c0b1218f1bfc367871502794316349835ea187071c83f50c181f2052285fc7170ff61cea85ec13b00b642ee38890b990321b9285bc81b0e1142d61fd8066a16710ac20a50b18d261a44854c07d215142be2228424a04701fc81150ad8daa1cf23f6c8210fd942ae39e80b10daa1c0a84fc693213d42a61588264a14f37f4852c69321470db41ab50a183fa087a84fc10103154276164909b81621d3484cc8190df5425e34880d505921d3436386fb0162117484850958092025a849c69108c642468208e1ea11f1a4c1af81cd039642363288ffca1171a4c844c0b5016e0d7a200c0470801421e33490858d6e420e41586e3103b207434b508181be019283fc69320fb01ec0c54fd98cc63f6283dc6510c920d661ec847709c50d5e1ac80c106ad1d9e32f83b909a11b8637087668db70c6c3b4876b0dc61b6c40587630cf208d417d5079840a081c32d50778cba41d62de8680a0e71ecc33d86df8dbe2052838c5270aa541be0b98194a0db198c82b506b901a1d5e41087568dbb203c36e878106c541a615e8362a0cf1b8c3be50658cd61ae2831c6e320c31df41b2505f86ca0bf482ec77d0ec320b43b0505b8f5e20843ea50598cbe12bc09184d2a0af1a2435c47598eb20d9436e8780a04f0bc434b90270eb14156170821b05f5201e403863ca0a71cac3d8c8110f611efe3df882d0e5141463e287db0edd413e41687bea09b1b743b282fca0971cac824c8110eb1411e01280270af11b1615882608957129c25583a9002a1e2440c86c48947203c40887d68933126405c84a2a08b19ac1a182faa087137c26c810a9fff0e547ff504180fe11c41ca8428a07f055c07c8128a07b0b2c39a88190e990ca6349832f065140ee3498328a07319c4342503786661aaa81ac67307b140ce06f816100cd40c63fd8716a05f11c4816c3d90b37164c2cd865aa05702fc01550298d2e1f7c813c81110454096339847107b1408e2398428a04319c4340501f81be06fc0ae81eaa03b11ec063501b8c96195427150198cde1a1280bc45d0911405606f81bf02ba07b2809c0df03eb059c032412b82ae03e409541ef83ea02d40f74afd95fa0cbc5ee50118aae403e23684a0a01b0b6c805c0c103e140263488693181d401e2018068a00b03941bc82daa00720643d05001855a18927ffc07f08e210827fec64909c5156e2ad86aa9ff734a42878d2e9ff3138c3398ff69fdb01fc1c78fec9fef11ac1f98ff5871a0f627f5c46b1fd51006071840100d13fce0e1855708da151a7f8c46b07f60f627f7c0e30802019a7f6c44108d210827f5c3fb09413fa634b8363103e20843bf4fe78cce13d433d4fe5866e1aaa7f1c5130d2e1efc7f0c82d10393f7e40687dd90421f727eec6510c8a3f6e30386aa892f1694117448f891e125c0634fd98cf21adc7ebc80b1fab20b44154fd3821206127e8c2b7044d3f3e333867a9f9b12c4259802a9f971a3c173833d063108be10182af045d) (ReplayFast.packedGroup 6 0x45ec7035233a11a1a4c8bd835f1c0d48c62379160a45748ac91882b9241d48c63489231246548d61369174a46748ac287908d0d263804916c2b906bd45ee03986910d260c546e4807d1a120acc91682691b66386c0fb82a1046648cc8bd8e20a467013c34880d308ba42ac2c384790c4d48c623a8622a457143c0ba80730d221a4c18a920d00fa3424159826903ee48b48bd922aa45f0374147522d8d2601f434882b304d200a423a8428a457013c3488e171b5a11e4069845f054208cc3138587215548a61488622a44f1a44912c2b30c45488e05882330066488637f86e900bd487e6c38e0d01e60c540be521d9af635f490dd1fd23fd471635991c48d5f1c14058424d8a420c5434386910d26175c28891fd03ff303c126824f082e1abc0ff52199b06143c6be52179c5a143c84852159b0e11946be51c7a33e471c9085213a4260a7414f91c71c19484e8cf8dbf238e4702908d15108ca373a905d1c1241542463489090a41f1a4470390410a1e3802906d1510a1e3722905cdbf053e38322a0c6b30a814826359834ea40f053409e5205816a480e06082d8a403061c8bc8d9ea3ff175c20d51c1853a4702873d0e71bf1080637487a483ff08040ff86011fc1471e34891c6a3fb0a7418a8011002605f4209824e85f309b457842f585f20bd47f051fb8df602c28fcd1c9052e36fa8fbc69108c6441a8fac5971bc947ce348846323e3410470051efa3de0a8c1528daaa3df36e41508e0ca3db410470d51eb84d60b2a8f0c6e523c147a6359850f0a81479e2eb8bf6a11b06fc0e1908ca15742ac11051e58182188a8f1c5d71b7d47861ec83db00bd201641088050c79477e39e87d10e32050a8eec33f14b9476e0e18d9aa37f1a4c8df833d06862fea8ecc69316da30cc1a38bd2a3af013c119803300b5475618a834aa3a7030c0609160a3a31ba43a851cfa132018a8e6c3e51c09472e1f58e04a29f1a4403a8077229d472614e82931ba9471e2d28626a38b175c70d41a3805e00c46a081a31ab1470e027803507ce017289ec691227947061528dcea17b013c88287d10e7a087c00780052179441602786ed0e324412849c467212543e687c8222a37f1a4c5d4833f16b546f63fd8776a37702d406082daa373375417b8d76a36f43f439151b596e62f628d9c703049246c63e88748a35f367c18a8dce8f1b20243c651ad854e36828d5c0f922bd46a603c86910d2609f413251a7855a188a8d2d11f0161468e37e80b0a00702c424590030df546866dd83151ba9467e03e8d08a33b013c065808700ba466637486f4a3230c54124518f80ea09228c6c15302a235528abc69d0d361a44349828f051a43ae15382689a131a443498d088ed720843b550818ff61d1a7fec0e505b535863d4877b0df1355e40787808db31b643d44d0ba232454a684c203055e09a25ffc2a9044d28f633c86df8d2e2034410881e830f44bc36f818716e6464434e869b147a355c84f81bd20fe438c6aa80251a760bdc6b08d5906f2089c1578d5d1ab60a2c137918e947b464c0c383470dbe19043488651231a061c8c98b7323221b7c1a38a3d022e2ffa51ec6410d2219440ed8a3d09a604646614c0d88ee151a36fc6df213e467236fc18716e6464436f81611a2a055c6b8810d1b220c0c8c990eb0d2230345e38bc505c60bc43af8787102e09046224c0da326061c875869105ce0d1c17c8d0b05e21d7c3c3824122ad1b7e8c981870dbe35c45ff8c0d1a2a01148404c0d82a236625ffc691128e0d1c4cf46df81f206fc0a446db8dbe1eca0c3d0eb0db634248c58d931bd6061c18283792331061e3498691115604d48ce8d631ffa061c32086511c0a134c5f884c31bfe30340ee8bfe981b190432486990d221a4c27384e5181a2f8c1fa86809ffb04d43288ffca33b194407d907f1ffb07247fe51998d221a4c34e869b037a438c147820f15d9342634990eb06ae34240e3835f056a0aac852919e9a130db46c846db8d221b6c87582131765311633186788f8320843e046db8db634243438c450ec53426173866b0d0e0bf409a919920ca20bc622c8210ed645f23b4c3f909391b6e17390eb0d0e1a443b48d0b0cce1b6a3b4c2e70d22342462290eb0d0e1a4c18d8769105a1d548ce8deb1b22071c1af82b50556467e6d482311ba5467632086910ca20c0c4cf82f1021a045c8c6c4d319853426348912f1a121a1c173831b0eda20443b290eb231a08c4822519b8cce19e417d823906c5466632486510a5e138a8cbd0fd0e89418e8318768901f204440751958e0602c28c5cd93213e35ea3d7c8210f5d402617182f096e70d84348869316e6462c80451918d221a4c8c851938d221a4c605519196e62f628c7c6910d262bb45a5834715b92dce3488b73067a0d1c6224b738d222f1c19f8b72a31b45f4833c36320ce1da28c5c34316c14626127874510121ce488991878b0e18728c2ce0108ca38328c1c07b0d221a4c1338265004a030483f518183ee099a84fc1c5213d068e03d8693034545fe03d8693005e00c46a48d63034703ec0d18188a2fb0b9c1a3831aa12b036484a517b88de188a415c82d105641b2384c70910361b9a8bad17514ad45e66c585d71b2945de2538fe0a2eb43a485282311b5145ce1fe8068a2e3037c0ae80649ff73fec68a516f82ea14dc6cd516d8d22)) (q (ReplayFast.packedGroup 6 0x31a0ffd07b062a06cc1268073009e07fc22d850b09be35f470c80f302a204f438b87fb0e8e496c92c8e1f08c2490292dcd7d08b60a743498dad03fa0bdc1278b67217a183c11b8e1f081a3762285d07b03fe0c5434886930822302a0ffd07b053a06cc1268073009e02c437e86ff1036202439087430f2e1c5428581ff09be35f4079813d02a23862285d07b053a01cc0d9804f01621bfc4048715049a11dc288850b24b31a448c94511809e1444079813d02a238aa92bc2a922c1142e126847720f60a7403981b3009e02c437f88090e2a0c543488db103fa0bd4288850b24ab492c30e50b9a17235fa925c04f0b0e42ac11b823b23e9142e156850a8a23137c6c342f5836601cc17a450b88ee4234349916109be49246c382f7110107fe18a829d036601cc34386910d26144428591fd0bae07fa8d4c46d08f6389283dc691208209348d4907b08c21194920cff31c2d41ee8d482a503660934039804f01621bfc404871520f6467c6e3c4df1aea03cc09e81511b8d41ee8d4824d0b1e492c12681b3054a01cc02780b10dfe202438a907b1b63013c26f8d7301e604f40a88db0a0f701f4152804f01621bfc40487150df620643a6833b0d221a4c26f9253046e41ec8f5d1eb04cd41ee37f88090e721bec40c86e5009e00a40fb82210b0e41ec1ed9240a4a7013c8dc8ddf1aee05440a0525182960522927c0d9018d493611b82caa49701f4126908d054e492623b924781ca031a2c7c2a500e606cc6d084df0b1d46a6126917b1c3e46a422e92439fe638928d4cdcf00fa34246dc833b23de06cc03984df05ea361a8d3c6ff10121ce437d88190dca373c03e8d091b720cec8f7908d009e1a4434982a7046607e48eb8269043e052c01282f70292361a8bdc69108f645ec8c9c2b70c4545ee23d81b30b1a439c26f92271b42371c6dd8d7502a208dc8b7c2f72179439e14b82a11b492b1e23d81b300e6137c9138da10b1f0bd46ba458d88f6103634891a685eb03cc17b8752849b1a44820917b05ea38b470d824d01a2032c6f08d4f21ae381c1798dc90bae0c548c942f3854e46a2126d17b05ea38b470d8465049a381c13c8dc90bae0bcc8748db285e745ec17a8e2d00e605ac348869321ce378411b8ac70d8e45bc53b4279a11a1a4c872424da2f60bd4716846500e6013c0d982a501621bf440d87210e861e5c13c919f1b92175c18a824d049e003c0bb4279a2f60bd4716846500e606cc02782a501621bf440d87431b6609e46e485d7062a07f4127427985ea36cc8bd8e2d08ca01cc0d9804f054a02c42858511081a378411b807d054a02c437f88090e721a1c3488693223609ac13381f72156087c2c7858d05e609e47f0440d80fa1bf440d86c90df6206437882f500e6013c3488693054e46a413282691a9e09ac0fb802f0626021c206817100294906019805ea14b42946d4477780fe1dda8c4c38f1c1b036c22c477788d203a4063434da14e383217ac69120820bd2189c02f01150bd6287917b212606d40398e1f23120bd470082b5055648bc92142f58a1e0c4c6e19189052202dc8bd8e1f0a0a143484981b500e6423402786870d221a4c18a86b3181e172c2ea92410552376406880b10e021fec3bb87cd069e0d341b08def05ea48640af81f30a9214fa920d17b0a1e387c35983131b860c5484686931b5a490417b92191bde057c4aa814901f238640a98d64a4831a4c5b34313a2f6424c03981b523120a44027850f054e376406880b10df6206437280bd1a1236b411b8e1f0562380435983132462161c7fb8e0f006a017c1f28e18a46302c438187d10ffa18528c4c31322f6143c70f908d0d2646249189247248148be068922ea48f370c34983150d6622dc922c0e7018d48de1bc8deea46311ac18951e181720b6a8c4d17b0a1e387c84981b500e648c48c491e0a46303440658dd92352352a189d17b0a1e387c282850d212606d40398e1701a648c41898dc3246e380415a82ab248736b46ec923d846e1b1a189d09300e606d470b80d3009e0a4405887030fa21ff405e8e1f0d0e1a4c1588d09054e38046d68dd90d6608dc3098c130c2a446c189858f0b1a17ec7f052318a1e385c069917b1c3e424c0da8073211a1a4c91e91e11b8648c4920c35f1c01478602786910d2601f468482691b5a00a40fb82a3016208cc01986fb215620642c391e0a47b143c70b80d322f6423434991891b8648dc1af920ea46f143c918ce1f062a1acc3498c12a31302fc8bd850f1c3e424c0da8073211a013c34886931a1209a46d6802503ee0a8c058823300661bec37f881910121b9439c805b043e052c0a4835f24320bdc700517b8d22410491e917b00e6013c3488e1b246e11bc9188291055a0adc15c82b31bc236cc7038dc901a207f411b81b3248210448c4524188de013c91cc691247148c69189237a47a386c039804f0d223884069845d246e031414882ad056e0ae41598de11b66381c6e4823703fa06cc91c5223809e34246d982a1244548f691b850f036a45ec0398691208248f291fc0d10196351291ec2b3056e0ab414880c5009e370c6ec8dad01a208dc0fe86910d2618742c390ab0a6a304a910d221016148ee3d08486a473461c85552378d2248ce23c8622a45f435c6ec522b8d3a1a6c348869300fa099491780c6a2f705d491592330572) (ReplayFast.packedGroup 6 0x1a44349842f086236fc1a69041062e3802218c389010a0aa48cf81ff02d6423434980e5018e229c47c86b3235d10be1c4925701090e2e21988d087130214154908d0d260d7c1c4847721f10e26042919f08f2482c0ff8073009e1a1c348869301621bf440d8797235a36fc1a6904108ee380470383178bae49f45fb8cdf08320e241c583170d5a10bc2188fe0a35b02148cf8479241601cc02780b10e021fec3e681ff0d2649d42a091ad062a2fe28d6c4771b9143e60d981b51c0d0216846869321a602122e8d0f9016114f614d90a0810b1a44042853d08b61034939453d8a7a02142e891a7a4e2381a2e8c53d010a380c0748dab03fe01cc846804f0d0e1a4434981b50ba210348f7834d01621bf440d87210e861e5c8208e011746031c1538dbf03fa175c8ff8bf719be092c20c801107120e2c18b86ad0c0205e42968fe097471a4403e91e311dd174629e808501ef11ac70140858a7a07fc348808508b603dc206904109be4854921913f05ee2ea43078ba281ef1a4407b90931c5a11948f640f788b61032042c1b300e6013c0428477081a47bc05886ff10121c546d880850a7a11dc20691ef0a5e0bd47f990b8810b14f40ff908d0d2603dc20680851b6636bc6dc86b301d22fec47c80c7062a46b2042c1b300e6013c29e80f7081a47bc05887010ff61f340ff86910d26410404285d1062a2fdc8e28bfa8ba342342e886b19c42372407492228ba306cc0bdc1ff0a8102160d98073009e02c437e881b0f2e1d0c39081ff0d2638948d3909101d20c540fe91fd082a229c0bd8249085602140c6826b013a354a07bc1b30a7a07fc039804f0d221a4c05f80c508f247bc05886fb10321bc4372846b1c4236bc71286b317f60c546e2924104d20994017801b004a09ac8eb80870296044c0c681291acd03d65fd817b02fa10542e885d90d6214b407b80f51fc114f693191cb0a7a01cc0278477081a47bc914527790361e5a8e5d1cb24c7116c230845d081a42428e5c1b30a7a07fc039908d009e1a448e5840d23de02c437e86ff1036202439087430f2e1c542888db12082137c17a921d0b1e0394911c07d054e031a8e7c07f0849472e23b853d83fe01cc02786912446443429e8e071b5606d48208e01081a47bc1a680b10df61bf440c881b0dca1e5c93e91cb239d4436348845f08ba47b229ed22303fe4234349840d23de14f46d98db90d662fec47c83151b420a9c923453d8d22410403981b3009e02c437e881b0f2e07fc349910d07d6498c29e831517f649ec715453d8e021fec3e686fd10361e5c0d981ff00e614f48d3526380e606cc02780b10e021fec3e686fd10361c840ff801102fa0c5493c91a6a21b1a4482086fd10361e5c39086fb10321b940d981ff00e6013c349926324ee0c545fd817b02fa0634001805d0296443493dd1ff24f54436846910d1bf949de34890410dfa206c3cb81ff00e6469c9409276a21b039488652818d66338a93fc04f01621bec40c86e500be0014855522383fe01cc02786870d2202fc062845b2446381c0da904108f238048f7834d01621bec37e881910361bc439087430f2e49f4003801100260e241c5817d24fe36fc18b85d719be092c20c86ad0c0210bc7f0527f8d221a4c17982651a9209ac219808aa4fb47fc20a8dbf08660bcc6a4527b8d66386a29ec47d0d3649dc359853d09061054644915105e6115293bce1b1b92105417984331a9d488e02781ff08f2116c03981b323de02c493a87010ff61f3493b922307d606cc22d92798a82389a93ac6fd10361d0c39081b300e642448d391fd24e949de0d9845b1b6615046dc5223a4c6488a93ac6fd10361e5c39081b308b602e405f81ff00e642448d38415062a10ac216843302f638546a9818d00960262911c69120821c043fd87cd0dfa206c3cb81ff0d26488c8d38315079e2f82911c1b308b602fc0ff80730a82488c70d91ff1b91498e37d88190dca473e02780070466017a886c37903d51b1e6d082f31a8109366a482f31b7d07fe12681ff0d8e0344069927121ae4972363c6c721d2473a363d10d049a14bc931927524ee3fcc03986911b5e376c85c8237208206c470b84650d8d49de86b9275a4c6182c0ff869124ea49ce8209184a4c7498c0ff834d22c6473a91ed1630699473e12681ff24e2443693181ff221a49641a68461239e43a46ea829924e5473e88682a921ae07fc931910d24b20d34230921324e5443612681ff0d26473c1a6846124ea435c92f84df221a48f40d881751ae608dc53c523d88c201cc02780b10dfe202438a923d1b6149d68f79273849a07fc039804f2453137c6bd8e0501e606c40a890c8a39f498c348922903fe498c206869122c6473c820845d1c01473e12681ff00e6013c6d58dd5046e137c6bd8e05036205441f591cea4e33fcc701526f81b64982936cff321ae380a935c69124d301fc21452678f42122a931c4770499497e14c82a31b4907fe126908d03fe032406880cb01a6497492d831524be01e423b9261226a3fcc931526585ee175c5b0526388ee14bc34886931c2e42e46d782f7081a2d842eb8e24a4c30aa4063525f9fe6353292ecff31bb5496e7f992419a9a0bcc6e251939b9e0bcc6a941ff8d2241040ff507b8d2211848c990909c1b0f84242450b80fe1a44214838f084a1a6c15487771c1a))) (q (q (ReplayFast.packedGroup 6 0x9e48848da1046e2ac4555860d22a21b3c87980b10d96446a13cd08d062e000a04fc2791b8902768478003a14a05ec04281ff00e6013c34891ad0006467c8fc80b10dfa206c39087430f2e027c218858f1c060d348208e011746175c8ff84190022004c215817904960634135826f1a92037404e458f862a3362218c09f02f646b4039804f214a0214001919f23f202c438087fb0f9a1bfc40487151b7e373c0ff84310a8210ba04fc17b235a01cc02790a5010a000c8cf91f901621bf440d87430e42163c6d8809f1c0536c60ff8073238d163e8cf8dc5013f11bc92c400382f646b485281ff00e6013c34890c523de02c437d86fd0dfe206440d88090dca1d3439087970e72027c0018e031b560d3482082371c02444c8ff8587070a3fdc6ff400383fe47bc3488693062a2fdc89a8003228236e2001c17b235a01cc0ff831502fa000c075869317f6423402782372226016c848814b0292487a04fc17b235a01cc02790c523de02c437d88190dca429404281ff211a1a4404f8e0301ee36ac6df9041245608dc70080b70b1e3fdc6ff8035239a017a2c7c0b10dfa206c3cb864f0c92161c2d490ab07f242ca04fc17b235a01cc02790c523de02c438087fb0f9a1bfc404871503fe027c6dc8db12391027e0bd91ad00e6013c86291ef01621bec40c874d214a07fc11b92130b1e01f49058587013e2ac4848c6910d2618345fb833f059d027e852823700e6013c05886fb10321b94848809f1fee017c70a83e51c55163e862817b010a07fc84682bb1b9e47142c7842f0d6623e492252139b8a3894905858711a1482e03e80b10df620643a686910d2642ac0fb91bf04ce09ac16451e783ee099c135911aa39315046d950c582f646b404280730d2211e486291c92416479c6d5520b80e6013c05886fd10361d0c39090a503fe471e18a817d001e461e1368248a18b11e486292271b7d4316862817b235a11e48528297244e45446d0918707b601cc02780b10dfa206c3cb8479010a07fc34886230c3a02dc92590b3893a004c85951ad836649c487c518188561272862d0a502f61a443498daf1b8a380c150807d056609940d9826b248542960bd808503fe42343488ddb214a43146f390e91b4a144423591091b76175c1198aaaa21b198c8995109856248aa862d0a5067605ec0428ddb0c1611bc91e50a5810a07fc039804f1baa06cc9098de7054a02c437e86ff0e02206c40487fb0e421d0c3cb87150f9a1444852919f243636ea852cdd51bce06cc0ff8da5245215046f0417b83fe1a44349817b08b6118422e910d212241ec8b1904109be38046d6917b1afa336e18a8bf985ee2d6a288c691221105ee0ff817b21d2144455688ef846e4292288c085238e05ec853908d0d2614448728dba8a231a448208dd903fe336a0bdd1c703fe01cc027869302f6467c90591ad036602c437f88090e2a14449408bf9085e0c542184511a38e05ec8cf81ff235a05ac477417b9af6471c8f7817b03fe01cc02786910d2614441a68dab235a234411b807d0b0e446c855826b230114468e391ef00e6013c05886ff10121c5437d88190e9a05ec0ff86930a224a046718bf9067e0b3c11b8db11b651446288807d238e47bc039804f01621bec40c86e502f642446dc8237013e017c1f58e2a813f01cc02780b10dfa206c3cb872103fe00b40038003005e10540bc92431aa610ac0c6826b013d14468e391ef00e6013c05886ff10121c5437e881b0f2e1d0c390869103fe41048628db10a22163c26f82f5243946b6348834d1b7e41048d6524380e6013c0ff8237237e4272862d1c703fe05ac217928111df46bc862417b810a471c0ff8073009e37546f388ef03660a9403e8d090162369437f88090e2a48a40bd8de0a453137c929417b836601cc02782a501621c043fd87cd02f5471e8468693245a471c90ac47924b1471e8e38d7b836606c46bd51c7a42611e404280730d22471c6d59227052a479c6df51c7a4260a5c8e3921308f21a4430e86230566461c2cb83ed1b99484e04280730d2237540d98479244e49646dd8da521ce479e0fe9254a38f0c54862518780e61a446d08237230e49fa8d6ce0119b7175c66d50c583fe33663498bf891df1a4c8d08bf891a31a446718cdb0c1a3362356cdd523c6379a285d1ef24be429a18bc0c5218902160ff908d0d2202148cf82a9062e116c46891c722c21ab41a684650a1603a406388f90c1e23ba356d09303fe423434986ad085d142e2858e1691a3116c230845d24b2424218bc31711a206cc86b926d21f1234604282a9211a1a4c1af8317010a0aa48cf81ff00e6423402791c522c2484c05886ff10121c546e388d1235a472a6e3ce03069a03a43bb8dc7018d46b634991aca397373c6df8dc50d6603a447c80c6a38b11dc23c91c5239603dc21791e38d260c543598bfaa39711e42358e24a38b11ac6e251ad862a2fec45386b3018e03a47124317862e06cc0d890d71af743e41c4c4df1af50c5e18b8085211a0aa486243178712021415481ff00e642340278691242602c437f88090e2a0c5c92c88d1069a381c82092491b8f2e8c70048d18552467c0ff908d0d2610bc21886ad862a229c9244431809e371a217c6910d2637247169041062a479c70d431780e6013c1c480850552484c05886fd10361e5c8cf81ff0d0e) (ReplayFast.packedGroup 6 0x13c2c38425046e317c889807503fa1cf492587d10dda1c6418b8d7d05ee050a18bc09f08ba3fcc18b4425813e46e46bb8d5d23ea053411d90bc82f7027c23c843100f6427c846840d0d26062c07d91610566439c027817b1b4a36840d18d731ab236cc03a8d67029a44f42cb80b11b6e1bec12190cc82f7027c23c843100f6427c846840d0d26062c07d9161056603ac873817b046e317c6b38d091afa10946b24d678d221872684c1fd00ea013c2c3924b2226118c39e8d831ad21f4417b814d220905ee04f8dd9237235dc0bd80770ea5317e6ad84251ae910c687380031b1a36546c480d1046e10c426f8d711b3206dc17b8151217910c600192271b1607f403b8d8d01a21a4404e8d9b23ee4952214cdad1afa359411b842585ee053485e440da11a438c91f4317881a36bc6bf8d671bb60534896409f8006061c34886b1062e0d3404f85d723e1027e18b809f054e36fa18bc6b1211a1a6c348831718be467c15484311a122f8423e807f084a10a48c4926098bf1a4482086b123de0c5c0018187211a013c3498c5f00f6427c868818b0862063401380eb01f60a9c5fc8dc70bae36b46be8d6503fa0bdc018814d1c3204fc388871710321fec383873b023a089426185870b16383c1ec83f51c39371e84f8dc31aea06dc6d84bf9809e361c6b78dcf1b7206dc17b8031029a07f45fc8e2b0e221c5c40c87fb0e0e1cec08e82252142130c2c3823b1c2a0f641fa8e2e9b631a4c03d908d031603ec075909f0006061c027807708ca175c6d08d5b1aea053417b813b0e2e1fec38080b10196438c6a14c5f800642346cf8d8917c201f415392491b3608cc3598aca97c3000c900431797c2317c06286b1233e342434980bf211a0c5a684c003030e42346cb8d9f0eee45e262fc00317c2317c04e80c5017e1ac484686910d2647bc66c909f0316009407580fb04d241040ff846b081933662358d9698bf031405f8003030e4234348869308da46a42398d971c2e062c2eb802504d237125f0c0bf0d62000c846869308ee027462f919f23820c5c5f04c5f800611dc04e86b123de034c06280bf211a1a443498be1213e062c01280eb01f609a482081ff88b6000c0c3804f03fe01d405886ff10121c545fc85d71b5a35f43638d6497f3013c6c38d6f0d8e36e20ffc45b018a02fc027805503fe36846ba807705ee02c487d914a97c3034c22d80c5017e000c0c3804f0d221a4c6cf904122f23654179826500ee34fc13580b1006610cc88f808a91df06dc6c38d7d0d9f175c6ba46c785ee4522358c691055a48ca356c69b00f601e403f8d3f08aa0e2c6ca450b85423682218c07b248d1036001908d0196034c6a690e31b2d0c5e0c58279804a2ffa126c46f0819027e001908d0d221a4c6c98dbf00f6027a0ffc003211a1a443498d951b86027e888818a813b06dc0dd8d83213e366a001d08d0d2207fc00180c901a2034c04e809f247e376c03c90af245e03dc85390e91b4a11ac8848dbb0bae2aac02b823b04f2317207bc2b922d5027e86b809d8006034c06881ff013a093404f925d0d5a378204fc1ff0006027404f80d3211a0c5c15480f71b8d027e1268315211a07fc00180d10196034c04e809f01920c5c34988a708d6498218bc24d03fe000c06880cb01a6027404f8691062e35241a68dab215e38042eb8aab049a02741a681ff0006034406580d3013e35248578e010bae1a4402b823b18ba0fe47054317849a09140ff800301a2032c069809d013e0c5c8f18ff3085d0c5e34981ff049a0c5404e8db914e607fc00180d10196034c04e809f0d26015c11d8be107f238ba126c1ff0006034406580d3013a027c126923f24ba37546f38dbb00f2378468486b31b4a2ac400180d103fe015c11d827918bd093684681ff0006034406580d3013a027c92d824d062e467c1548dc908d6472a18bc00301961b1c069925b013a464c84681ff01a2027c06483170d621acc47c80c7054e2ac400181ff00ae08ec62f83f91b990c5e0ff800301a2032c069809d08d6027e34886931bb6380c7129241062a2fdc2eb8430813b000c06980d1019207fc8468693013e11bc206809d247e375403c8315018e0adc6d28a73000603440ff869300ae08ec5f0827987f2379204fc00301a6032c06880c9211a376c6a682ad00f2021623c80c6800707fc84680850006116c057809f0d9e429c87483170a1644fc8849211046e09e2367c09f0006116c8b1417b9bb2118c6f0409f800607fc3488693013e05ec849850b0d9e0c545fb8bfb0c1e163a367c00302f61a44939417b800605ec15b869122b505ee001817b0d9e47cc8d346cf91de3fcc5fc869303fe027c18a86cf1b6608dc5394bf980061b3c89e8237013e0c5434981ff14e52e8e1378aea91df027c001845b02f607fc34886931c06496418a8daf2082385c2318bf921711b3e042817b1bb6000c28884631fe63782365d1bf23b1027e001809f2126142c2c784651fe61a448f6458f9fe638b2285c00302f61a4471284650863410470b4317a216379a04fc003013e36fc8a8846322f6372204fc45b244d02766ed8dbb056648aa001c08503fe4294001809d214e43a4285809f11de09e602780550d221a4c5398ab11556183412385d72241027e0428003013a43a428590a7214a05ec0ff807302d642340278691013e)) (q (ReplayFast.packedGroup 6 0x9a400d8003110234941a680e1018e4924477920f11a1220603987970d26020c348807d054e099413582f3036622ac44288b68d8f1a6c22a86c7119a220420988d091032204897860d179523366dc82f711992e26070801b22e523be07083d100d123367129193242e10cc5c148b7800610a469448ab81d2224e23580c6910b020c03e86930d220a9c134801b01c2031c1e780688853000c69a84651a32014c21448818d222e845dd840f171121f6074846d018d1e5e04184790d220a9c3114717819e1d4a363c69b08aa1a4c90c8d7f1a7a16362198be519120d1c5c14429800634646958d0f054200e421980cf07174694045408381060e2c6bd920087170e2c6c9858d01390e2e2c690f8810743dc00184290716480436380831a4a37ac07083790e2b059c0f5870da2320192041c1a30d221a4c18a80831b5a35f470f805303fa03cc17b8b6716c218348ef82248107068c18a870d01c2020c34886930e2e36e42eb8b730e2a36a238bc3150d221a4c17b83171af22dcc38ac37917b110be209842f0d96478c1bc8dfc8827143c90c82f71b65020e18a86910d2621f44408b5b16c2104418b85d7082603cc6dc81fd05ea050c38b87150ff6202436887470e4600541248177005a020c135818d012e354a388c9cd06862782386c0030d221a4c68c8d1324ca34d2363c38b240210a40d18dbf1b8636846ba8dcf05ee119435882f51fe611dc2a380031a36038434d8dc5019e350c02186c708a21bfe1fb80688d8f010c03c80e10132077468546b19b924834356c6b317510e2e21480030d360ab4126838b030e364c6ca8d151b1235c46cb80e105ee11e406380790d621ab21c5c24d055a10a434d86910d8e11e431385970716492403c83d308aa1bfc70092711c163524702843307d2233237fc6910d260c5444088b7114e22ac4508343081e48dc44f438b849a0ab434d86cf01c2031c03c84550dfe38049078e030716352237fc6910d260c5444088a71156228490c840f05ee36b2367c0030d2634646898d251ff6336a363c24d055a000c34d86911a3636fc6e18da11aea038417b8479018e01e4449888d0d6311542078884885310a435892010b1e14460ae85108d0f175c605458f80061a443498d251a5234d418a85d717ee137c7fd4511829200648b840f58f2e1d0c390850f00061a1c3498d191a4a07f418a91fd01ea093a214c1a321ee000c68d8dc31b42014c3588dcf08ca057421880b10852000c68d815d01c21a648b8806d22320fec2ae901488631c043fd87cd0862137c6e444319b86373c23284311b1510a67f984291b89142e0ac8064886347a46df4429819e350c212c04322a5068e0d1829d053636aa0d1c50b1b7d05ee6f7850f1bf102a615682da813f092400781fd02fa36b42878db280071a44820809f211a1a44349817b00f6062c012910f02f64234054809f0006061c0d181ff21c643748aa9174881b1fec38641a3a11e027a0bdc09f211a1a4c872809f211a1a4c9168be08153435c04fc691015247c400180a91b261a4c03d908d031600940c3809f1b56467c6df85d71fa20d3209ec47b24b1027e03b80030152462c6c9869300f642340c580fb1ac60534868818d013e10348bf8dd5225a1b9c40d86f3027a06e4703927121c635242198088827b027c0548dd50006462c6c9869300f642340c580fb1ac60534206912d0dca206438880eb009e04f2054c6912082000c0c380a902f6467c5f0909f11de02a40bd919f17c21a4c03d908d031603ec075809f081a427c8e0804f034635f46b28dc3029a01d421280b108b641ec8498e171fe6386a212c04f218d068e054817b233e2f84349807b211a062c07d80eb013e103484f91c1009e01dc0d1858f0161068e0018187233e0c5c02786ff10121c540d185d70849068e37f88090e2a013c218417b8152027c001908d0d361a4c8f786cf00f6427c868818b01f605ec0db809d1afa11dc2a38ff321c607746bf84551a7a3604219918d12e905ee04f80a923de1b3c349807b211a062c07d840d213e05ec214851082f702a48f7809f0d9e01ec84f840d0d2642340c5802501d603ec0bd8bf90346163e231846508ba163c71241a3a30601dc349807b211a062c07d80eb081a427c02780b10df61bfc40c88090dca1c543638c5f034635cc6ac814d047a016a62fc077009e02c437d88190e9a09ac92646c7809e35dc6ae86c71b492fe6349807b211a062c07d80eb004e43440c6909f1b622fe2367c0031b3e2f846c68d951b1201dc23286cf036e027439cc4df1ae11b3e11b80d100fa000c02786910d2602c437d86ff10322024372874d0e721b3c6b882f723ce087a367c23701a201f434886930d9e00948f546cfa3ae42349284431a40e35ba212d2071ab50c5e3678d8683ff37646dd85d71bcd05ee3488693018a09a40ff40a988f2496423c809f00064234349843100f6427c868818b031a03ec8b082b302f602a40db81bb013a35dc6aa8d750062438c7f98d811a7a42e48c6826f07d646720bdc09f08f210c403d909f211a1034349818b01f6458415980eb21ce013c0bd84251b4235cc6ac8dad00ea053409e87110e2e20643fd86e50e020c5c058442588f21a44212861c8e7b2924523833f14b5109623c908d02f6027c218807b213e1034349818b01f6458415980eb21ce) (ReplayFast.packedGroup 6 0xd847f981c3000634d46f38db91c4a037c22e80d508fe10bc6a9826b04da44746e781e30816151a04fc0f50106000c04f8d291c3e386c35982f3082637ba04fc09f00060be417a8d2f1bf2104e06f807d0d221a4c0b3843100c90be607a809f05f214d46e483150bae2dcc2094535813e0bd217cc2f51c59027e07a808321ce06cc03980030d3a1a641b08381013e34a46d68dd91c36014c84982310b1e23bc6a542f39bb21a7434d86931b860a1c18a82f8813f1a64041869d070203d4001809f0a6a163468c8db30a1e1acc47a88ef05e5163629a82c300a60bcc47780031ff634bc359823115610bce23282c300fa439c0d980730d3a1a6c348869305e602dc2c6816704cf0a3c133801b00c9163e13b80cd213916360018ffb1a5e451c05887010ff61f342a0453585860d8487381b300e6000c69a8e2d02ce424c23f84251aa511fe0668277085d0b0e03e80030d221a4c68f80df02ce0b0c218c01b0086455c13342c38006019468f409f8d32020c34e838101ea000c23f8535058610c468c8da11b661c0c363809f23c50b0e041869d01ea1a6c05a81bf03a20b0c3568287223910c604180f508fe14d423284310b1a23bc356458d88ca10c406c807901ea020c15d86910d26031c367858f062a175c2c6809f17ed1b3e0018d1b08d61632218c053010611fc07a90e7036601cc16186c71a86033421880b08a6b1a7434d86931b9e46bc716850f050e09b4575447f8006347c6d28dbb114e1632217cdb900a608c484e44138d221a4c5e9888517b1102e029807d0d221a4c06291a904ca09ac118909685e701f434e869b0d221a4c147826481eb0bcc34880f505664572179c69b0d3a020c34880f500fa0acc3498265051e036404240f58d2203d406191e48587020c16186c7114e10ba161c69d0d360a2c6dd8da11b9235d428782f722aa2b5207ac08321ce06cc039800301ea34a46d68dc300a607f418a82c30086404c6f742c582ce37ba161cdc31bb2000c694869d0d361a4c1458d4b04de0334575824915e21d0c40d86fd016214d470d8ff31c2e1154573847f08762b941fb8e0e81eb020c1798ff3119a229c36380f50086234404fc043114e0c540738ff321ce06cc039869d0d361a4c2878db300a6027c40d86fd0e6e1dcc16180b10816104c16282c721420d0c1438af088270c540738ff303661a443498bd923aa103c2098bcf02ba44c4033440b81ce1a7434c838102ce42d2161cff31c4e190434886930ca210442058be707f611348198e1109aa35a42618bf0813f01cc3908743116e027a07acff30106439c0d98073000634643678ffb1a5e014c0fe86b108c603d40af881b0dfa02c418a81b300e61a4c0a480eb02fa1c943fd874704920b0c53946c7862a020c87381b300e61a7434d86910d260a2c363826f019a2bac4368aed0a1e10446d980b103fa46ca563c0030d263fec5d18d0e914f0c540738ff300061a7434d86930ca2347c6f0850f0d62229c0b3828715d609cc6a28043013642540338fef0ece35746eb8ddf09862faa466cff321ce06cc0018d1b1b7636846e4805308c6143c35888cd11df010c80948cd8006346c0b38ff31b92039c0398d43019a02c438087fb0f9a23340f685490a71233688c90128e931c0405842f58a1e1b2a179c08305e60bd46d083150e92010c8098da88e9336946d08daf0d3a1a6c349828b08aa3504219826f15cd1c0e4778db285eb020c17990e7036601cc029858d08f6151c17a8043119a0c540fe8ba104d62b1c12490130e921f443818df3177b117489d4ba1808601e406f869b223a026c0ee845107ee019a563d0131ba523368738dbb1b8a035446642f58a5e439c34e869b0d221a4c1458455158e0c5417a8ddb1a9a09bc5768aeb1713103c57342f588ba2e246a280d505ea422c69e4b89862a1a4c219827315cd2b1e8738dbb1a86371406688cd88ba2b1a2c6c05321ce06cc217858d062a07f44778e2108ba2332477c42f0086143c468d0130d61233606f80731bc2035405886fd10361c843a18249116f09ac88e9095031a35a4440c0ef02ed16360218dc90a1e1ac40b39152885f1a7434d86930516115421783150d8e16346ed8e2104de143c57546c78d3a1a6c14586931a8a353c287915515d51ac634e869907021b2a2c6c69308662b9c5f2826f0a1e3782217c6931a8637246e2850f0b190bce87381b300e6000c68c8d2b1a36347c02980d508ba0c540fe80b10dfa206c3a1918681071924328808305e6476c297834d837e138a179c2f3000634946f5816706f20c12179c083018202ec001864f0c921a44349888105e634a46d68e1f069a35f417b842f1b8609a45c485a91c3a162c5de442f8d260c545b142f38106070c17944298bae46d2179c649069a220404181af018202ec32786910d2610bc12282f304ca09a4135802908521ab45c485a91fe11ab60018d191a2634d47fd8d2f05ee1ab2214c0730c9e19242148b890b521b1a217c6b1062a10bc45b46b19b9e36846ba82f70d6122de348869316c22d6c442c5d7242d22068e980828f2f1a443498b6116b6103c5ab434d837e020e001869b0d221a4c041807d05e60a9c134801b0f2e0d346c98d951a2a36246cf8d3f01c2031c92488ab171223bc66c8d9b08aa367421986b30b1632621a6c7970d26020c348807d054e)))) (q (q (q (ReplayFast.packedGroup 6 0x6fc28842f38d820ccc7ed42d584d64252166c0df058b01140b08064849b01cc0be824f03ff420439241f58fa21de20d1d0d70105062e3bd879c81630114285409d90321c7a041c0b11bde020c0588dea8107020c05881bd02d6061c04e919f0d2601ec0c58025044e0adc179409d810605ac324909f0162061c34c809d0d3a0e040de90e30d36194416282cd08aa3fcc27140b1813a020c03d80030d2606f40c58019202634a46928077037a43440ce818d21c6427c0018d1f1a26451c6878d11052e01440db80370346021c379881b0dfa2ef40588d2b08c63fcc69741a3800609ac13791831a3505ee146813d81b60b6a04ec09d0106427c324865117fe00940ff907e813b020c03d8693037a062c012809d0d221a4c875409d8d26020c03d81bd031600640728003034602740bd8d24813b1a4c03d81bd031603ac00c90d101ca438c0b58187213e07d4124806900ca052c0ed82c5013a0fec09e869b08aa0b546e18e1f1afa385c6a58075036e04ec23080cf21fd0276349807b031603ac0b58187213e1a6c156824d018e115422d847b013a0b346e18d7d1c2e352c03a8716859b0b3436542c5858a35e2124c0031a4507d6072837903ea1b2c001869b1a3234a46898d1b05ee103c2eb82491a6a093422a42f39b7a175c6fe42d58d960c5c207824905ee36842eb8db8859b103c12442c585ee36a2124c42f16d107fe0e484e2827b01440298d728107020c8cf813d242a480209ec13d1bd604f404181ff1baa000c69280df233e36fc700869d0d36059c0328287008a010c88c804704da358c6a482491bfd07fe0018d2501be467c34e869b059a0a34021817b80ca059c6f5413d858a020c09e81ff05aa05ec1798dfc82f70adc365916d02f50b5606f86410c921a640b3806d00ca44640f781eb061e070c34084050ab907fe09e80df010607fc34e86990702059c0368065003619043248699061641d4115413d858a0c540ff8083233e000c34e869b0d26347c17a82d5027a29cc5e982c1050e2baa09ec003027a3fea16ac0831fa2006c16a42f5800634a417a8d3485ab467c16a80d900f2000c68f869d0d361a4c15b828704da025c57581d1203a3fea16ac0031a3e34a434e869b0d221a4c1458d0f158e09bc7f98aed15d611545c442c58106467c0ff8dbd0006346c06f8dc31b761a7434d816700ca0a1c02280432232011c6ad8d4322aa3704124c457031e10d44e041ff8106467c34e869b01ca0b140ff8249059a0a34021806502ce37f416a82f3885237ba16ac083233e092434e869b059a0a3402180e500ca0aa4116806900f207541e89260859b0394161c2a905b1092607282a904920b6a0ffc0e50106467c0018d1b0586010c0ff42c38106467c07282a90d3a1a6c1618083233e0de46de42c5a42a020a161c28d05a9099e0df80c68493000c1bc8d2283ff01940b38dbc81eb02c438087fb0f9a14e204fd0d9049d020e041809f1b2a03d40ff92011b22000c2098d1483ff36347f98d970006345406f8d8900a601dc6c990e703fe09245de81b71ae20574386901e84933fcc6cb80d508ba070c0018d150df620643d08d9102ce099a0ffc1c308f6151c6c68ff31b2e035422e80031a2a037c02980771b260d840f1823103fe06dc39c41ff8006345484e858f04d6447469f40f5813e365403b80831b26362487380f51b2236340018d150d3a1a6c34984131b160a1c118826d0e7903d66c9809d1b1a014c6cd91f70006345434e869906c20e04118858f11de34fa04fc08300e6027c7008dab1baa07fc8c280f524e203541248deb00063494118829500a6446c13684131b7d07fe6d58dd501ea49c423d807303fe09260d8838883ff08c40fc80d508ba0a54029923881eb36ac703850f1bd637540018d250462104c6ea869d0d3636fc143826d149d027e0398083000606cc87380f5013e070c7f981ff1a5236b46ec8e1f1c2e014c23080d501621bec40c874d0f420924162826781be07ac0f991190a92099a124cdd906c20b320ffc0f50106027c7f981c321ce06cc03981ff08160b0c12486b105e62dcc6d48df3081e014c06a8bbd0df620643d090170a923032179c69317b631241a38b748493020c07a809f03863fcc0ff824908160b0c23290e7036601cc001869305f20bcc68c90831b5e037c0b381eb03e644642a4806707b6122c3d4877b0e0a2ef4456833f12190bce03981b30106439c07a809f1fe607fc0e1824908ca102c16182f905e6000c34984df1a260bdc5b1833f17950be620982f885870b0c6e9442f8f2e0cfc5c7440b810603d404f8ff303fe09242058dbd08531a4434983150851102e7f981c304920bd4179c0df0e29092687381b300e6379c6dc8e2500a6117406a80b10dfa206c3908743049237f400184131a69099e03383db091509260018d3501be06cc0398dcf235e07f4124826b04de354c88e9095031a22046b741ff8d323fcc87381b300e61a741b0838105e611940ff82c305f2059c212816701be01f434e869b0d221a4c13342f98006346487a805301621bec40c874d059b08c416741ff80e606cc87386990d3a0e04179869b0d2607fc14382cd1b420c541368aee859b3fcc17a816708ca0d840d98073084a014c8aa82cd1a9a08c42c742f580061a443498d1b062a1a1a0ffc6910d2607fc8d08c0a85e7) (ReplayFast.packedGroup 6 0x366635f86aa826703ec0c1412d826600640964d9785620d721e5c39507b10f061e0801d079536563bd87029b2714c428d85529b2317dc6aa4d8d8c72161231bc7af0fba161431b84c6887f14a41d2843e863b0cfc18e4d8b8d8215726c4c2e106860bf26c3c6fd0ef2177a6c1c4af09a5360612c83289aff0cec1924d7d8a62145a3e1c7c31af71ec4264431f8c760c7a6bcc6630cf535de158835a9aeb203433d4d719ae20bc26b9c12709a9353e2938d4e9ae318bc33d4d6f865e1aaa6a2c51d1a8935a66ab83649acf048c2694199823206626b2c7790df9358e12c85ec9abb1b7c33b4d5b84b20c8a6acc2e3063d355603b80751a91354e36f867a9a9f01cc03881969a9b1f0c407867a9a93158c2ef4d45894e14626a0c2b10642459a69fc07708ca1e5269ec079249d34d602580989a67473c934838f08b134be69981b11a5d34ce6998eff03723cba699c1b7036606ec7814be581ce2f92697c1b503663c52694cd291cae0a9472e4d2d806a034412183e700bd34ae2b785ea9a530a6414b8e709a4f3cac775818f1d61349602180989a47181c22b4d1f808e401a09dc1b705ee04ea68dc0fb037a06740c147eb819e00ec21d808a8e9f09b43a745a3853607f418a82f70fd50e262bb83888b3f167c2d1865a9a330aac1ae439787320e5c32d409f80ea0a7418a809e8e6b1cd41104d1585560dac6844d1386fe0ddc3554d1188d60f62687c4af09a12f9e0d28be69a17465c12747eb8fd6093a684c0e905b5336e1fa83d899b3118475c437386e61aaa64cc02f07c210ec62fc05d18174664044415b81f2056c0944bf98c0617c2428c5f110a12fde0e582ab06d60d52416c29b03fa01d40299195236220b25f3c15703d50dbe1b782ab1ff92f962ab81f097c30c5414e809d0e822f84007824e97c30c540d9817697b30d4c063487d8556073443e4b89839a2e225dec6250c4615bc2f84ba3895e1d9a07bc1cb01ed2e8614a858b0c212e2615c901c96e70b8c18c4ae588760222563c6e514e743c44124a4fa28640c4368449b88d6126a486c029078923d61f5806291df0a542c588d1a07a0882466c795247522de15c8624915b130c08e48a7881a1b42442c163060922060d880f30fd121b60fe8741105b093c188835490531ba402f482788f23fd23f5c7eb0e8920960d880f322850a2615c8084850b0a2435482849047180c355482186220d841aa481f871a0f1240dc38d078d2066302828a902343f48a1480986da0c12403c0e703d91d3e14981fb0e9e092a1c9c6970f0a0d921c8c3930722196a401c1b50f29200633f83068fff0ae41ae47fd8dca1fee87891428fe31cec81881428fd7453429e47e9a1fa050a3f3c0f302850e2e038838a8d73014c85545d180a61742255c6890d7112a625484aa8fc3409427147df872a40ba3edc07523211f660698e0c8fa701dc8ff454188ce15023e8c07123391f363448fd88f8b197481c47bd81ca4032189c07106251eee14d912a8f731a3c8be47b38d12419202fc04f00bd016e027805a80c3013c030405d809e0172031c04f00c5177e34585de8bbb1a2c2ee45db8d16176a28bc68d0a2d144e346851282ef01cc0bb421f80a6087a045c0710115092e03a824a82f301cc0bc417d80e605f2043c071010d105e03b8416844b014c112422180a60882111c0530445050e0288142827f014409f414180a2050209dc0510275105603b8414883301dc20c408980e20222127c075049d106e03b841a8d6b1a2435a43198d1e0c6228cc68d0a3114563468514863f1a3c18f431d8d1e0c7218dc68f06351ade34486b68d771a2435d47ad8cba40823d5c811100d1ea640887e68f2720443c9476590221d923cfc8110fbd1c0641087008f3b20843cf46cd90121b323cbc8090f711cce40487328e1720243854795903247ea3c3c8190f291e163c387848ee31e1c3b8475f8f0e1d7a397c7870e5d1c763c3871c8f231f6c3ec478b8fb61f123bdc7db0f651cb63ed872c8ef320043f8477390021fa23a3c8010fc118f6416863c895b1dec25647438ef61ffa39ec77b0fd51ce63bd87d28e4b1dec3de47218ef61ea238fc77b0f211c5e3e887fc8daf1fec36b47158ff61f32386c7fb0f751b2640d86c88e0b206c3c5469790521a5a381c8270d2d1c0640f86968dfb209434b46fb90461a5a31ec8030c7912b63d684ac8daf1eac25640158dae0052369c6d300291b4636880148d9b1b3400a46c98d920052379c31503660a741a5453d80a614f2367c66f20ed1b1603e86c48d97197480c46c781c63faa358c0e72021108603f8420813701e404d442380fe108a213c07f084d17b634885ec84d301f4134426180fa0982131c07d04c5099603e8264864b1a4c19246818cba1a02269c65f09a517c634885f0813301e404c409780f2025a26bc65f09ad134632f84d089ab197c26a45ef8d2217ba2f9c6910be517ae34885ea8d0b197434246838cba1a0a195c69306550c9e349832686471a4c19146ad80f63f4a0c2c07b0309060e03d8182831301ec0c441a38812068a001c00322891a1e0018d2c8b1f000c695458d800634a229ac0031a4d14460018d1e8a17000c68d447f80063442218c0031a1d10be0018d328853010c8b84413837e057c0a4440b837e055c86043898aea00aa18bc0d122590be6303828685eb)) (q (ReplayFast.packedGroup 6 0x147425384c69ed307e47b45091821a360a400c0ed22850df61be88008787360c1e1505f846e0a5482f5021836e40820d4c1a90d5520460768810a11f01d40fe86c8a11b00dc0c7811ca11709dc04550878a720dee39c871a86e70dec1b950838db21222840c2471f9541ee36d867ca0d719e483582f0a0eb07f435c50658536448a82fc1b722dd41364158c44a07b45341104f6984623da281cd1331161163691a850a8347068c2c6484b8a3a212a81bc62f05e140be4068e5b8eae22c2727ce5b1c9d40962b08584a0430a848b746b58cc61ad280ec607012a116280cc3db0b85405e0d890caa0231d64804500d806a0174803c3ab1ff71c143734ff58a3612aa10ed1d70dca08743ca4fef8e0a0ea23f8c7f104493fae1b18fdb8f0a20d272dc2311cb53f663ab82f09dc73b8c71b823b1d990d7e1af90089faf01947e9c01b044d3da614a86b89ec706c40d9905e9ec30cbc1924f2f83f20a8c110482990521e92795c04301ae019a792d02b07b13c7e23c83d89e2b111c781c38f08413bfe83c82269dd30cc43554ec98a1e05f2763c1bb054a48223f3c1b10fcd3af602881b923293ae600d81289d6b0a6c1124143836e050a758c0d700d13a86125874b0e861842247c48f0ab939c67388919022e2862738c113023225ea721c2290042031a3dfc80d0fba16120cbc7bf032d38be349832d0d55387e2fe8e1e9c5b1b0481b4e2b808a01aa713c3a31c43158c2c248478c5a18bc4234e1f874216cc2c24e1d838236ea70cc6630ced3636824879f1b1a0bc2708c6a1083a1152706c02b1f9a134c090811f03d5349e28d85310a250a2e19b8607012a0a2a488c34306c92406480821310c923ce79c8f450bae3d3a473c21b1e99239635f87ac8e6b1cd402f48cb80fe01e401180170c06232a46dc77b098d236630586b69197115c22a8491078d22f6178875f102e19ea45cc2e102260bc2458c2e105e1227623292308f9b0d1c3e6488d90ca16d4480483d80f2007c00b807b107921ee274884b894e132241ec12f035920e641c8113023220f241cc839022e212a423c4c9106f0bc41afc75f0f690c0605e80bb10f60c0441b888d06be211a42ac02f00b5211e00f80bb0292057c70788550816211a446c837060221ec458801f0176052405e835502be223244cc2db05092236446885500f623cc0b98f24911b02ec0598e150d7a07c241bc8b1106e0c04458888d0d7e2262446c0bb003e052444683011215226644c8347122122361818e1491071bf43a38584906f20dc44e833f11052146145884d817a02cc16d48498d1e1c02423c07900f63832180c0bb10f622c405e840b06022134423835f0176007c4468d830292239c03c884903d22364427ceed031e3aca424c07b1e5a07a446c48479162223409a88c711790c0605d801f0816360c43d88b1017a01ec42783550602211c4418173113a0cfc2098f248603007c05d81490296236c1808837867a3872180c135109205cc290866705ce01fc03c806f00fa01ec693831b1d923c7c750876d0ede00dc3b2878b118e0c0445c8837203e0a6c25384eb1c86145446580cb00ba118c29b90989093199c173868f00fe01f44258849094e147419e82fd0ec61dac40287011f96157c2fa85cf10a1236e33382e7026a236c424833d1c41236e00f84131c21213e05d801f029207a4427488fa09a20c2427c01f0816360c43d88b1026a01e403d8413109e236c4478e0a91b7007c09a8d830826213c46d866705ce05cc09a8e1f003e104c6c183471c22139c472484f908e213c42584e71c4e0cec70c4e278cce0b9c7104e258dc20bf246dc07b109e236c0b981191d8d388617e867b0dc31b8440b4e1f863641343b64e1d868e232a70dc4a108a923e6298851491cf0d1c47c48c5805e01748cc831290f722c400f80bb029204d4462887a91b3236427388e6918b076c4624e1780f201ec3548e16911f2224273888e918b225c46388c49c3301f403d8f271ec60c547c748c78cce0b9c19e905e90f7007c05d814902be22c405e8e190d460cdc19a835500f201f470a8899118e21ec19e8f6104e63aaa70cc07900f6385e20581ac9c2b19c43414d7b9af61bea6cacd95098d384603c807b1c15383e33886bf0d0538367928eab031e3b92705cee91e4e063c7574e078d1217ec306908684130824105865a9c0b196c105903a9c0701d4149919499b70e3466d4e0180ee118c3ca4dff84863d3229fc54d0a7d060e0e38321030537f633486b69bf303940e080c69be703946f7c1c3018d37ae15382d89bcf11ac24e4de59ed20a9c7c0482b9056202a6f0cfdf0cf1377e33386769bb710cc2168e8e9bb31b7c7e74dd79d2a05447404dd58be6180c2104dd38d7a19c46e7c3050d05373607380d91d25336666c8ebd08ca3ad26e4c5d70e9d371e287841499b3117466c4dc58b4a08a26e1c1b101e605da043d199010d3706069845d1b5522b601f88ac9b7f006c00c82ec9b7b175c3094dbb80fa0ac40634db9a0823ffc6dbc6030bd91c261f284c300ba1c2408e4db38aae151a6d8c10720f936be0e0835c9b5b1dfc1b24dab80a243226d2c0b9016e188a6d0c29303f609b412543cb88e20f2a6bbc1c7064235da362c3210d89367e2ee833b048a0c8a16ec62b0d690b5e16e80b705ad367682487809b370d1c7e78fd720ad) (ReplayFast.packedGroup 6 0x2f41ae923ca48301ec0109210a47f199c3328bc0a47b0c94193807d246948ee03d807d064d48e605980bb03e548de0c09210a46b0ba4175802aa46701ec03c81ac9b8301dc6e04cdd8d1a1a2c66e5231871e108a917c663117948b65d184a0a45704348fc5105a20a14526fec5690c1a367c6fe522989ea13c482c896aa2bf129431d915e9fd73fac35b5227894a13428afd15f09a9487e0b5851899bf1a243468cdea3b31a348ec4ca58a46146c65250bd8d2600ac17490bc884f0e3c2134bc78cc6199c5e3521d99f617fc5a351f9a3f218a431a88bca437149428d8c82a433149c0ca52178a4a146c6405215842a084c5284c31974e30c41a18ce494b308541098a58a42702441df8458a42340ec19282b104c5483e6ec8bb8a41b0b8445e520b9756146c5cf455189061542904cc8b0a3e332a7ecc67b09aa20340868fd8a40f195c191520189a20e6c6f04fdf9fbe19da8ffc213148947f602683c4a3f7043445851f99aa6448637d862f224147de1078ab2a3eb19cc85e51c98bee47228f9c39b021a13522a5c34322e2152c8f8c3651fb61eca4fbd1f10a4a149c50749f193e2306c29689f693e3149429389f0935f14b44d751f1991614b451547ef821a134a3d4c7ef0f5216426bfd06d02d635fa8f7ccab0a3e31fa8f6c5f90bee31da8f5cb1b0a362c72650c2152389285e650851b0a42285a650cca10a4e285236ec6dd0cf137862fb8de11c41236e2ff87008fc7236c3f14a49842a084c5244a218a5628828f4c51d0a5232028f3d0291c41479608b84c8a3c708545a551df89ca0e8c2634a218a3a148c5104ee98d263ba28edc51d0a5232228ecc4a71b2935d617088051ae9475e1d28636a3ab139c87f51d3822e451a8e6c4e71755472e06c8096a39317ec57b4cef8a5633ba8e3c18506ba0c9a8e2c20f15413f5e0708fd6a383084c52d51bf8a46275a834c33b20d11c7606081ea82ab1ed438e81549c4f16cc713519d8cca46728dcc6fd0ef246d2677cc7519dd46be2fb91aea36b15a430685daa36711d40634b13a36617fc2fe8b12a3672cf43008c90a35f17ec2fc8b0e98eb139c506c119228d282e5068c751416149450b4c758a4e14b463a4a0d8a52148c2958a0ca35b0d0c1c951a9857a0a1a8d3c4e7228f211c8a351a586861d628d0c5f90bee322a8cfc5f90bee325281cc6650b6240e28cec5ad0cf1465e2fe909ea3270e542135191837a0704193518d8ce6196a8c5cd8711fd35be3498d6ea313402417882e116b9461e03f8fcd09a2134c1c78121005546168c18c6109ee262a8c1c4f109ea25a28bfc0c306b945f631690569ae70efc6b9517b866636628bcc7ef0f3e38828b8c343225545b61538268a2cf00940138269018a49a289ec0c1018644f28b1c0e300d145860b58d58a2bf043417844938926031a8aec11705e1456e32e86bd0d55455e15e83669a9317dc6a451558cd60d0c35b5153839e031a8a8c62b0ced44368869008a29711d4159913d84d200a49344d4d8cc6139c6a6913ca247448c4185149838a04040c251478cf6441e40687570f5e441a8a2c0e709411d663ac88b0a2831a2488e513f901a19f281bc7010df6203482490370cf1247e08c8117123d44f62538d26a27700ac17584b7896e196a89ac6371019233606a88cca2670b4c1474d998cba3662251c4a30cf920ae415867aa26312442ae512f87761162896c75f05e140be8178fcea25735a47e75123901e3112890d04905e1447e0de80c6a23b1c044068c44940f13942738a06a2330a9c16d5113901a19da888c203055e09a2887c0fb0261442e0de81f0a21317dc51a4d878d1617dc6c351078992441631d82f09b0f158c6c350ff8d12198c6a946df8dbe19f287dc68b1aa5366e3358d9a813f06cc04f509f8b5a427a473c5b111cd43e606a82ce8a7f117c29f48ef847223ba855c60521554236077908ca11700e4845508f80a6423a7ebc2a91fad21ee28e887a9d9306d47644e278bee389a572c0cf15c943de0748de69bf30aac6fc4d7d8a3635f264cc0cf19311f6e14e87da8fa711943e94541837615023e8c02f0fa143d6102822a882b117420a50af839242ba879c1c9030943ae15690048587038416150e986861eca3ffc1cd0ffd2f960e18be4a1cf03848b9431381960c4a859c0730d2201dc88341898d2606240138691219e030c93481c70105193e0e490b28b2b165432750e38d7a3852758c0431d6143661818e0e9aab355447f8605042a21e286bc07300ea35626aacd551209359615980c690c7083c4314d558d1617d447f8d651aa94346154822c9bab37542f650cd839a151a75ac1fd1d69326e8658cfb0bfa326a865c5f90bee324a427c84f1e59432607082da940b315408c8a04810f00bc04350c7a17e0502862c1f90542087a692c0d71a4904ce0e48132a183033c230838aa0df148483750bd8cb60e4485cc573005510561c2842d082942d62cb8f1e810f032c043805aa167042483e4be7837e03645f350af88e6151a4e3c10122bd26c63018575083e17aa30fc61f041e084c4e3461f934a08544d8461d8c3a031430f50ab84b20a1a327c64b0c86193c32a9079055208a2801c29701aa400a853c0470806019a852c1ed1c5a07aa850c5fd0b09427e33285610f7e19e2399c6f50e66085a84cc19f0131425e0cf8184a127))) (q (q (ReplayFast.packedGroup 6 0x25848d6894a8bbb0b740f1864d0d7a1774341483f84222a62244cd6109111de641f87789083078c16e47799a0e2d346628cdd16920cc4670851d094e365437e8d0d07461de46cf8c6f07a6341241fc2dd03c61ade16e90e30bbb077418245d99fb61ada2e9c66f0d7a41da1d3c65924f50b761d382dd19d5159e257856485bb0e9c16e8ab916790b761d391770ace196416e85250ba613d493e905909a2460c1dc89728ba70b7428d856705be19648bb83a70bb2485c90588eb1ae6199c2e945d990e60b722e9c5dd24690b762b3865922ee0e9c16e905911f213d48c18d8309a220fc09383b524690b762b3921d05be45dc1d3893105ba139c65d42dd8d16241c49b8531094e198c345867b1a9a203440587ed100a3f542ec85d305b9159e1d3856710ea48748bb868b074e12bc82c884111f30e9c8bb88f90cc6487487d4875874e49f48bb868b074e0cc4498887509ce13c458f8c550bf61c0437e882f0ef237f41e98cb690eb1a2c483899d0bf62c7c43a8ad8933b14c4331868b066224dc25391d8926f37645ca49078d162cac2fd8906926332fc27388f8920f37645cf48f98d162d042fd920e90eb129c6a685cd1ae921ce1d3927c9083159427a89448bbb0edc7ec45678a36334a2b2c2e124c90e9e90a893705d60ba432c85dd12620e9c2b284d309a2048c0938567245213d41da88412469159e483899d005613cc1da8c6a8acb24c42b2851b1c2d15964989177243a085493a8e04874f24c48bb83a709ce4a0a1d3d17712622f1c0c6831123fe337c10a8b2f169621d44398b2115ba129c2988d750cf615942b3880d10161ebc3e08fd52126132447c906d074e04448e051ff8a464a0a8e0c1b324a524c649b82eb05d20b7c32c917723fe416449884f109ea134c2688127042a20ec93c892c9263416410a91c10a3614949478931161a198c9318ba3160547068e086630cf620543c88b310a62154a8ffd17723fe139c94251ffa2ee085490891ff0bee4952932d26509a549e61da802aa4db147c6465265821a409a931c5b309ee37848f988bca17319cc32d85718ae242e249bc93724292a7e1098a9e953b0e6c9134939876e135249bd177153a13d42738937042a49b449c4937a2ee2a7427384f50bee084c10a92790f620cc49208693125e197c2578d8309a2049c1cd909f23ea24da92cd059127d48ae1098a549aff416449c4a9d9afe2a7428d868d22ee085490e8e059bb22b726bfca9d22ee38146bf51d9965a19ea702c5f70a3643fa6bfd1d90bee2a7428d91772456360a652c4a7165b203440587c11faa35fc28a482b8cc620aa54ece1706622a7432f84af243a41648bb87b1251e085456a89311fce203440587ed1faa37f459686731c0a05fc0a48c0c953b45dc54e84e724b12a768bb91d9153a329459785ff21fd2a768bb91d90bee084c54e852321fd49661098a9ca46f16d456551d9a2ee337c8bc91e30bee44fc9475179842a2c9a8bbd1770bba29623d5c2e10cd61eaa5a4c5ff0bee2d228bbc5dd19fd44fe27385230e0247642c0913ea2430354243511ba2f244827f0c0d50532446a55ac5ad0b6a2ad2774c2e10a3a45da6bac6671ae936362ff85f7164131461d283a318a1264e1d283a3189d17762ee8ceb0bba48523d8c331004a48da2eed28721b236343d88bb313260b842ee8cd1106e32e23d8cd8d250e436435f865d1dd2177493e87b08bbb1afc32e8e2f0bba18223d8c68b0df61ec47f08cbb24b226527f0cb9f130a498c6514d8da50e1afc32e8cdf25023f847748d8d194a177490d4d8da1b219c435f86fb0f62385c93292831a1e1a046c1839b0b5604346c65265a4b24992941c21516413f867f0851b25053f862b185f721b21afc198928b103a1bec82787b1251a14c494284a724b223e40b58fe112914a36824928d042a2b54498915d85c24572946c21516353f86380882f0cd61ecc7f0833b25194a3e10a8b329dd317d47744e17842a2cba2eec65d1dd219c45d184af1a1e35cc3408d83076e170409090bd0176385c60642dd85ba1772946c2df06494a2e3388d0f0d020e6c2d591e6a50f337c90e92871a0230ec66985310a361c0441790e917694a1e90e8cdf25024a0c9438a48a51308545a352878a62146c10a8701105e43a456f5285842a2c8a941c21516614a0610a8b4ea43b48742fd85f7167d484629191eaa243158c2ee44aba24212aa5a1c60d168538163498e052421479e34591e6994f148c653527d8a46146c651527b9ae60edc91a5279a0b2293293ac68d0d162cba939c68d0d1633426cec3650b233674178449384361642246c48d09252ae61078ab8a4e30e6c687526da0b22c82932c2151271498e08b9256a35f037c0364b13a35e2c4a606cc0d09c5497e2798c58a4bb120c62b487b809606b241bc117106e21ea6cbd03b1b2e0c926d7d03b056236ba653c51b194d496e2398422a4b3045c43d525785c2409a8e9c62d1aa5381e27791d29b3f381c30685691b3d49563458dd8a0e7199c8399092a4a705dc87686d0a49f0e7c849524da49a18042fc8b20a49b31ec2fd8b0a99bf1a2c66f48f9894e23e2631cc6312dd492e27384eb09de259a631c4e909da318a924c2e10cce0bea70dc40b1ff12646160836292df26444b784e5130102fe03c807f016602fc70d5245a46a0c8a921c07b0176) (ReplayFast.packedGroup 6 0x1bbc39086ed0daa003423090f7224247e41a08439086e0e4a5ebc07d05663dba111c2a104452dc66208bd7068e2dc2803c035070a10d480392a18196017a833cfcb067a419a94fd29f1ef208c47a6529f847e08d479d529d8742428294dc0e70ab94a662958700a52b007403445afa52616bc5645293a5264a5455d52978426083c56c52958b5a2afa949c5b10b6a33da2d7ccff0b5e3412399c5b719fd00e601c82770e66422a93dc03324f54a461218062a51f00cc02e528d846e41da945c02502514a1e2da89b4a5072ae4094527d81e605e2130c20904c147462398f0285934744164527b847a016a93cc6eb0e1a13ea93ac02f00b948c6234923086370b9c18d5265a0122bba255c68909553a7e03a80731d3d426e14c909b21ed168e7468e811d063a142d18e86872300a40138390a4c70a4c167525f8e3e1be292cc3370c0a456a92ac0e3080a1284758849908d2115a39ec203055e089a2ddc58b1e5e1cfc39e85baa4a70ab48f0900085ff014402982fea4870adc1165241823214ac8a3522988ba121a910c6bd0f592cee204860b048a17ba592c473084124be910893309ce24ba49ecb25167613a449e522189ea13bc58e47c98a7205e486f87c8a41f1a443018d98a4173f342685051a0a21452447c66b111e1eca900c25d04a20b72880c1bd00f6039c88051ff870a010436851f9809e48828fad079045547c62ce8cdaa3df06e44004c5f80fa0abc063426587ca10d462f420b84ca098410585eaa3bb0404879470980621c221b4c37106d21aaa8edc0dd08d2111404c91d9803a10828bad1750efd4706068805ea34f1bac02e43ab8f1a0eaa8cfc56f1ac5460e29191a69cb7396c4175177868647c27edd0e91fb62c028a9c33d22a50c9619883248bcf10242f544238bce108a8bac76b22a5457e08c88b0a2a70b8c18d514b85ce0bea814d029214144ce34782e30c79448e3ab868f05c6457c31e50fb85ce0cf417d4d5b865e356a87ccd6304b2481a6b1c6051ac543de14c90f89443025469145db8bee176a50bca21142d430e2f3914a9c4317dc71050ab865e42aa845c0cd211542c61fc90f69aff1a246bf4c0f8d12303a5e6c69317990876029821c913b01dc44e486d853621b2854c3e1006a017283bc73b0dd6016c0028220a02f01cc80b42d385a60b4406350538a3e1bea7ecc04500cd3df608c90089edf039c8b54f53a0de3ba682590089ad335a433c4eab8a42129c08a84c920a641ba737c2ad1be516462c88b009cab467c6834e178a621eca702c08d22653766023806a9b9f32d416c4d9f8c9a3032440c8810e45312e198924292830cfc4a04b4b837a41f2288cb4b1895142e01581812479021e732808704663d22218c5110a1610c26c4c26d06c5303e347868b181d35fe346868f17f512de33984b69ac301ec03e903a9a9b0d0c19f8acc99bb0cfc18d458d8a22163404145558a46155265ac2a7055a17b2635c2470631318e7b782771d55142e858917504de142a572c03b15c907160e28101029131567ac8e79046e3e0a5eec2b104d1163634890a90b192f662eb824a979b00a4012907d2186030c5e3d26b01052cbe82b87b3165d14363b588050a1a0c6a5dfc2b50451189e15c862696a311dc1ec4b4d8cd636225a5cc15067a2f32580c33f06c92a263318e251af129ee5808b4c94db29b453d833d1511297e5a891dd14bd2c1e5a58b0696cb3df473782371ea52d461a1834714dd2d3e5a7896509ea314a5a7c4ef09ce259a5a6cbdd068e2dda4b7cc6312de497c65a4b4b847a08c47244b49860e3e925a3ce671ef208dc7a64b4394c614c45324b3d9f9a00ac09084d29667025422a40879cca021c7574b2f8cd22efa595c33f06312c5e19e8954960f3cec1198e5487230bb41c84b0597a20d1c5b54b0186860cfc5b24ab981fa03fc32d49a383b2454a4b0c9611e7608ec72a499d867e2d8a4a5c4831295258611c82431c91252e1cf84e51f7524b689186b4920f0d445ec48eb8c0a1a447164877a3b647ba1d3c2dd03c60e9a437c6631bc212fc8a046b784262a921d3c3a705ba1adc4378767042a23ac43b8b0509ee35fa43bc663120e21da475cb0909ee496243bc4af240121be35b921d042a2d1c3458563164621bc3318b311dd22b7a437cae11666199c774486b8b6a295a420c84109d613bc4964841960213dc49746b78d6e296241dc3a323cd1ec617784ca8bbb19cc2d443a7908217743d888eb0cb213442698123042a0e9c589894a874f0b7c32c83b9074e21ac41d886f10ee199c931494b821a47e410a8b310a3e2c52498c6630cce2f2a3b3c3b909221d9c26b84b112621a840d28458926f170c7d249318aba06948118452920f16cc58345df848a177a41fc277010d1ec648385dd1a0e1ec482c830920823e6441f840f19c11ec6683865f06621a4c49892410f62360c2579059024e134418491f50c3a08547d38b4316a124c6198865909a235cc1db92432469241e2ee82dd0d7a23ac32c864d1ace373a475c5dd11d623e60ce8d828bbf10242ef48eb85ba0cc40e98d96907f20fc58b45db8ac6176a43ac5b30b6a2a3a2eec5dd243a337c9428215169e198c598851d1aa521ce344868b19851de61a183628e0716d454345dd8ef2177416e81e305ba33745a48cc519c2147425387030ef6132408b81dd1346)) (q (ReplayFast.packedGroup 6 0x3bc2690cd211dea10d47494d21887610b4748482981a620a46904d8f8e26449c3ed48c581962312098c049026136163d19277082d351e1c792b69a4310b49144cc5854608ec93f4cbd81a60fac245820100b9328632e83071bf5314e14f8dbc968f2d1c7a682331ccd2d1e11a82411c91258619481c70645250e4b08b46928325044a14beb95ae08545d547c3894e1f0c289498f9dc6263c71e82371dad263e4c782391c692cb60718fd8954f2e6c5fa833d18592a7e727823f048208d47234a71808e01a2517c0e100d9242e257918c911b22344854a078a52354a4c5c1192551242e485898b017602cc2d587ad0d7e07c435f867124721a0434286a302c648ca501c07900fa1a84351828c931f08ec1218ecc931716ac910890a92d3181c7f2459185c61642496c5811d1d244e03e807b11bb0cb419348938796344422a485b8d1617e429687008fcb38846f087e50c5e44b241ccfdf1c411ffe2d98e268c8b0cbc13e82ab2076071c06345d98bb2148428e89e28bb327942958bea8b6f486c9368ccc8b2b096419790ab091f0a3406d809885cb0cfc2ec8b00821f0b9408782f0870308bc2ca85ec869b0cfc8ba8b008593466418941e5883a17aa006c34d0b6e04340f2800d05922a7c0b442c987020b24006865d12d10c061b687fe85930d340b3830103ca052c2db865d1a6236146f1803101a21912006c34d0b6e0b240b384ad1a6200c42db834d03ca197400682c90602052c6c2848f1c46034c322c05d0dca43c48f38e0906da0c1a247c63f0c8a138c23b9144870319741bc830686030794006834d0b6e18fc32283db09c611dc164816711ba34c41f591451c450bbe93085a8859319742e18dfa83cb0d342db815f1bf623741a6815f02ba3484018814b03ca37c4069805d0dd61c3416484c309f6153426f8df685930d340af85b7140507961a682ef03b616dc0af8dfb001a0794261883907fe37b20f2c34d05de07940af815d1a4200c40a583011126123c14883610d4e1a7c13582d10702374415a80d11b4e017411b82c885df0c041a6815f02ba34842db8dfb05de216c46e892d1be2034c4898a02925b0d340af85b71bf607640068893018a0fe42504913831a0d340af815d1a4200c40a5870900ba004407786e71b1e1c140cf83ad1a8e08543e848dd8cba406242dc34d02be16dc2618a0285df0d340af815d1a4200c42db81bf001a052c0f880c901b2039c6a38df107d6017437390b705de130c662883885df0d340af814b211a45246c7400d869a052c2db865d0a9200340af815d1bf634840188a0309860f9427d870d0dd60174069898b1be1003631f864509c614bc23b834d03ce075c0f485b7001a197432f8913091e191c353865f10b6084c46e8c25197e031c826833b067e0bbc5f7485b8c8e1a9c32f885b15022aa4063904d06760cfc53882ef84a20c8a006c63f0c8a138c1a681dd03d216dc25d84c102320bbc30f898f125a0034622492d9472084c4dc400d902e1e14406852f0d4e1a24331904d125a4504402833b0b8e15f451989f9001a2c044f34a039bf6331425649b7a42a47dc59a498f823219749578213136d123e4c7865f091e29324c7c65f1941262e1fc85c292a749e402e48398cba197c08c8a07145e13ac50144ad8cba170a247c213163d0d3625685b712a613bc27a88390d4e1a944c5842501be01b44c78aa7069a123c0f580c5165a0b4c1474b2d8226187a553c0df00da19740f1830f153f0ff46fd498f8cbe2a7c656498b895a054c32e830b1a4125a61e985be92a7045c32f865d12272a9c1098cbc895b12b432e89a0895b197c4bf84eb12da139c4c78119095a254c109891292a716dc261865d03c60c3c66244ad8b6e191c353865f1ce225ec26184bb098213ac27389691316266462284ad0a5e41344c28b2d12a60cfc0f18958895b1a7c959855c802b0e1c2568014891f1a7c24780c69407314c08c8a02a56f111c1e452b5889a34d2959c3f307f2384a958d12501114abe32e8119146d479e0db88009ad315844414cc59bf60fd46f64caf81a642a2633c343156931862fb91e6956b199c6b44893869a224a545c04710350d3631f864503860d32247c543091d25f665784f512f9263627384ef1319281608b8a1c90730434353865f246620e2180c6470d4e358418045b7998a16dc50284eb09ce13bc55a8a8b12552ad6662811913692a2e0ee8a8b15660f4c55a4a058b6e197456445b7940a16d42db8c6118cd4ab61e985ae98cf19746374a05998a197450284eb19fd281632e8a0518c2319a502ccc509ce13bc5028c6187a64ab2502c65f12d231840ee8a04a55b19742d74cc58cbe4ab465d865d0cbe16d466252ad8cbe2a9284dc0d521354aae2ee8f9187a6170a336c6050ade17b2249c66d09253c467a68f1105ee3e428d4c33d1f960d8c12291a8a55314ac813514b8d1e3fa231bc63722253cfe12a8328921b006c4864e6f81be07b223dc47b1cdd1b861a386670b623cfc3708c449e7f086c8a54e4f9c9e08cc11e8f3e8b1b1a7434d82870b194a9e068824324c54a9602780d105261d22951d27b047a0b2235ac5310d6943de5e3838f010541ce2578d8309a201340ad4f6f89ce41ca713ce2709d63f7a620cd83086f01342684341868e0b9c18c400d84b20c9c191810721e5001e00380d300be) (q (ReplayFast.packedGroup 6 0x361422d8ded1d0a014c3a490ed04223a3407580251d22106c13483111d92178a20dce9108b601cc6c280530d5e062c88b86e90b8a106c28785e388ee3a5a20dc45b004e006420d8419070a10ac74783c507b60fdc1fa8e311d32202411d80628423084423c8211020a040c69d8d370b3e189410845418bc63742108c01f0282084406481d5018e098e2358e9284233a6c0808e83036637b4742805300e6361410890750e921c540808e830366009c00f814109be3a5c74a86b30a8214fc2878e931d2234442468ffe842319cc2c38e9b02023a0c0d9833b1bda3a1402981050206361401380251a7634dc32d856f04c63a1c19581fd062a404c3ed824f0bae3a4483a8ed72046084474b86b3180d41d6081810108ce410c74b501380e6361489391a308ca4104748426384d23d8413145a78b42169c32d4d859b0a0a446f6c025044d361674282a11d1a0a54744801f1bf23a1415184791d35178e23a85e324d120260a588091d1532f61ed854d08be1c8477a420184023bd24e3c1b9036a06ec7408e831d1a32f40a589c6997b00d4636c54d08be32f262ec04f0a9a117c0ea87950f421f646f6873f88563ffa29bcd3b1a6e29ec74b82071d2a153474d82031d0e00a400d853707b247c41ed8e8f1b721b66230847d1d2234846f685d7070a361229bce9b1d0e0a7c03a81d5017211c41e78e910be6175c29b80691c6114de2a68461009e0fac6368c5d091614dc36c45338b160a8c11d82210e7e1c843a185328eef11842328e930eee3a427efc461054a445a7ecc0531d0e01d437287951faf3a2c7e9ce8d036e37c47404e3d846e47026f6c1d508fa3a44690845d0909370e156916a97b30a7c5ec4c53a1a23a12111c2f7218e088a5d0c3eb1d2923be8548e8e83ab034c13a414184ea314c5d088ef03aa3a1417b81af0282075474280c10e3242b46e1823720ea3a226e1c1d51d0a0bdc8624c5383823a3253ac23b05461cd2523c20904d126a6220849c9347034413a492d85320b3a491c0d124f509d60fb8e3083ab07dc71888ef03a908162ce822883ab030411381c11d1a06f4741892d0186030405d8d39040a080c743832b062a248c0eb89a303aa29d44d48a6f0a4e066c397872d0d2e1e0c13a8a4722ae0a12496c1f712592e860df8e80925b38c405a80c1047a3a2416d8e311d1608f41bc8e8891df06fc6eb47f98e7a01d47434289911a031c6dd8291056a0aac7438e851d1207f4144822101a21cfc3a18ba10bae23bc7484533854608ec22d847708d611c430a8e971d263a441f680d31c7a14cc24547cf81ca3a222ddc0e504cd07de2dd8ded1d3207dc7458167047e3f5c74441f785ea37b474c85bb01be07dc74b81c3111a11dc9308e8918be48520fbce81125a1fe42c385bb1fa63a3474d86b3036e037c74a81f70f9e14fc74983fb252a3fc20fbc5bb045e3a1c4968e9b08ce3f4c74686b30e2e07dc2388c531d2107de2dd81f7045524b62dd847903ee3f423fcce9b08ce16ec7e98e8d0d660a9474081b71d2a3f643fc846b1b863a4a3fcc4670b763f4c74686b3054a37b474c888d01be498462f86150ff21c5429f8e93080224b485b4fd98b76030406181f7044d16ee7428ded1d32037c7ef8e9b1fb201b403283db008e08d449685ba9fbf3a146f68e9920263a2411c8fdf242b3a1c142826d14ad404e15680df20320b6a7e9ce8b056a3f4c8094ded87fa37b28fbc3db07ce0f641c68e8e9fbf11e406f807d1c3a0acc74680c704ce0a840de8e811d060bdc3f38719215a07e410f82311d1643ac7444ded81be3f7a144c88d0b160a2474d47f19d36118406a8587052203141e98ded1d0201440db80091d0a0abc2d08e871c061c5c308c6110bae36e47484009836e014417b8009222e1d4c8a6800f04490026004800b0fe137b61ea8deca36f07f417b8225217e1f9a8ccce9b018a119474883d5208215bc6ea518d852609b4165516f83f60a6c1198220a25b05247404821852609b49518821231d1e9e3d38610a1cb0c840e690e48787011c1e1473181c2031a161c075053a445a10bc15f1d1507de01080df0406006c03483fd1d320fdc49690b724c23a3c0208e8703ee0b0c13582170e621d040e081bd1d1a1f6c74142c38406006c06f806907fa3a641fb892d058642de7438e89050a09b411f8a52a0eb3ff480cc3791d153f96069805e9fbf01b47ecc1671d153bd606a848a9d430a7c7504ef1870a3a3c771c3f714e13b5e03a90749d573a1c727cd771d05331622092308e6b162c39a8cc491df11c46dd8e8703fa09b447747a78e2e1e9a723c4df1d2d1cd6000800b0e6938f603b845d24fd389e7408dd722dd38267408df79d1637c6209815f02023a0c0d988091d1937b6152846107b2137c2c38e971d2a1acc0dd8dc38c2a14fc38a87f8969f1f9c8db8dc292f30fd485a496f92de2d3c92584f709e225e26a6cc2d17be30cc75589fe978313bc27a8cac96e330d42738c24962f2dc4604833d17812bfe5dc8c3f067a301a578caf116de0d1c5ea4af186860cfc5ae4ae396e20d0c19f8b5e959f2bc45678ae3068e2bfa578cd4d15c20cf45784a7b89b2137483c494d92822c5c4b1494192822532288ca7b0a2130ae7e78bb892c30cbc4b0493d985604644fe492f925e24f26edc91f13053746270865a828f051c0b44dbd9bb6) (ReplayFast.packedGroup 6 0x7c012814101d602dc0c58e99048608ec74492611d09062e2ce85971d0a3a6c17b823708c23a347448d151d2503ae0a082271d0a08ec11b8e991d12165c3bb8e9a815b062c05380ad0002161c0828e811b0a03ac0319143206241dc742859d0835062e05681051d0203ac3fe413f9d1a36ec7434001820a3a040758027027e0f640c58e9307f638c46eb8001015a029c8a190bb069d0006013813f07b2062c74983fb1c620fcc7478035020a375c1fc8e9907b63a04075801f028207d474b81b92286000481880c901a21bac0638e8900c20aa411d8e8483eb062c749813f02760414740801f028207d4744887d01d23a3493082f71d0907d6013813f07b2062c74983fb1c620fe474c81051d02007c0a089a3048600040db8e8d1b9a2e241448e9a8317009c09f83d907b604147408d85003e11f40ea81f51d2e07dc7188dd7031602b40db81b11d1a3a0c6fc8e8921ca3a1c10883f51d1e42a43778721090e10ac7ff8d20842338c474a81d507b634e474c929104861bb437786d50e424a9c165848b090e18042a783928317009c09f810503ee38c46eb81d507b20f6c74080eb2286000481884610dd63a6c0c590a900c63a14747823b12f23a620fac1d5020a3a040dc845f04ea0006013813f07b20f6c0828e811b0a03ac0fa91431b5640c400091a683eb04146eb413f820a3a046c280eb08b611dc238846b1d2e3a4474981b900ee07546d581f71bae38c209dc1051d023614075813b08b611dc238846b1d2e3a4474981b900ee07543a9413b803207d41088e930276458c718413b82763a244d1802703ea0f642c381051b0a3a546eb813f20621bac9468e850b3a3a641f7929082770844749802703ea0f6400f8141027603a44558dc324464662108c02703ea0f642c381051b0a075474a81f71c6209e409f8dd707d63a2438c9031042242b43758e8500ba001411242799d2a04146c2813f0e3240c46eb90ad07d61bac2a0834b1d0907d608283db03ea40c437581f71c6209e474282111d12268c1a78e931bae15064d190a925223a3c208d1f11d310d3e1fc83f31bae3a648e18e8e83170094230818a842300940a0813b0552084213cc1f71c6207d481886eb0e3242b41ed8d85069609e474480a7027509e61ed81051b0a09e411d8e9907f20fd46eb88ef1d2509e613c805e869708dc71e8279800a087a0fac1f71c6204fe0828e8101d6375c09f413b820a3a040288d8501d6009c0fa82ad05520aac1538e9b1d0a3a3474381b700ea1fa488b81d51d2609e41fc8e990b163ad485683fb0e3238c46eb813a84f30f642c38143217e3ad20fac01f0282491a04fc09f1d1207d413c8e8484231ddc6e28e9a83eb041474081b700ea01446c282f703ea116c23b84790e923a5c74d91bd1d8d07d60828e8105ee07f404f8e89036e01d40288d8501d6007c0a087e90e8a1dd488b824f069e183c74d82ad248d062e7e88e9a813f027c7418109020e34ec69b818b1d0a169c2a0418b820a3a040db8d8501d607f417b87e90e8a1dd48c7834b058214f439d90310285027e0828e8106760914028802702d6084474281fd03163a4482085c50b46027c11b823903ea38c474c83fd2169062e07581051d0206dc0c5817d1b0a01d41088e8505ee07f43a987e70822342a108cd85020a3a040db8051048a05ac1088e030e2e00947e88e9b0a82161c2d086108a8300941154211804a3f440face9b08ce119474b8e911b72195c821418b820a3a040db824500ea01446c280270e4643b4374874908b6062c74281f5056e3a6c2308e9304220f647fb8ff107f23a3c7188d2d1d31084615b919883eb116c00f80250282031c11485a51d3611846e6418b8e4e07d48d88723229a07f417b87db043e0b0437941059b0a03ac0138d3b1a6e040408181051d0601cc0c582110b363a6c15682b905660adc7448e8d1d0e3a144d1831500a6137c74b85411d223b2423190da8b37062c08281031a7634dc3e98e89054e0aa47438e8514ea1cdc555858720ca0bd4718823b0b363a62555c18b0fa63a241548e8500a608440808e8300e6361453a90752346075474982ab1d1a0a9c743831502060cac062802707b2410c1fc8e971d321acc2c58c0894eb0404741818b0fa63a241558e8d054e3a1c18a82a91d0a07f40628d85004e449c12785c50bae49a474847d3820a040c0128d3b1a6e1f4c74285a704551f4e0c580b700321f4c11b82391c6245cc74c47d39346137c74b846704ea08440808e8300e636140c580c5020a040c0138d3b1a6e09342f1c3db205a106e74c826387de3a52126d27f23f229d42c380351d32336c747421182020844741418b82023a0c0c58211836a391a0c5c01f0282062c0638dcd04223a6c2dd8e8908c203246f68e8502023a0c0398f6904223a6c0c58ded1d0a040474180730206361401385870b160f6474c904307b6336c1fc83fd1d2a3a5c7478e9318ba38c2108c18b0c4a34dc69d8103020a167a0c5c41b1bda3a1413185e31d0e07f422d80b904223a3402981011d0601cc6c280eb08ee11c423c8e971d223a6c0da850f0bae1abc126818b06221f4c7788e31046e3a2c5fb8e88883737b474282630bc63a1c1088e8d02023a0c23b847108f23a5c7488e9b036a143c2eb841b1555098e0ea82629a2b345474545e39bee11c40808e8300e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c1238e9b1fee11947478e91006a0f2c02d83f90dca3a64870858b20c908961128e97010a02947428295134607dc718823702120844746846108ba3a6c748807f1711091e0a0809f1d361194748910308b602140528e85052a268c0fb8e31046e04241088e8d1b76466204fc2251d2e02140528e85052a268c0fb8e31046e04241088e8d013e2e22112c085014a3a1414a89a303ee38c411b810904223a340a0845f08ce118c7498e9b1d220ae48814137800205040a58137225907560db8e08814b02940ea82058b3a17020eac0a5010a075474981f71c623a6412183ed151d02960528085055e3a1c4d181f71c620f6c10241d5814a02140fb8e3103aa089412183f91d31089614882af1d0e0ad474683db018a268c0fb8e310002091c13a86e500c60894745427580ea268c0fb8e31009e05043ca81bb1b663a5a123c291056e3a6c1578e87056a3a3412381f71c62268c23284671d223a5c1fc83f31d323a3c69686e50dda1b5416783610aae2f940c68be1215e3a0a123c1f71c62268c1ed8075009e00042e285d71d223314747803500be1b9437686d505960b3c13582471d160d842098e81036e1e542338e970aae2f9416e8a78840b00cc11e805f0dda1b548c641d5814a0abc74382b71d3602144d181f71c62075474c82430e9e46342e285d70ea23a443748cc51a5a3a3a0eac0a5055e3a1c15b8e9b010a167468883cb07323a442f985d71d0e0af40fb8e31050a08f41368a54814b0294749814108d6031c011888d1d3216741fc8d10815302a474540a5810a0af40a080a51d322234063827503ee38c474c83ed010a090c1e88a8e814b1674102859d028211e472140859d12021474c80a51d0a167486840a99be206e474040a583ee38c411980a91d26075474480a502823a2c13c922308b611dc23884791d2e3a4474d81f900ee3cbc15190ad06961ae213cce8b01523a4c0ea8e89014a021474c81f71c62013c0a08e8700ea0a6c832914d215a0ac413c80c708b611dc8ca8e97069737c475e8e8084f33a1c03f885f04f23a42158ce8700ea07540fb8e31009e0ab41558e9b1d1a3f4c7ef42798b26165c2f98e9b0bae2182054ce890282021474c846b04f23a1405492231d0e07f41fc813b1d36029416b826b05621cdc8938bd91d220f2c2c98db8856307dc8b78e3084f30aa42ce8e428153021474c846b07f234dc69d827902763a6c0a092231d0e0a7c858842b014a07f416c82ab01523a34221844b1d223a3c23285d7070a105c3cc879b229a46c438b8eb5049e0d1c30b4279893a0bcc250426387fe26a2082c73d051902a669d8d3706e63a2a052c0851d32161c2e083db014a3a140428e99203202a474d82a302820fe41fa8e931d1e098c91182791d0e3a5c03a810484f305049118e8703ee38c401a8e9303aa0294742846104f201fc06384df0556375c7ec805c84f33a4c23081d503ee38c40a08e911a421b641c285d70a92105c3cc81f30dd2052c854426388ee11c474b8e9100ee04161fa8e8f1d2a0f6c0fb8e31138e3172052c58721a10216052858718a6029444681410b16021474d40a583ee38c412082791d3622340fb8e3102820d2c74282b12446031c74380a520ca4384372810503ee098c718434b869622340a083d724c10d2e62982791d3622340fb81410562488c0638e87014a419487086e503ee38c48fb81f71c620416031814b020a375a158c1f71c6207e42994279911a0504042c2ad0109011e023806484eb3a244d1847908e23a6c748822904063a1c11f8dc8840b14dc10242239a7634dc53d822a842f0f9474a4139846e268c00081410dd2018c0a581491bad01564d1848a800f3a3c01a83eb08fa08dc02a88291d22001c20383ca800f1bbc37686d5046e0a544d1814108e20f2c66d8e8f197a3a5c26f8e8104223a34167836106ba00d437290e10dce0fac11b82951346013c69c82b105723a1c74d80750a7a11843ca80070272423a108ce81036e389a0fac3e51d1e11ac66d413b9d323a2c09d8e8908de05040fb80e71c6207d411b8e85056e166472141f59d2a039c4d1846f0422088c74386e50e82085c74282b703e9088e0fb8e3108de00041118063044b104c6eb422387ca3a3c2cb8cda842f00040a090e120ca14f42c384131d020bdc74682b906da18842e2886c842305045eb41f58282166462f86211d0e17146d0418b871a25e209dd0eb1d15029671880a50213085c082c00102820522052ce811bae268c74482a91d0a0aac746823b055a3a6c2c580a5044503ae83e8e82815b03a46e1409f8002008400b8023111a3a642cb83f91e4900060fb8e310002161c09d81051d023614013801f1a7634dc04f8e8505ee3a3474580ad014a06e40d881371d2e3a0c23b836d020e04246bb8df91d0e3a240fe82370442438437285e300c502b60828e810276027c7428e8b05ee3a340fb8e31015a00042c38d85028203ac0c58e8906d60d720c5cd85134602b4000858703ee38c411b8ed71d0e0414740813b05ee3a347b4818b00e60d84727418b93463da4167800b207a1d42075c2ab05623a2474389a3046e3b5a04fc1f71c6202b4000813b020a3a0402880250b3a2ffc39e82271d323a2474382b51346090c74681b7013e380c19e86d524c502b613a810501d6375c05640eb88b6000409d81051d02) (ReplayFast.packedGroup 6 0x9d606c826380920262126c0c5055a0a9c6ea42478be20a3423a8f14846b18fc32482f2844b139c6ae42238c0a0964197828c844308847af82331cfd088611a82411ca1087e64d8392843b18a436f41158a5604546bd4217804e00740944211822e044c50d4203822e044c50a41ff80fe0adc8d941f7931a25f20fac07f08e637ba0eac113147d050e2488458828332142fe8cd2827f06f4737413ba36a15a43d441398c0e127209bc52b02320d7c26641098772135a075c3410f72092c0ff817881530d0c4c840a58c0a09642f8409f8c06181c16e40858cbe1aaa031c6071665015622f81bb0f2900b64a0894d06860d1c4a7400f8c3a189423a85f0800f01e419880910a1500163018d2a800300140728e8900020a4c74382991d360a5424b8e848003042400280c903ee38c400080071b9a117c230800f1d2e3a6c74282111d160c04746400f88be118474b8e9b0b4a088a000c001000f00140fb8e31047a1f3a000c0071012001400780630dca1d040848e8103623a0c00380551d12032405b81f71c6200040a08085005a3a1a042c18303be35da016c1fb1041003e003800f1d0a00b400280c903ee38c4027803321dd00b600280b7028234ec69b807500e63a1c741820306421b14888860506d20d52007c0071d160db40fb8e31028207e400280c9016e001c01680850dca438410f809f0e82015474488211d0e08840848e81001e35dc10e81b11d05027e0fc802d010a1b94870821f1d16001c00280c903ee38c402781370f2a0db4007408583ee38c4019802d021200140648dd700b5018e0028dcd019207dc7188ba100c501560728004805b00140fb8e31046e1f3a007c07500e63aaa003c0050f9e07dc718823d000a03240fb8e31009e04247408e8d036e00b488b914d21fa001c74282f7010a003c0a1400783ee38c401981091d023a340db81f71c62013c00280c9005a1e5437280551d1e001c6e6408585ee087a02ac00503ee38c40048dcc805b04247408e8d03ee38c411e87f91d0a0bdc42c400783ee38c411e8005019202e402f83ed08210016016800508ee02a474b4005800a3a4c0fb8e31010a02947428237134605040758e8d1b763a1c003858720ca43843728e95101223d2003c0eb1d1a00b40028e93013e07dc7188085014a3a1411b89a30282015474081b103723a0c74b807b17123a546eb8e9b07d60a240318e9919b6001a02ac0051d26027c0528e85010a07dc71884df1d2a3a5c1f5854d02721e9402a40eb83aa00b60028e93013e02140528e85052a07dc7188237134600040a080eb1d0e00b4747803507c200248fc86e500ee002c8708e91043e11c46dd8e8d05ee3a2c2098e80805b03ac743807d000a3a4c04f8085014a3a1414a81f71c62268c0278141071a00b488b80771d2211c46dd80c71d1a0acc74d87f100ee3a4423880a51d0a336c481858b1d3100b60758e8700fa00147498085028200b409d83d91b76031c74682b30fe104ee0fb8e31009e02144d180a51d0a0a542388e91046e11dc74b8e010e9a0b3c1b080c5028204ec1ae8e8c827702140528e85052a268c0fb8e31009e027c2388e9100ee1abc39c84771d2e001474984791d361acc29f8e9481d70014749809f010a0294742829503ee38c411b89a3009e050403a81fd1dae380c88b858723621c5c37480091d1e0e3401683cb1e3e0f647488e9b018a175c84d824f0c260d8419f882d1d1900b60fb8e31010a029474283db0271002601a83e11fc9001604f8085014a3a1414a81f71c6208dc4d1804f028211ac002813b111a031c1598e8700ea002488b8ed70dd2161c6968ff71d1d0026002846b028204ec44680c705723f5a002c46b03ee38c404280a51d0a08dc4d18141000a3f5c6dd8e8701d6161c7fb8e8f006a00243cc86e9229a016c09b853c801300b423580eb0b0e0f641c180091d223a6c0a080051fae36ec74385d7013e460420b40eb80123a4474d846b028200b40028fd71b763a1c2eb80a51d0a07f404f8085052a07dc71882370002419439b912724ee093c188849d085610640ba80ea800b0024748807708d6027c04280a51d0a0a540fb8e31046e268c0a081f51dae001409f41f5810a0294742829513460024748807703ee38c404f8e9b08d608dc12682171d32161c0fa8e94800b027c04280a51d0a0a540fb8e31046e268c027800102821ae42e8800505ee43bc9288e80842f002474880771d3611ac04f8085014a3a1414a81f71c6208dc4d1804f0282162c1448e8d1fae227469f85d106861d34496402d80123a4403b8e9b08d6027c04280a51d0a0a540fb8e31046e268c0a083db07f204e41268e990ea21fdc2c58289125a18541a28e8c80133a6c04f8085014a3a1414a81f71c6208dc4d182171d1a00241e583db07f23a64108873509be06ec74b40098b0e0f4c05281412206021415e8e9b042e0aec746839500fe11ac04f8e85052a268c0008d3b1a6e40d40048e8109b60824015802d042e3a3404f808513460294742829500123a0426f8e970d6606ec0fb8e31046e013c112886921dd0896000814124a1085e235809f03ee38c404280a51d0a08dc0a08dbb05123a1c74c83f90796161c13190651d1e438401a86e5042e38f204fc085014a3a1414a81f71c6208dc4d1814108b604241088dd71d1a36ec74382251d26)) (q (ReplayFast.packedGroup 6 0x3c647d98f851f8e1f9c1218343213905367f988ee826f04dc26f832f06660d5c1978337026e15148678543025a04540a683330d4e1a74354826b1fe6429406480df01b2039442781c11d963b147708e3b035e0a5c76a82f7046e1c643f341c190760cfc0898858835f1a9c34e8ecb1d8a3b8477c8e3b000206cc0288297005e05f477b81af21823bf453d8fd0835f10ac21d8f031de505f6219838a826f0cdc0968115029a0cbc19986a3113a15740aa81bf038204dc0be8073035e3c4c427805101e620948ed828101ba40c47d88f651f5e07ec8ff41af86660cbc08a889d066e053409b802c82fb00b47964137825a04dc0898eca826f1a8c0aa81bf038206bc2ae812d0d5204dc0b982031dda0cfc1a38b6c826f044c7768ec5026e03cc5e9817d0686220209bcefb1d8a1acc2878efd1dee430c7ff9041083e476c76d849111260a742c385a5236e3b5208ac14d0a920cdc19783330d46045444e855d02aa06bc0df81c1026e044c477812d1a9a3b2c7768ec51df60d545fd8bf510961ed43af83f086ab0cf40b987e706f614ea09bc98912aa05cc4a68f2c822b0cbc6bf83370a8a433c297814d06661a9c34e86a904d60d142ab90a506b6032406f80d901ca04dc459895517f6044c0c9816f06aa360c77c8e3b109e00047708bf5005e0a5c25381150f7e10f41c5c45d07150d560a6832f0d521a743538333066e151485280d9026e25540898543025a12bc2688735025203f41ff875f102e2d9c7e7835518290ffe19783f191622d9a0c9c521032a1cac3949049209e441209bc545068a0d6c2ab8d7f219e150c09b8c3312c614840b9811302eb3ba40ca413785c605d409688691df200047658f53032632ac8138137087a0e6c22c8c8882eb12bc26887351b0604a408680fd02ea3cb40b988ab19ca0d5633892211216196a0bacd83021a0cf47a98ba882ab4a6c0f5414d865e0ccc1ab832f066e05342a290cf0a5e1a8c34e86a70666198448d86a904d6155c85280df01ca0fc4096815506aa2c0419f834d0b221df47d98e6d1ef601cc1018fd5047a013c0ba86fb0d7505564f285d913c620ec46c84a7099204d40aa43f18a8612bc26887351b06043409480fd095e1a9c34e86a309ba196c48587ad13d60b8c2c8922f13f90536351869d0d4e0ccc19783370cc2246c354889d0aba4a6c85281bf038223bc09688d9029a0d564fa89f306aa0d7a0a6c47d07fe2c0419f859110de1e04789811724421e4c0a685ab07f20fc450048d993c220ec7628eed1d960d0c5a74661945227bc17188f50a86236450f84af09a21cd46c1810d02520bc407e875f102e198432d890b0f5a290c7e789de9217164c66d46618cc219c433d8a4291eb157494d81eb037e236450f88ef895e3fe426848d9923e0d7a437ca2710de28741af89ec91570d943bf87810eae203c6b8435f86be212a44ec3370d4e1a7435186a9253606f4852486f90de044c502486f9302046448e486d83220d32434c1131bb515c6085857083ab07544d04861867e0cf44ef45cb8b96092a42fc4670d5d153e774854e90b304644ab483b9076278c08b8914907704640898950905b2fcc08c89ea90531e14488482193d204645f8481f85c20cf46ce480997de457c4f347fd976a17dc5e14719a22a1c623fcd15f14210a86150829d1e711fde2c88d0c8fe30cfc41547e9946a32ec5068cfe8faf32fc6778a388fab2bc457f47d386360c6441290bf20c91ece1a387b28f9f047c092802a8b4317f42d047c38a46477a3dfc51d0f851ec632f890a8b1b1a4c2c647ab80ea4a923d4c0d125211e6e23091208f330cd470247778d121eaa0ccc52b03311dd611b8dfe852b1a4414a4431a1ba10c23a9c07924dd1d4634892588e9f032c93a474d805e4a823a4c14f23dd1bce01186f28e771af48984275834a09d213cc19d04f11cde0388e9e8e6b12bc62040dd81ba4ad2286c68f0a191c9e2fb886e8e3b1a248d6450b8662142a38bd06d165d1c26346913e8df711847f046f3802e312a36cc54924211b162fb911a8d7314ac63a46afa10e200231fc5eb0be211e46b2463787e6126a318d0590309188606c90988c2b0594596461388d226a2202c4050806407215ac2b50459184629283a509ce18da251c4f5094641c2307c6fb1aba1e7c3158e1e86e713c41b987d50fae1f7440791511c3d17ce89a867c8bc7357433b86310f7d174609285a7877a13522d1c3b509a1168629491d68b3713ac92745998c0e35ba2bccd83095e11bc26845738b7a1b2a2afd29b093a15722a8cbbf045e0c8a2a7c1190a5606522a0c119234914fe84f839b233a2034891880a8a7b338c0b98a408a6f33940b98a428a6734143068d0689b7059c03644cd985a04644ff44978ade15cc134448780ea4562237ce1b0ab907ce07281f288b712bc6c184d1009a207a20dd05d05f510663338a3c882f1ebc3d88804882300ec1d4925f0111101e2af862b11b217b21ffcd79075b0eb440b43d189ea35e21d6c78516010e0e6288c57074231f21b9c5250aa10d56089811713e50d3e10b8579208e3ae21a5c5f710750d1605b871c86031b0471742f3848216040308ffb07590b3e07787088573118c6e342b788e20f2c26d865b0ade49a2158c1c103e202dc1aa42af8df618c42c242958c0a45ea144c0fb030909e607d81bd0309) (ReplayFast.packedGroup 6 0x449c3928bd90b9613f477584c122950a7614e82b704262e544ec8115173d0ade5308a63022a269a14ecb590bb22d845aa834b16b90a0e19990e3050622146c14283810e45dc043832f133a0cbc04383370506064c171829d13a62e44436817319ba1dbc3b8878b106a45f428a429d8232276a141c32f010e0cdc354828316b62d642ec84a7095641847ea904f0d76415c289860b0cd210242e48b5f1a562d82141c591010d0a0603c828484f705cc08c8ca8843f0d946ab8c4483cf046465541c1943e13ac50441af8bee45020becbe90bfa300a0b7c491043d021e0b78333065e0cdc6c1810d17b640243ae808713f505560af81bf02a905be1998c2906660cbc19b8c2f13f604545ea821314dd04560b981190a9d03d6828831a810f1cb48378c2e80b70454351808703ce15742a1852f065e0cdc0eb90cf02960ccc353869d04d60d5c07a922121c6058c0af81671b06016c0b7817d1d9638ec7768ec51df201cc0d9804f01a6209487e90311fbe1bac77e8caf0b2e336c779417d82fa45dc0c9c9cd02322d620bec9ef02322fd20b7c52f02de05f40b8833d1e5a3ecc7898e6d104a034c01890310dd6017465783db1f5e13641c6902d1b7e0f1a0bec33f16023cb47d98f131cda1dfc3be807301de0dec069876b1faa1aec82b84610c5e36ac14f831882e3277c08c8b9a82df3b2c776814d067e0cf40b98ba880b7433c0b7817d00b6273c5b68b6b02320d7a02dc3471e5a3ecc7768e6d0062034c1a3866b05ce223c82b8825106240c43b286eb05f608cc02d416fa19e2f444f0889f17a604640638ecb1c763b1477c87bf052205c40b78dc081eb1a8c0eb83570aba14bc86780f5032627845a98afd17be0b8433381af1055064e5b19177182a27bc170912b0cce22f4086827a81eb03d40c9833d22563cb47ed8536832703d40e08ba913be05cc7968f270326058c13dc1191b062a9a0e0c7f1067e27745d381731e5903d607a8b7916ee273c331882b05c606be45e810d0232360c58240f581ea058c6c1817d068e366c49e8eec82fb30cc61684cd06bd03d67938f8f029a0d1c0b98c32819b05343884087865e0cdc08a81d7219e021c793832f06660d5c0438115065e0cdc0eb90cf01ea09ec7908f2d053a0a0c39b8ea301d2052c1998be502c6057c0b38f351d963c0480d8d2f1c8a479c02881ff019643f40668f3081eb0454197833703ae433c0438f2302960ccc1ab8f2d052e3c9c0f38be502c6057c0b38f35203634bc7658f011c8a07fc400805101a23cc487e8077019b118c88b4087822a033407a815f1eea045407a815f02ba102c0b5814b06663424141826b0552382c04340f58502033408a86a30aae075c94d814b0a920ccc135901b08d607fc07a827b05060b6c14881af02fa0fec2008d230abd06be15b8fb082fb05ac697817d03f607044128f1b1d3a390406581ae83831c4c38d91270e721f6c0e08fb485030cbc199835681eb3e1c7c180f51e110336197833306ae03320becf6d1e0e03d60da8354819b04542ab814b0a920cdc199826b019a476c140817d036603d415b83171eda3c1c1aac50f08c6421c4124317829607ec3ed87450dd243f449188251c82059c78742b79ed63c5c0fd8d8f104903d60af815d1f320a5c0d98e65009e03447d180730a1e118c07a417d9f6a3ec47b281b50a1e118c29c87cb0e2a43f43d588251cda407c78940cd822a1a8c2ab81d72536052c2a480cd1f6a06d40be8f13203620940ff871b1f621ce40e0c50f08c614e20bec15f1f1d033608a86a30aae075c94d816b02960cdc197833302fa03340e082b7062e3c3c2058fa31c16143c0a689e4862f0a5c80b84631f450ade0e083551f32045435185570d4e1a7427083170cae0e647ff9131056d0c5e35181d725360c5a1aac6a3022a155c0eb929b20360c5e7cc81ff8d461aa41aa41c1819a0a5c0d982bd022a1a8c2ab81d72536052c2a486a902be059c80d846b038207fc0d7831706ab440c1ca8fff208244c412985ed0c36344218bcc551e2e39e48108f5883ff3c6c73e905f1eb5070615e8c5f050906be039850f08c603d480b804f1c8105f614b814b1d7e3abc0b1815f02ce000474e8e33104a034481890170dd6118c23383171d6e3b0c0ff8ea6829b21844ff8347139d04de0658854822b0cdc19783330d4e1a74351826b026e1cd46c18129042e009400f80f901fa03ec08a8f01029a01446878735095e157479985450a860d147068d3d06b637cc06480df1d463cb47918e45052e06dc017817d1e623c0c2158ba321823cdc2cf83d8822b04dc6c183370e6a04a407e80f91a1e1a74351814d0aba150c08a8cdb0b261ec208ac333066e09ac09b8d83068a1a8c08a8735025203e40a6855d0a86151469e832f06b60dec0128217003e383406f8df300e603f468784af0a921aa40d78355038234cc7818ba307b20cbc34e87b1092e19b20d7c0c90d3a1aa420481af1b4a2ef431285e50f6106be204837b00e606bc75d8e9d1c663b047548eb319b201441f69002835f06bc0578d29071610cc244831287173ecc14b8f8483833e0c73c8fc51f823f0c121804f0df506be1bd81c108ba06ba1bdc1b303623c4a0d7cf191cf63f240d88465035d0d56353869d0b3e18920e0c073035e39ec720843300a2420a0d7c073009e00bc88b817d21fa))) (q (q (ReplayFast.packedGroup 6 0x1f3c6c1459f8cce19ec36d84c70b3d18ce29585291421131e31984c68f5714ac8df47938cce1a2c7e79241102e28d43c285c91926432c50347818cce0b8408b84ef11791df627b84eb12f51dde28e8b9e8edf14a428f8b1a8db31b648f5851d16511db6548852d13591d9629489aa8837106c55b41a38346020a0f8c0b70131030e05c80c303e11ce62fc840f23711cde1da8b3c8e3314b463b443188621c62399c52919591c6655e85b119f110c62d685b5158107de0fb85b10b5a2f04493420b841617ba0d1c1a308611c5602284d48e231c4426984d1076e1f3a388c4b11f9a1f3c1df84d6878b1cd41e28d0e8e0714c466946fb8a4a148c63b46e39bea354a35dc32f21f112d625a90b88d5314c4581460f8c1e319234ec30b1f4919b648392448cc31d5c8fd8d82832b360c08681948cb714bc2bc464f85c20bc429786e30ea918fe3f083d5079518be2988ff48c3315fc0b98521103a44e43dc46118c32186c063453f8ac2199429f4197832e1462307c213151d176605b900a83d702e406181ea8b9f05fc16945cb969606b22e4d157099915c619b857082f705ec14345c78b8610f471445a582264042145c363048a0af4145459fa3a63652264c529074a1324315862d0fc642822c8c5a12225162619b8095144206b4204921e8af70cd490745718c0e0254146455f84b2481c052454f8c0a1aaa29dc68d1fc514e61db84d08a6f0c84867453381ca446228ac11320d5144e76682331c6d141619e8d891f9513f6346905283ff0b840ff44cd866e0254303828e899317f430844bb8bfa158481442b3809a21ea130c5eb0be20acc13044ab808a01a224bc07b223d12266fd843d887a119e43a8c650b722aea21ecc6f0e662b22211c05b051d0a9614c82a51ef5106e2738aa4882f19542b843ff8c0e050a1f8cc3b0e06311a1e3c461091503a668480c501d10e6605284751ac50e2e15e90aa86f714944d741d583aa30443fb8c4686bf1a243478c14853707f414d824a86b718142bb82570bd90d56197825910310d3623a84228697406c2ee414d80e6200a066c0cd029a27ba18dc5750aee1f3a18cc32d06450c5e108811912350b9e23088cc85cb09cc00040e981d2128216dca6514d6139c53042c78a66343215bc64f0266134a14ec64d0cae16a213dc5ff0bfa2c52043c16b010d080e20d836483cf0724867405b853a080c10f833300b63d4c08681191b0630a202dc21f04060a740b9805b04f6079c774921883cf05cc80487552272079a13dc2030232087c14e8173021a360c13d8b98853b0cbc140ca790426300a13dc33d0539087e66982131559080e19b89b5066e084c51a41ff8cce41aa0f3d1531759075e03e82808383100492a41758b6617f430741718cca16c433c4155867e087a07ad1ed198103ae2d9907b0f85021e8ba836480b70cdc197833304d6152402d808702ea35fc0b8815505ce0cf40ff810d1b0609ec33380f51b5a1dac7e5831b03f603bc7b1820303823f6c3e48a15015e130425d84c3082e03ac2e7870083830cf46d6876b06363f2c0fd866705ce2c048bb87850a0a143434b85cf0cce0cf41728ab522ee119c2c48ea081eb1a8c0868d8304f60cf41ab81e71452070450f891f0982129c26181d7219e14f407a8f290a5e0fcc2ae41e7821a360c19e82e703ce04643b1877f101a466c554429da0c60c6a141c4750841080e17386671ec605cc10182e522ee217c463427b821a360c6bf86a904f6332408c8a4284f70cf4173866b16020d3417291770efe1df43c2827b0ed63f545138fcb0a0a143412286970b8e101c51d41ff82e2021c40f815482df0cf455a415582e20cbc3518087050605546c184af1a1e11bc297829c82ab021c0b886a3065e0cdc02d817506660a0c16d83571afe1aa42ec82c702aa04b40eb8317056e14bc2ae929b02c605842058ab506ca0e4c72f901b111a1df41f781ff1faa3e2c31f816f22a90c5e3338d7f17f627bc5fa82e11162129c835898b0eaa18f42bd8c06856f021c0b88283056d0b6e8d28c1482ab0a0c043817102aa14bc15bc32f053b304c72d90e882ab0ccc0ba832f0d46016c1ab8283010e05c4772830903ae0a7430583370bb235fc354855d253605540b3901b156a0e4c71c81ff0bd60fbc775816f82de17245f1429d82ea0cdc1978283010e0ccc0b882b7053a0b1e3338d7f06862a9c5fd89ef05c2129c458906b13161d5431e857b0fa90ade60a8e5b22a90a760ba832f05060ccc1ab83071dc90a0e1978337021a360c4164171810e0cdc0b8832f16c505c60b88591021a360c4ed8119172205cc1a64175866e0cbc141829d16ce05c65d489df0a4205cc0ba810d1b0605c214ec283010e0cdc14e82e7056e26e4558817322a61db482482f11efa04346c18aa8856f29041738ce302e6454c3b6821320920bc47be810d1b0632fa0f3c2e70eae1dac178831b021a05cc6c181e6853b0a0c1978c128507438c91085ab0ce219d4043805b0a920cdc19783330d461aa4135868906ae0a0c297855d253615e46e981550296075c0b183f909c6406c86784a5096a07fc6978d11216a34ac2c3829d06860d943bf87810efa1d5c3b587651faa455423382b70bb21c04170877705e2171c41042b78cd60d0c17390fb1f961ee417e829b00ea07f407987d3104a36ac389871b058e) (ReplayFast.packedGroup 6 0xa243e74585937e457c57a450793f2457c61242e98d16158c2c28a9d0c790a26174825520762584144429f8cce19dc40687ed0d1617dc41c8225053d043e283810f0eda251c27b84ef16fa2e5c5d18d0f07a62e2c1cd8bbb232e2eca3b6c10f1336141c277810f11823302087c507021e21a4087876d08ce25142efc4af1b06177c268476d8a0e043c434850708ce043c27b8d831a1e04341cd876d0ffa1c9a3b6cd0f07361f945bd8ba3170e147c5cf4727a28231845dc45df821a0e6c3f2410f8a0e043c2ef866708ce19e440687dd0d161db439385fb083212fc28e8e2113091c9e23389350e4e24fa3b6c5071182177c233801512f5177e233850711821db443b85de8edb141c333810f118213bc2ef846702de1db43458a3d0ede1f4c28384ef08ce199c33c88170f0a202c3b0880d0eae231c1d388a7922232fa3e9c2150fa5201616e8bec8edf2c7c57483a70ede2c2a2efc50709de2304087829e8a2b22cc4b6410f8bbe141c23385151182199c33c880d0eae22c473880158cce19e44068757116200f4405876105c20bfc3f6868b0bee158c6c88de1041a03c494c8419100a043c29080148a2b177c28384671182145443bc4ef0cce19e44058761101a1d5c170906b1172053c5a68a1e8a2b13bc33389f305c214522efc4670a0e177c43b89290cce19e440b878510161d844068757031a0b8445885c905fe03c4345897b12e613042fc841881e300f433c880d0fda1a2c2b18d911bc2083440280f1070e229c45649298cce119c33c880d0eae1f74458810d09ae0e6c710899490ef141c2ef88c10d1613bc33384670cf2205c3c2880b0ec220343ab88b10b92053c07a8b4d10ee1062463c4ef1162053c5a688c717e9230623387678cce142433c45df92be199c283846709de1d9c17085df17a230b48358679068e053c71245df85c2199c23385df18751d9e28384ef18521d9c28384f509ee0cdc33384671182084c61a47678a0e13bc540850709ea13dc19b866708ce29f43b38a829183183c3b3c7670bb60b8433c85df1a1e230461f45df8cf2203434585631bc22a7440245078a0e2f0c283893d12ba24a423386670cee202c3b085df0686267a46cc25511dd141623385050bbe083c46c450594aa141453b47f78fee32e249ec4670cce19dc40687570a0e457436d8cc0924732e41098aa290bf1a2c36f885f0426299449189a68a0f141c49cca690cc3084c5da45df8cce1b7411892488b23133429985708a13198440645078a0e142423389950cce19dc4068757117228d2283c5df08ce14243338677101a1d5c28345098db616442848cba8bbf119c2ef45918b22119c02045df8cce19dc40687dd24e238822c8cc3b08ce199c33b880d0fba38841cd85630bee1fb448f85df0426199c33b880d0fba38841cd85630d1616449138d74925b0a348b6828e924f16fc7d249258df632b2283c2130a0e249445c89ac9247149c36f40418cce19dc40687dd1c421fb42fb880b0ec21dac3ab868b1aa608542838040918323044058fd5101a1fb41e983b5077a30e491a8dfc8b232a042c88a7e923f2924542820f15ed227e687839b1c42227a291c52317d51b5e7108bb48da7119c6668cd10992320a18bc317042225fa368c61d1f4d176e2fc8c1e8a13119c3338677101a1d5c8ae89948a0f17dc7e7880b0d16199c17084bd1aa50a7e612821515e901060208d910ac61a2c33382e1116208346ba82ff070e03c436986d123621b5c28385090bb635248a9829f231d20e62fb8838923b2e5448dc21515a524662fc8b8c9073158c41c89158736177a482c5250831099606582648993139c26443c781aa0f1a1b9c5b306e514de0e385368abf0cbc2af48f5896224e2123c2470bd91f2602790ee85e71a4c89d403380660bca09dc60d02750896291822485cf0a64173464580f21912132c03b04c906d60da87c8859f054c16745958c0a1652477d23b2489177e2b885df1441236619e8aec817701f400f80bb017a471a2dbc5b71c42485c90448cd89d613dc4c144bd8ac6378425e863c917b32ec94c8a34916713ac27b897e9157146c2938a22913f27642908b9e913b26f42908aea91272e542918baa911f26ec2938ad6910b2b4c94c89ba910329e42da8c028b130e6c2c4479399f630ec3c98cba90f7330c5fa8c2d21022c9a437c6a10d460a1a436c9051b2223fa434cb9909de2522430c0f509ce4684678464d975a139c5cc46338c66193242fcbab0a4e276242ccb870a5a276242ac83b1925213e65d898b146920ee2968a34906b16d453448318aca2ed2416cbab172a31d44ec4821997233a435c8a3288cf4a4c1e98466903b2464296897290330b845b14803933225141a189588cb33c2c0a88e5e8c9b31f42968a1a853b19643268eff0539168e26985a30f9d1996333866517611fde2fe8c7a8fe32b8c58b47d3a3d231dc28f8ca28eef1ddc5ca47198fa61c62399c6fb0e66322a3f3cc2709de256a38cc71914311f8e3f18b850a522e4a3f1c5250a462e023edcbaf09ce2e6a3e1c7c30a4e14b45c247ab8f562e4c29389d286f70dec549852713551f4e2958529141d1f2e3e58ad90bee2b723e5c5fb0bfe2eca336c32d0cd91f0e4e8852513ad1db66c68b1f0bf632e23b2c76d0a561d923dfc6670fde48323dac60701091b6e848902e8cf7)) (q (ReplayFast.packedGroup 6 0x10c468646598cb23e3a368c4910c0611621ecc3d913411b3635e86828d3725d42fe89948c671a4441143d98b662652105c3d91e3e0f2c062820a8c4b331c2738cf48bf7323c2738c7c8bbf15d4291902b0c49176e20f8bf88b9b09ec59f86011925172649d85ff13291636142828f0c0a291a2c4c5c3087a1622282c69b0d22020c87b85048b1325bc7d2446d88da1272249c493158912d6348856f096e12d401545859a4236f4777456d8d2215bc3d8456b97ba16322b4c2311c69158e2fb8aba8aab3d240a88f048a9703946e7400f8a46400400785752055148e2f685ef00fe0e22283c55b100d09ce75282731e71141622c91ce898b02dc06081ec8983480c0f643df9ca639dc2eb8e7285b70b6c26083ed07be3982260ce6707c23e5a25ec0e300d9124e54c840f155d10e6062913687ff0b1c36842db9f3e398c1f38f92855f0fd4687429f946a05cc6694041899a15c41538a46802b00540208bc2851313ac920410f8a562762020c289002a043c23380411772311440687dd0eee416444f404188ce043c00a80410512177c0ee8b990a56276a144c01505121a2c23387fd0e4e450436f8b9b098640da144c01508ce1a2c3fe9091206d01061448015021e010416d8523123901061448041002a043c2338675053e0b6c157889285b7416416d89d70a422e7216dc51b0a4e41644ea429f8d2a217c82c867d101a1fb43ee86950f56224c2b189151c410a2614480150cea0a7c05d82af84260b6a14fc2890082005434584670cfa203440b87010f0a17dc3e58b6f0b9220b2144c041002a119c144829f175649c4630429f89e20a7c2fb8ba316f50a2602080150d16043c233867d101a1d5c36f85f70f96224482c8d830e22016c08682892311010600a810f00821f8c82c87c2817747345ca4041802a24643458467008202ec36f882d18c2084c81b84c314c102ee00a868b12321bf43a3846701761b5a14fc68b0e4e02ee25791f3206d010600a89190d16119c020864d0dbd010682c810e802b199c2338679101a1d5c05d8015021e0b84835810d0082077421c82e108ce199c835810d0cf220343ab82151392457c1574041802a02ec020829f05c2119c333906b021a19e4406875705ba0ffc21cca3322be360c65c43ff842a2cdc4e486b9055f360c590429f8cce119c33c880d0ed6202c3b088170f0a14120bbc679101a203c3ee82ae81e301f403c88508177005417080bb0cce119c83588c101e2046449140f19466084c4d940bb8cce119c0208679102e1e142e4810f03ba043c82c8015017631ec0788c8d1922160c7b786d281e3005405d810f20b203c463d40bb821e416400a866708ce19e440687dd101e02ec6748cb10bfa0e9429482ae8177043c00a80bb20b21fdc273866708ce19e440a87910da63dbc21c85548177149408790590cce119c05d84e710e628f205dc5250cce02ea078cc8d19221c2436940bb99be354a020cc43002b0054020921d0cce119c33c880d0d1610643b3861f117a14ac942404181e20054087905903ba1a2c90e84670832199c33c880d0ed60b7402082dd0cce119c33c880d0ed605dc2a5887a807b212c849810d0b11005600a80f108ce00f43338679102e1e143b383fe802b005401ec29f0cce119c33c880d0eae00f48af9108807b199c33c84b9101a1a2c51e88bd0cce19e4405868b05c212f200ac29f007a03c408780bb0cce119c33c88170f0a052c3b78015114d02ee02d84af09a6310468780bb076e48d43b643ff86ca244455342ff80fa01e41464041844a01045fe90811669010633384670fa60102078c46701e20bfc33387670cf220343ab8585042a141a17fc0f1021e41642338c290cce47243458a3d0a3a30ba14fc591007903c623380f10cce19e440687570ece141c6f08c2909261f4c262902e81e300f4087846720b203c404a8667185230ec3ff8de10c1e0e6c1ff40f1807a043c82c84670cce052c17080f1053e1f4c5b8429f8cce119c33c880d0fda043c82c803d10721e4a078c6670cf2202c3b082ff031a3094611906b01e20a7a249c68b0cce19e451e880d0bee1d5c28340f58ad21834249403d8cce119c33c880d0eae1a2c01e88c10c6610642fc80f4807b00f40ee810e82ef2c748408804807b05dc01e868b08ce23045058861083105de0879059007a052c23386670cf220343ab868b02ee468420c80151162130465641778d16139c8f68419002a1bea01ec03d02ee1a2c33384670db6282c4348d5d24821fe42fd89c082ef043c82c803d0bb6119c589892510ed00f601e86670db6282c3f2403d821e416402d85db1f9e205c3c2880d0ed61d5c23388770ff2249417088b1007a04440bb85f5235105de2fb88d311aa06347e7880d0f82202c34586671902129c31e856b0ada17343668d450e463d8c0bb49258ff21a2c33382250082322a3fcc68b0ff121de34591ed0832010449245db8bb627c4345866708ce21da2edc10f20b21a2c33384670cee203449485db0e0208942948c1a92531a2c6118c170bf2231e2928a3c90ef176c6ae47d38d1617dc3e98de090d3119c9268a3c909f332c2908a2a8ff317e4294841881eb1fe407a47e58d16354c2fc80f5248228423e9c4bf14791dbe233867500821dbc34a87e88edf1a2c233804105c2213a2dbc5b714791db6091832f1ac2) (q (ReplayFast.packedGroup 6 0x1dac3ab868922824a640c884a30aa70ccc3608fdd09a106465f98b990f7206448044085810a154a174c085243a08542be8adf188a20343ab87dd1016198c17082e9104d15f610a8085245514fe35a85e71a4d128e251851b0a4228b2251cccf0a4e2892042c0850afa142462240858afa02141f8853f188a202c7ea8ba5112e276c5d686b50a62128c305894913620d6c33d453f8a7e0854447453f988a2034344853e8afb0214622880d0eae15f410988228afb1eac4ed8b990c9a19da29fc8db15bd02161f880850d22180c716881d065b19d40f4830b025a0c5c6af40858d123114406857d0e020fc4196856f010a165429086010a7e085444e4601842a2b522cac3f113b627ac29fcc45101a1dac3e683410c1609146db432d8d123114406857d0e020fc43b58757010a187c19688b1042a06443dc889c865b31144068689042a2b6c442853f1599021636086030d220cb4042876e8afb0fc430185ff188a20343ab880b0cc62b7c413857d0cbe0c0457743a387461ffa218c2e310310fc61f88c9302fb1804218817d07e2173442a85948b9b1a243468cd68b2b12bc418417d88621d946c1810d07e22ed440f85cd0b2a05f2218c4310c03050400a443188620fc438c8601146a2ed465d82e113161a243fc46018c0245043cc8cbe8c03450451c44318eca18041f887190cea20ec403884719762ed43f4811909d6457c40f860f0eae300c3bf90ab057a0f4c3bc8430908f0fc459f483b87e2201c41d811903fe2ed241dc3f11975201e1f88a348ecb05041f88c3a8673016c19c471d900e24b22bed009021a15f489984a509a518ae6ad9069215518a619d82bd0db90fc610983f08bc3091459543f1952e05042fe85e110ee0fc43148a6887e319d41f846298e3a2b2a2f0c5e10eca14b43b389a68bc317f48a081770c6a0e6c1d2810d09ae2aa20bbc1770c5618a4441417589e217f40ba83a10bc11e6608c8635a06e18a431a906a8edf085439146338cbe18ca2edc5750bb514e625885388e731a448208083039a435230cc68d0c311b7e28e8ca487cf1a2c39c42618d2209820cbc521032d03ae27380ea80670f9c019413b8cd204ea322c0db0c8902ee05d86de8e67135c552470389d619da35bc2e105c6297214fc20f167d0506233829f02821a6e1098aca8b9f084c54d437b8bfa327a14fcd0102830504435829f108e226214fc14106f6084c55b41419926173c2928141053e311440a87912282416434d84f51b26334a2e7c37b19d5154e1098ac2853f0dec2a98899188a2034344829f0d6d154e3998cbb188a20543c88ceb0b9e139c2a945cf8e0633aa1ccc6052156088c3cc8079011e173c48383990cae0e240c08d8086f7078c0a0429f8a5222420a0c83b0ede0dec622880b1faa20343e0876b13ee450464d876d0bea05f40a0829f0d6a356459d8d7c8edf20ec13d876f06f721ac1bd4421814a0e64210437ba282084c1bd486b84261f0a3b7c6630d1227dc4358a3d193616562ca876f09ad21ae4fb86630d1228f43b68a350d7232ea41dc27b10d6197c4758c9b107621ec44cc213152d224e10989b490f7084c8a088778a5a26d241dcc930cbe23ac41d887690d707a443d821310d522462fe870090f71c643318689147a1a6c7038cba90d71f0c43548778cc61a2464d8a3c90e7084c548486b84261d948a048698cce2e6a40ec65f11d5173e12c855f11ba1aec23a85ce84f7119c13d47f9a46e34023fbc86b167d09ee3fb87f9103a09ec42c82150d1229445258905148920763fb82130ff320743fc8858903b21a440e885f841e2c3a40ec6630d12207430088c7136d207659a852510bd1fde3fb81e9103a2162434c20f16811fde3fb8861a502340242fc5cd2281216652d821515791fe65598a950a4a1fe240ec1e304f631144068757103a085449089a5117229123fbc1e304261fda40ecc45101a1d5c8a08859103a22e430f48519b6a08cc69845e78c16179a403c049100d131e3d784c6909f19e4622923e8b97006409385ca908f14948a04839956e149454b42259646089459c482d9646424c59846778232211c8838676904f2c8c8af89ca90472a948af89b485930b2409b45338a660a3a2cac5950096088a263c4c70e01201e2478263016e09a228ac515116613bc62b425b84b619b2402c8cd18b613bc4b847ff89d6424a3fbc6630d1221542e68a3c84f709ec3fb47f98cc61a246228a3d101a1fdc46d85fd14951fde529860115291abe0dc86ae848f095c12345638ac62b0a3f6c07d00f202cc05e88988fcb44a414d47e3992a33542078cfc8fa7107406347c38f862aea3e5c7cb144e147c50947cb8a5a148464344178cae105a25dc3a509751f0e2fe8a968f631a343478aea8f2722ac42745e38bc633aa2f7c5ed0bde15d4210476f8b2a0124111476d99d617f464747238e4614ac2908b1a8e4f178c2ff84e716451c8e4e1851d13891c266538ccf0a3a32ca37ecafb0bfe30ea0e3c32306ba0c8c0e3903a8df70f2c41385ea8daf360c40d45e38bfe2ce2228c57708a1178631485e28a47148c1a38343179d148e5ab833f16d111461c485e100fa148a1d9c3b30c06107c2488450883303148bf40bb883202ea2f2c6d719fd178630e83890bca178405e85de8daf17f464e448f891e0a1a369caa7160a0cfc1a18b588863) (ReplayFast.packedGroup 6 0x101a16ec51f07cd0b6e406880b0f823f5429f42d3992e2e1c1a18c1c85a3297c53642b3818a47820f9d1bb03e50a9639e90d105090a6e6d78f6080cf019c853871484c316fc2d7842e84bf2aec1608b3e844b14cc146421d9d62114a105cd9320b6212a0f0ca39023232fa007ccb5001d066e825819a83a7085417441d18bfe295a000c00105ca09dc76c41af842e23d205fc1af017d049e09382b309a906be09385a6835733cc2928c9c834f14a425d41918412123a0c3c6110b5105b63088db682871a442a74109811e172a05fc737241502467e685a2805b001c0428591028602fc00380850cea0b5c04881090922125430785c310ea13dc82c830d00da3de473381af1b060cc40d5823d06ae00b463189208213024405f8007002a180c04286752426416418681e100ca042430785c3030e0b6c0d386d68123050c05f820b0122124428a40918416050c33a816d255a021405f81e103a6050c105816d000e0054465867503a20644198809083a315bc30892ab0e7a36da0d7c0bf0cbe001c00a86030d22156a0c3c0070a7202fc00a8603010a18cc6c184af081606942ac87e108a905b610a88408123001c00a80bf0286021446586030122074c1d981870aba064491a816d1b2d064600381af0cf2205c3c2880d0fba07440c8821d204a12fc3698365185108763f387f106c90246048912e830f02fc0a185450a86001c00a88cb010a061c0d78679101a14bc0e88191043a14742778986843b001c0d7867910163f5433a91790da61c5a0a1c007010a164405f8007002a180c042867504160c34112821d02130ee408481a50285089633a800704160c3416b80bf002a0214465821d07b612440e981e1044a16bc49342259f3a3dd421585c50b0e15bc30880051b6e3e9c20e8e1d054a11843d3879a843b19d42e188751f49082e05f81e583ba02120b6c4910766180c0cf8181028638441dd816c830f48d40b681811b2d05b61c4825f116e0a6a05fc67502da16cc05f416d800e02142c880070cea05b4184818703ca2e8c49b41e5830e05b45d1860f09ee13c410a893283a31a540f24187800e19d40b683010612061c0e881e58bfe17247038b2283a319f44068df50e0105b6042905902da084c20d416d810a05b433a8007060e052c0e8809504d610ac2e183db080a3abc4628e6483a3001c33a8b4882db02140f290590e4e05b40e841e5810a41641058187043a0792105c5ff05d107960c380070cea0c1c371416d8cc605b20e8c187147a1a3410a8b1b09ce2ca20c3c2150db1001e2338006829316cc33a80bfa55a183a003c08503c602140a080070cbe052430381e5101a082c1cd83b9076e0efc05f81870d2208920c3c7dd1c4202140a080070cbe05243038095066a07440d6816b030e089668984cc83a3043409081d10055082e0428141000e0524510901d08d22e8c8a241d18eae084c804857104aa29da0a4c08503c6001c32f8141066a074434983a7013e0da448981490caa15d46b9829a8293197c34981e3013e0da4489814883a302140f181d1000e197c0a08335044a0e6c1dc83b705a20b4c30184af041615bc339856d04c236c422381ac85a7079440687dd1c424a22168c141010a078c0f2880d0fba08941cd8e21000e0edc1dc81d1021a102c26782d10c063034339820a85a308548f1910d15d908966878007810a0cd40a081db107a074400382df0cea0c2c2c484cd05a20b4c246847100c50796622867d0cf205b6333816c800f001c16f921d010a0b746078931042a0892003c2df010a050419a86750d22180c17581db061620f42c481490c8615d42bb83690a160eec00341498cea076c18581df03a2180c348854b03ca0c9419692430b7e4a7c6fd8fa910b20da45a181491e21097e4d88db704be00aa196c61106490bae16f808503b60c0433e82eb1019001e2bb85750cae180c18c80070bd2115a180c67506010c963018db70bd648043e941e58c06151c8b481e485d7085436c8aef0f5e0baa180c215125d0bae424858310590ba61098a5685bf078c042429b85d2142a0a4c1c502920bac192416d975e1f6c2788ba316fd02160b68085053600541f88079042a1fda14dc2df02da021414d83011afe2204196853d19c6454c29087710afe1a5a196c5b50c322ab2180cbdb1892186461742df906a05b214dd28702db021400a83f102da0a6c03c9280853705b414d8667010a19e410a88170f0a00541f8807912222bea03cc32f04b242ac11185db00f2024c91a88ef0832191214dcbcb010a05b410a89db16ea0054622880d102e1d5c3c28adf053604648488b9885370bc40b7c2df0c5505b60428015060209ac19686670cf2205c3c283ad02da05bc4888c1282db199c33c880d10161d840ff8bdb18921dac3ab88b905c2199c2e2834706821ee492482fd053605b44088744875b02143338679102e1e14406876b07e2005430189fb13d6016c8d4432d865a31145e5432d865a2d8c1d68bca865b02145ba4301810a06bc33c88170f0a0854567836515f50ba612f88ee835f198c33381ae810b119c042869a835f085457041918e0208543d84085810a0ba41f8860703220cb432f8301094606ba196cc45010a20342fb8689065a285c380432d83220ba41f88607065a0c020c8c8930cc602146f0839b05d231141f885f7101a))))) (q (q (q (ReplayFast.packedGroup 6 0x449436a908b05960b54752413f81be3d0c7a3806900aa04fc78280e508ba3d141fa83f700fe03244a18ab6827f0134097c0f9025d03960728f4b0386037c7a1804d1e8e01a400b8009071a0fd41fb84771e9a392444680d3018e0a4480b8f1d01f6067468d910b04b600aa072c05501ca3c1407c80df1e860134097c157025d03967a38f4900d2053472480e5027d053606f8f4307ee01a209fc3db027d039600b80e4827f034c22f854d24cd037e06f813f1e963d247a3814d1e0a153403483db00aa005c412871b20621c943758501195e39240b083fd1e9a0f4c0fb414d8012055c0df80b103da0534724413f859a137c7828f47002e04fc724414d802e06340d28c991d4904062e1843d1e9901a603481011e863d24724813387ca183a095c4ab1c91036e8878f1c80d3013402a881a80cf23cc4b54055802e12e402a8f471e92036c034812b1c92034c03384fb0e1a0562033c14d071a133c02a8f47025639240698f4901b6019c7828069002e369c2a68f4b08ee2d4481a81331e3a209481881598dd64a3a099c04d00f6067407d90bd026505360958e4900aa3d1c0338f05002e3d0c09fccaf0dca039687880e48257036c080c009095501a600483dd07d63d0c724804d00d1019e06d8f4900aa3d1c004810107ba0fa41f58f431e9a3924267815900cd04067a480551e8e036c00b84df1e9615340ab896681cb209406fc2791e39036e15783d30f8a16bc7a6408b995e10b41c28fef0dcd015602a8d0e80cb0024234849e80ab0154004863680ab0024235922c808f209478e402fa02e3c1200bc02f002e3d1c1fd80e4802f005c0a58425002e011c76790950092069413a8e4900ca052c0048055037e2f9c095855303d9019600b80091b4e36a4032808b1d9d01960a58275034a425422780df214901562aa8e48808f022c724403988560f0200bc0171e86052c0048047005f39240178f48802f052c004801707b60f840368e48802f3a9421d839b08fa005c01c8055017a0dbc0328ffc80ab0324724804f0876052c1b7805504d61fac37c87210fb2152406d81f281bf06fc2aa40db86ee0dfc13587eb0de23d040648da71b52036c150827f0d55036e7a080cf00e2052c06d405582960dbc7a080c91c92013c0678071001201540c68ae50de20b6414880db8f2a06dc0d98f05038a3c7202ac14b06de3d040648e49009e10ec06780710012036c3d082d905221e5402a81b703663d2c78291dd1e39036e3ec8549098101967a0807b00fa01fc4898f1d1e72114c18a88a08073005c79d8ea5007210ec37a908a807339243748b070e99005e752843b0076019400b80451d9e036c7a6858101be3cec94f908b00721bd400983aa81bf10ec01d80c901be1e341d884c31e9103960a580b281bf10ec067814b0dea1e945728485031a063c2a4813f1e39036e0a5800907fa01b2032c14b00c90326230845f1e9e11ec7a540658012019205cc43b082102ce004806c8117054c7a4402f8aaa054c2058ece8013022c01780b30172002405b8df31e76037c724842f019209dc46240d788ba3d12064c00901be392426f8554805f10ac00480e71e8e10cc7a2843b23a23d0a004c0e71e8e3d2c017800880bf3d2c017c54d1e9100260738f471e96117c01780c91e8a0e540728ea501ae036c7248f3b05320a4c02f8f4f1e721e941a686e9088e3d0c583800881cb3d2c0738f4708be040437c872100be0392080cf4b005e09bc0648f4501ce3d1c22f80e5072a10bc14c829300be3d3c79c87a5069a1ba4215874d057e0c4a064c0e71e8e117c06487a50f461ba493b9125020203960728f3a820310bc0738f47052e0a641498f411e9e3ce406c8ea5029a3d0c0c5810104dd053620a8ae50a1e063429b8f1c82031dd43a640c9885e039c7a380c9090a10cc75280db1dea3cea017c02f01170364752405f885e039c77a8f46805f039c7a38f4b08be10bc0648071005e3c1402881b908ad00be03880e71e8e3d2c22f842f019202e405b80b301be16ec7248f3b009e00bc23c814d00aa3c747a0808b0402017a045c1011c9200bc79d842f01ce3d1c0648775091a1d3c37386ef224a1c8404583c708b112360a581c488f300bc21780e71e8e032437287a100be12141e3877508b310ec7a7818b1e85115e3ca87a1090a11562158433030510be0738f471e920fac137c0df1c91060e7ff8f448117022c044826f031a060c79c441d9ada35ac3554345835a09148b04087867a021a0f5c5a908f24892085c1eb068a125c133810a87672b2c552892b156e0ecc556428b8d2644f483f4087810e043480487550eae44e43bf828b16e5021e04a8337010e06b2202c3330c0a096435d855f08ea4004143419b8cd60d1c31741138a4e044c0cd88b887cf16fc2d78faa877f037c26d43bb80364a2a1dccbc9076f001c5da41b58a1e06d2071c08514b1000e00e80e30492007407186930006428c04140038812000a071c6931d6201a405c80e3211214121d9c4e904150eb63ab87af05e218ec8f2425f84be30ea1d3c0df1a3d0e26687880486d32d941b4824304763cf21b4ce570472392a1b2c6a108b10cb62c58239157d0a36146828f054e4322192c4031bb10c267bd8f51046e39b2180c6a30d420b5c8dd922305190bae8e28b1e85d3001c00a42e588ce447216fc6390bc2) (ReplayFast.packedGroup 6 0x5c004826b00760074021925b1c9217140fa829104a63ce40fd824b0e8a1ba4657804780ca3d1a01dc0271e86006423980351d9e004c78e80ef00223a947a48017001202640c688ad0e0e473c2e28337031a3c740048da7028607d41298f3917c23d041b88356804f00440268ea4803300240fa9041006a3b3c7a480111d4a11cc78a8f43098600fc0098f1d01de005c12e8f3900320474383874103f6020200cc0111d4a00240c68019013200745924019806a3b3c00980111d4a063412e8f391e9211cc78a8f43098601fc26b841f0032195c91a824d0086024c79d8b0704da293200cc25d0656360481d82ab06a21a8c79d825f1c2a038a009c0111d4a01fc00480471e9611cc0e480c70026063487990cf0032009c0838099012e408c6ad844904a20cbc1558286802700ec7a38f4900223a940238f4b08e63c547a183dd006a3b3c261803f0392002403f80c7002e018478280ed115a1c1c38787410e3e3ffc820842b0752004c040819f03cd02062e28291062209741278f3880c3011c7a580111d4a067c8ee404780223a940cf804700223a94204803b1e8e00dc7a480351d9e34942238f4309ae130c50d404780223a94204803b1e8e00dc7a4854d08be00d47678017031a349421584471e8600fc26183dd008e12143d2878d0f2e0ec40428502808f00ec7a38f4900223a940c68409006e34942238f4307ba00d4767803f085645942a6845f02d6005c05180a101aa3cec05c827d1e0a3ce40fd86af0952065a01bce4901a600da01dc0111d4a067c8ed4011881200ec0578f4b038600240fa84731c923d2403f8035072a011c78e90411fe600440c686ad030a433c8ee8019020e09740b4866d0215011e06580351d9e063c1678061008e3d0a01dcf49006a3b3c00b80091b4e0e540348f43098602041fd8ff1014e02c478280cf1e3a00ec84640cfa08215bc03f81bd2202036c0b6825d169502060348471010200d47678da71e8e00440c6818f1e3a06f405c8f0501ba033c7a58fff20821b442a340cf819e117c02240dd830a036e1e5807f004a006408384b52081035e3588f4a8173477480f8d8b202902c60ae80b2815f39240658036814f11c424e4065888a3ffa01bcf491e8a00d47678e490062005c01b8c6d1e8d01567248f491e8e00d47678017006231b201bcf491c9200242348037093e00d47678031002e00246d38da90856111422084431d4a3d0c1f2805d01621b9c0c6818f224a3c748858d1321163cea01bce49001200dc1f98612806f15247a480351d9e00c400b8f4307ca130c4a94011802e004401b804700ca39243e8826b0102002402a8deb04e501960348010806f004400b80351d9e00dc7a38f491e8a10cc0328e4900d30024771406587d602c2008cf471e8600441ee8f4880233d1c7a18017006a3b3c7a48ae50dea1c2c06784c3115a004405c4061806a3b3c01b80170e7e02c202ace49002e3cec583883e809b00d46c1804b1a8d011e1ed838f0012011c02686131e8d013623e83db006a0f0c032404787b600242208a7100c9011603880351d9e005c00480ed037236ac1488496807729cc3834035808e01347a180171b4e36a401d802701fa03fc07d8f1d008a01a4724803500aa3d1c0538ac700c1029e23583f9205901560348e49007603ec78e804d1e86005c5638cae808b03fc07e8027009a3d0c7a48da71b520f6c1ee83e3014d00ee0268f431e92002401d83db07ca04aa01dc2791e3a3d240228549002e0024412871b20621c9437584fb0972015401d80170e9e04c4752406980120b12026c04d1c920fdc819404d808a01347a383f321c60402026c04d1d4a115400b8f4907d61d3c37787210dce449406580450a92121422e8f4500fe422c0648f3a809b3d2401d801701ba3d1c0268e4901a60fac03487a50dd24a3a026c04d00121bfa034c03b01ba3d1c00482631e9201142a480d307d601a2053cf471e9a11ac816408987ca3d2201dc03b01bd01a6215844701ae121201dc2cd00763d0c0c68045033a3c74034804680cb3d1c0328e4880d3005c0d880690aae3d2c412871321be49f42878fed1e8901a607981b1002e1fec7a38e49002e1b943a7806587d63d2201dc03b01960b34724404988d61da201dc03b008f102c782403b8076063402386f7011210ac21a8182808f005c0234045802e01a41ed80a7015e3d0c0228049031a019421584451d4a00ec05883fb1c91011e0ce9031008d02c63a780cb1815019605380650089012602280a7001201242228262809300240248055858a3922024c0a7008a11a403483db1d4a005c3a786e7224a002424f842b118a422c13582731e764814911404580923a9402a80450162012406f40b181f204c2024c0491e9a002402280b1015e01a47248f431e8a0e141ed8017019610d42c0900c8093029c1fc8068808b029c03483f91e8a02bc7a1806907b63d347a480db009201147528e49168e160480340db814e01a41fd8f051e8a02bc7a1806907b6015400b8e49006a039403086e521e2209406d40619c92005c5a3806081cb02bc7a18017031a099406fc1a51d4902be05383f300d1029e02a80df1e86013409780df1e8601a4053888d07ea3d32053cf0500d23d1c06f8f43027e03941ed8017015e029c24080c91e760fd41fb8f4d128639243d486e70dda)) (q (ReplayFast.packedGroup 6 0x242c012852105e606540b98a78813b0e7c307409b9576158c34885f5000e07448bd8ac88127495c534408b959202260428aba810329a46c18aa5042222c417087550eba1dec56586890cd62ab4253884b0c7a13b430785d3157e158455d407f810201fc55b4081868602045528d83021a1d62040caad029614740408e07159102061b08dd280ff45dc2988aac80f72b2c3e18689068601ec55f85d310720e4a03dc68906c21f0c54b8abb00f60204182807f154902062c382e1068619ac34481a70a523fa43809085065a1d8c17d407fa0b226d4296856680f71f0c54b8abb21c61f1441c85ab24ae12ec6b4810d07361cca034c33f05bd019e2578d830e6a078c81f84e280cb1c243818cb280c30cec20240318f5e1f04018405f895e02fa02ec99509da32ea02ac39123f9014610d8bc4809b183433485f905ba30c48424047a52e291410a8a66808b1aac3238322808714ac33b403f8e2206ba01ec611233d00ee25382da806b005436181428067086c0024031894e00f2017c337012a0d142b8402782e61ee200ec3431fd50066025881a802f074c14f8aba80271adc1784011802208fc11e8e7e80233e241208e5c801302dc15682ee800b00140048f4a800b004c7a1800507e6006402a4009803a10ac0098f43000a0fcc7a380111e8a10cc752804b002e006472480d30c423c741fa8f4d111a117400481c308ee031c26f8291005d007600b80191c9200141ed80351d9e00c40098f4307e63d1c069805d0dde1c8400892291e89004e7a4800507b600d476780191c9200c40088f45002e0e14261808b1e8e0fe40198f4c800b006472480051e8602240028f43003200447a280351d9e005c0048f4909ae130c4b2816909c2004c215801d085a126c7a3401d88561b340ee817d18b1004e00b8035000a135c7678f431e92130c4b2801902d205140a380111e8a004c7a583851c9200c41d487890e3e1e1c37782b90e9e3c7484b8ea4802700147a180191c9200d4767801709be13640b48f4909aa130c1f28964800b009c00c8e49003a3d1c06980111e8a004c0c58f4f08ca0e3401a8ecf0062005c004842b1e920fac02e86ef0e421e6c2428f3b0a9a3d2c0e184df08ee2d440b49223000a019a013c0351b060f0200ec00908d612746d48da7001200fc752846b00223d14009818b1e9e119401a8ecf0856112c00e8f0509be3d2c25085490ab6009c78e81a12291009e077818f03690076004803f1d4a11ac0088f450026062c7a7846501ae006472480cb006a3b3c0188017037201144008f1d0e26063c9584013803239240048f4d00263d1c7fb803b1e0a00fc752801d006a3b3c0768f4d111a00647248011002e00243a786e521e2450c41291e703723c747a08f4b171221f4236802712860014546403f889a379a01dcff708d63d3444680351d9e0064724803100223d1403b8017001206fc26f801d04ce3d2c3e2829108c600ec7a081bb007e02b479d894301a21f2201fcf411e963d3c2ee86b30ade31c41748c68807711ac7a6888d0032004400480f71c3a37e42ee88f3128615bc54640139e9a00d476780191c9200c40088f45002e117406983ed00ba1bbc39080131e0a137c02f848a8027005c00c8e491e9a0fb401a8ecf0062034c02e86e521e21ba423e888d001204d4400882503723c747a58477092e05a4009401980d23d2400c8f4700223d1401a8ecf002e3d0c01f838507ba10b426183a90f1e1c3401d83fd1e9a119c27f403b806a3b3c7a180111e8a00647a3842d1e92130c1ee803b043a313201dc03509ad00662008f4907f600d476780171e86130c01d80191e0a057479584d71d4a245c8a4818f1e3900667a48f4307f6006401a8ecf01da01440088f45070a00fc03b80470d921c4c021404780223d141c28435006a3b3c261803f008e08341d74047806a3b3c3c490f100871d2406b403b80760774363403b87f602ca01bc32117b9009e004807b171200446a088f2803b0fbc7a440199d623a92009c0c11e8e3924069804f001200647a081b70026032491182c31e71004e00b80128033005c6fc8013928624aa008c0111d4a004c7a184471ffd004e01b818d003a004c78e80191e9600d476780ef00223a947a48017115a009c383403780223a9400e804300323d2c7a480351d9e005c0048099088a111c7a38f4307ba153426184fb006a3b3c3db8027a1e21d2401d401d80323d2c0088ea5081200dc0234019806a004475280091b4e36a400e8449004e025400c81c3214a137c0b4403b88523c1200cc01d00223a940138093012a00d47678f49088e3d0c261803f088a3d1c1ee84d7089210ac00c80131e3a03bc00b8395007622b4500870f07fa1c7c7a68581076100ee7a18f491e8e0f7421580730012369c6d481c3214a05747828051036200ec1fe90e7216a3cec1738f4e807700d47678f491e86130c26b8f4d0b022fbc0b98ca2804f00d40088ea5003a111c26b8f4300123b3c0098f1d01de10ac2228f47004e025c0c684491b4e36a40d485590e12005c7a488ad081a1bac6578e49007e0f74261870f0e3e0ea41c383b10e0e027429784090b0616047a6853b07fa05e405881b11e09009e01a8ecf1e92130c01f83dd002e010c7248caf0dce1c1494283b0803b11cc0088ea5001200748ec809a803b009c7a180111d4a) (ReplayFast.packedGroup 6 0x32a008c0111a1d0146014801b8c0a15dc00d40119b06047c00883b5095e17445d1807d0636014433d407d8c0a008403e80bd015e02da028c0110c0a0ed45d1801b84ae02da008c01b03d22e8c82c801107e2006c0008e55181e0e6c1f880010f960f4c68285af1ad20242008c01b000241645d183f100220ed41cd84af0ba2016c91d88ef246a091412a83d30aa2341467f861d058e16bc2df86c51ebe0144562401b80220ed425785d100b6037c46c8d8320b22e8c1f880110736033c02d84af0cbe0f4c068801b07ea1a843d685af013d03465d1842707e219c406840df876a1fb433d40d18a220c1c7c5849304261f8a048cbb719da3354681819b1809009601592351e7d00461fb83f507a641645d183f10022009401080bd03ae280c114835d0f5a0dac5a38866804b2e8c82c83cf0022034425785d1012212bc2e883b5246a009412a86310651034684490d31a6a36ec1424011a0b22e8c1f883cf07a6189c1fb83f5095e07340e584e30ce20b1c0088ac8819f1a4c3488ba31a1e109c041835700020f4c1fb826080371c7400d8190819706ac81340c78b821f1204dc09b1a0902de2f682830be101b691c802a80bb0f6430740118442434400840598e7a4344143400180ce000435f866f0d0216f40658e0f0606084c30780c700b228bc6ec806d1c5601ac25e80b70036089c06782311dc23b741ee8ede80b31afc33786810b7a383c18183d50cba03442c98059095e138c6c1843707760f5c2578129003e03f455c82f30ada02c439c856b178d016606386bf0cde1a042de860f1c1e0c0c09680df00b2017471d40df9c1e0c0c4ca40d1818e1afc33786811c1e0c0c068812d08fe19742c980d481a341cc70740c79c1e0c0c0868d831ce1000606886bf0f5a0abc00040998426217a000c0d10d7e1eb41fe80cb01a2026406f8e0f0d7e0c0c096837901c60dd43d685ab0ce2197423f80e5018e490c11790f5045608b483c83970036081c06080c5098a12948e58dd500024874934872301de1244229839b24ca1d6c3ae87470ef640942658b1e81df472c09683c90c12141c2c289c115ce3d4c58640e58196383c04c8303025a0de41ba80e481db17f45da40e5818e08bc115822d054a0be400d81f081c7383c18186bf0f5a04b41bc83fd07ea0fe423f83cf079a19740639243045e08ac1168a7b0036081c05b84c5012e1cec6ea9041054a16140008b1081bf383c0658303025a02640688e0f0d7e038c3d683fd01bd038e11790f5056a0c6204cc0cb1c1e0c0c0868d83062d025e04b809900b60be206fc379018d035e1f5860e819f3b4c76a83dd1da1032e06580ce81ab104c08184b68197078c35f86cf1c1e0c0c06a80df0cba183c06584f301b9032e06580d712d20a7a06fc2131329035635f86cf0c1e383c181845b09320f0406e80d512ea252c4bf40d58d9e126422d860f09e6037c65d8c7d24ba035206fc60f0782252c1098c9281bb084c67540cf819e036e1098cf681af032c4b481d281ab1b3c21583a108b612641e08fba81a31afc33885c10d01033e067820f04262cfa067c8e50b56084c5da80d5019e034206ac36d1c1d034668082951926086c64d8cfb0276103c66940cf8d7e19744b4857b2082020a065d1af0d0d032608c89d88007000c5e340c78a2608f42b440bf953e019a05cc2331cc5027e64d8d05013640943cf8c9d09fa338204dcc9519aa33f416e8d028127084c033408b960e019a044c4eb0be501ee564801380260222033c087002626d40338ab70a4e01ec0868acb0d12026c049408781162b2a009ca6915961a2400987c300f60434033883924ad004e03d810d00ce2adc04f8a7914d2021c49580130eaa1d7c89c88171fce2b2440f8a87066a02fc55280b9068e2b2a05cc07b021a24ac40f8a87241e2b0c35f80b905c631ac52b8d0f0f5a1ed41928686817f021c4958067156e027c53c82e3106e2ab2043c067156e01ec086809f02462a948c18ac90e1229a453c868f00261d543ab91390efe4364543833d010e3f2c92b836304e2295a05cc067156e13a427980b91549027e03d810d00ce2adc04f8a87159629a445883430eaa3f5470b8aac81732e8c307409f80ce027c19886931b322b2456580bf083602e46bc40bf80ce027c34983311b322b2403d8ab7024624ac1e880b9901a1d5c03d810d017d0206350822480f7360c0338aa50e1201ec564841b14d23f3c4068081152e2aec3e183a5098d02060168aba80f701ec86c8067154a24ac08b83b280f72b2c5528a87017202045438a6900f62aec2c8821514ad02fe4588a68817326d408c91a514d10206565808121b2022e5438067156e2ab4298917714d10206307892b154a045c0338ab709ca2b2c1058aac80cf01fc05c8067150e29a456489b5159602042a0810d011502e65658067150e29a433583430d7a01fc4da8541154a360c2bc810d0c9d02ce19b810881630e54238926b0fbd02be2b785de815b181412340a78ade1142051c10d2349022e6c18aa4810329a417088b103fe1d547ea876121d202048aa407f80fe2b2a040c5ab0a5e182c3358343208a0bf410c81350b160d2c55f407f80ce2a1c534807f03ba24aa033c1e300ce07a44954067936a022c040810d029604b453488b10eba1cb410b865d10ca19c491087351a1e019c0948543155a))) (q (q (ReplayFast.packedGroup 6 0x43402f802d00560212038c0830f8200dc316866700fe0104443403d8972020c03e805506c201c403c803c80e301dc03987c11a8a1e744748071119d020e431887880ff01cc03b888b108a148428c406d80fa01541b0860504b201b435d407d806e01541b0801480ab00dc02a88c280e301dc03885fd087d017e86b88a8807b1f043b5807300ee017c86b803c80bf1dac86b88a280ab001c47f403d9a8a229201dc12d0cbe4a0a01bc03b006e21e201dc20f0076021a01bc03700e601dc038805f11ee215c01e88e31a8a1f1c3978198807b242401e805f11fa1af401b80550069017e01e88fb00be016c48486bd0cba050a02fc9090d7a017c03b807510da1fd43f987710f1601f403f8521231501fe484865d007601cc03b8075117623a418e8d87114a14b42cc88ce80fb01cc03b88ed0a42351428b865b11bd01b620c85ee807b017c293803b121200dc037807300ee01c46aa806d11ee23246a7872b0e521cb40cb9049209e00f43c184a5094e145c19788e30a5e19c4271889b2292044c45883671086043415e84d7028a0a3c1c6804b004901b603980771a9e1ca48278d7d11e1017e4298037921200ec01b807300ee23ec461890f11e235f4298878b106643a444a403d80e601d489c803d117623dc18e88a4807b44e4827807300ee01d46be8519063e22d2015c02b09a5003e046808f012a05fc0c08259215600f402880a7001d00de03f83370ea200dc35e805f00d900de03b807100ea1a4c85980371a8601f46a54037a1662f343498095229e00dc1348083018a473a03fc879041e01fa03ed167051501b632e915b12d23554470852911ad01560c490b280770004484401f805a015400f804d167201b4026803b00fa0dcc307407d80fa1aa4584407d8a4a16cc0ba406d809a00b458a805500c700b400f402b8caa12cc2588051084202cc0154055807600b438480551966264c0368c4f0eda018a036c02d00aa32cc01d89930e1217f430780638b66022202ac03b00c6015401d860f00c600b407584a71909018e016887300da16cc031406d8076183a031c70902e9015643a84c8807700ec2fe80550e12018c0a4914080c72f2c66387090bfa0e94312859e80ab015401d85fd010a01340208d0f07a6360c1cd810d213e2d148d28ada80ab00ec2fe8007010a013402a80411a1e0f4c1cd909f15f101560038c49000e30a4384803b0bfa001c8ea8c368077001c01682e9010a013402a8c2118362bcc5b48011182e139c6bc880b1faa00ec2918e17183100ee3028337183214c401d86570dbd01560168085009a01540208b1915a2028c6c1405580aa00b403185cf005a01b463c8b810b5a0d0c826853118e501b601684e71af220543c8806d1b262e0a036c4e722e1018e016804d162a0ba42b78055005a1814031837b0bf631f46bc803b1909018e384802d0b9e17ec87f4055805a323a026c26b002d010625784d300aa01f425784d10082048402640558082004447c805b095e049c26886050242029c37d404d80b615b402682ec808301f400890592066017c020830d002a26841ab851108161962020c4af09a20e3403e84af09a201b4008865f00c6010402a40638022018c11a83c480c7102c257805b11f2049c09089010056134400880911ff218fc0314091895e016c47c81270242240401581df09a20044811900f00c7018c486407d895e1344090805b11f2049c82c807d012248f401291ab06a6078c6cf8d60812312bc1c684d080fb1bcc1c6802480db416425786490d221a4c820808323560d5c21c84e303c6433202fc011095e197c000805f0d261a6432983570f5a02c4041405f9a1e41646c184af0ce20e34090800100b623e409380110cbe00d435e923900da0094104857100a901362bb80ac806b016c3da801f8022116a00dc1511f3900461e98d0f077a00445d1809f0036007c003804d1b06043409480fd01f600d440e8d810bca0d7c048404d895e134c0908d0f077a0ed45d1803500a201f459e4035813e006c00f800700220b1c30e830b07cd007e68783bd076a2e8c02d84af003e181401a84d3024201f4053805f04ae0d6c2f88475200209d414740358036007c40e8d0f077a0ed40088ba300b612bc01a8259084223bc32b864b06a60ca40e28c0c806b027c5d184af07e228dc66a8c050fde3d4a00fc09f19fe343c332927308ce007c5d18c9b073619e440687dd0b6d007e687801b077a004406784af0cbe360c360846f003e04a41a784dd1571007e0f1801b813e2e8c00f80350036005404d401f803e027c008830d1a1e2e8c25c80af009a006e6c18d0f077a0ed45d1812100fa006c02f40af8a920f6c00a83ff058e187427c87970f4a109c7cd83f307ee3e8473480d308ba122a026cd830022343c1de812901f6021407e8d8103a900d66c180111a1e0ef409480fb01fa027c5d18855006a36043ea83f1187a265c51b85a5180900d62e6801519fa341464a804d1a05007e04f805b0cbe00d4057809f1a1e0e6c00f8ba30bca34140d585af1ad1007e6878011077a0ed425787ef17921a2c34788b10eae007c3bf8c471822341c91a862a815f027c0088ba3095e02bc2f28c95176e33b417085250fde409c3468cd4815f33ac4ca8bb509ea1efa04fcd0f00220004010c67107ea0c14342401f8042007c03640918862) (ReplayFast.packedGroup 6 0x340200ec011001d001e0038063002d001e003807d003e005c1748007005a24c45c68c9f183e19e41a188170f0a00745808be8803f01fc003807d003e203c026407f8bfa0e94294814902ed011602287088063146c273803080fb16d4043407b976230e44148cf880c32a843eb8663196e05c42d886e11026202c5f787730ec20bac07a905500c2208203cc607008900ae02d802a8027004c804400d801a0352036c00d016101a6006858c80cb003414e405f801a25a202ec00d23e9014600690bc808b00347164043801a0822015c00d0d55009e2359144803f31144348678801f002c30785b3003e311440687af001e0e8c10f400f8c1e002c2d9801f188a202c7ea880d0ed61f74331802d004e00ac0218015008a246c4448b810c0a4a74034800f16b10116307800b0b66007c6338042803f00ac005801f005a0f0430785b3071219f4406880f008a31fc026c5fd09fa087a022c7570b422e3c8ae8976803f002c0f2801e8087183c00585b3004e087c0158c2909d60e8c3bd88151c32377c5bc402b801600b422d400b976a013401380390016010459f401d87161b72005c0270c1e0074005803913b20a245ca400b8296010c61488bf16de30fc27582e1008a40bc406880b0222046c3d7876100561f54924882b151207e40dc800a805713ac022880b1faa203461f86890056087c28e86fd0e01002e10f9093073a002a021c017002a181419b80510faa010c022880d102e1dac3c28363057a0a1c1228b7316ba20a4603405180860114406880b102e3f540158b95105232fa015c7af002a173410f82590c0a129c28e859b0062325c5c382d3080e35d200ec0270c1e1df402f801d128a200c8958958803b011440b8785003a30a44888b94803b01144068757003a45743bb40278c1e009c0158051000e017402fcbb913321e0465f405d800e1df4022880d0eae017c344866300ba17246a981e30e110176003877d000e0114406875700be078c02e405f9ce201e4458810f228d01760038045101a1c2400e805e80a300ac00386750c1e019427b8051128a043402e81fe80cb1b6c1db40459af230aa01eccbb22be28d2015c60f000e00f40ed81e90055010e2758cba807b07a400385cd004e076c33a860f0f2612bc6c1810d007a13c481783b8807b2eac2f18564804f00f400380270c1e010c0328bb9008a2af2032c60f00ca009c01e80430cea0ee430784f10a1235e2032c60f004e00f4021800715662eac022c5b90ecd010e003802b80562acc2dc8064805700ac0038045154216e40214045800e1ae451a403d83b6009c0038675230a10f42e1803c804f078c3608333000e119c0138bb905c2199c835810d03c201141f8402780f6119c3608333000e01f41f880731fba087c03f8c4503fe20343ab876b004e0434269806c80ff01ec03e821f0a42001c93987fd05c901f6233800713b228cc1708c45101a202c7ea83f10ed6198c360807313ce087c3e687b3068e0d042ea850c80f70034475407991622e52007d0ab0c52003a039c00d0b3101167ee84d28073021461d80390ff207fc08680850072360c0f0403988ce319a007c01504b21814197832700f2088c00783f0801b01cc01c80450d4e1a7c32e86a5059a01ec1e9800c80f701141fe8072801b16bc00640738cba12b421e807b008a01cc30a80390d4e1a7c352800c80e7183c01c865d00fa12b421e8e1307ba388a01cc65d0b8e01141fe80391bba01cc714407d808a197c545407b8cba170c32e848880ef0f74307407581922e52022c65d00f601dc03a865d00fa01fc68b80451f2234c203fc65d048608dc7c88db480fb00e403a80770cba368c0228f911bc501de03a80390cba16fc2d78d311bc636d411b807a80eb00e4353865d0d4a01d42df85af045e34c46f18077050e08f452b40778072378c1368dca80eb01dc03a859d1a6208f4033407780ea00e42ce8de280eb00e40398d1d0cba090403d4073847e019a006c00d0839011601c823b0472347201cc045007219742e1843d00e901161e980728073011403b82b30d4a1a9c07891bb00e60aac3988d09027a04141e98038808b0acc35280730c86011465a8ffc808b19741838de90c861a9c320869f0d4a005428880450e7a48949554077a3761974183891f008e346443083431bd100e632e801704d6197c30785c3087a37ec7118d511a620c3c1f0814b1c26214401c82c880e719742df865d0b5e01cc03ac3791bf501ce32e85af194101c667d860d1a0101be35c811917562acc81c8ce680cb0194515406d9012064a02fc04d164500ae275802a80ab1c24233921d0175010e51a8043197501466c1877c807b19d434e4037865e17640618497053500be3f28eb4805713c4659400b8016293a00ec1170759004e086802e801700dc009890f006e015400e880d112a199c33c85b500fa05c4481856f001620bc3bf91550152182c6b18870801722bc03a8055112a00dc833801d101a199c33c876321f608e4050800b015600ac8ce821511a100ae03a803700aa225400e880d0cce19e4833876321f608e442e401d80fa020c0158223215600f401b805f07e2023c038807d00aa0d8402882bd065e0964036860b055a071c32b80a5230e221c00e88e280bf01f402a836100f100ae01e80830ed61d5c03e803700de435c451887f1162)) (q (ReplayFast.packedGroup 6 0x1e00280010016005c00d800306fa1574297800700262182003c60700de001a00dc0050016005c007800100860efc01c805702c6018401d8043003a007c2ce80670612006c08c8062803b30045168115043d005e002800106fa01cc00b400b800a00041be805f002d00261c18c93013a32ea001c00101ce012400280e70002010c1be846b002e04e4039804b000600aa000c04d00aa1a8c02880170012015c03480650002002c1aa8259232234f2005c04d00aa014400b80010012019403480570d461a84311801d006e03641474001800a009c004800b0096013402a805100ae059c00b80010105009e002804d00aa0144004800b00ae058c0b3801700ea018c000898f0232360c01d4009800a005c02680550d461a8400582ff02c6057c013807b00f20024014819f00fd00a60d6808f082d009e0268055002e0004002800b02c6005c02680550d461a8417f815f0052067c04781cf03b2009c02680550d461a8417f841703d621ba014c04d00aa1a8c350828f002d009e026856f030d006e71d8ee1046e3b52009c04722ee0172005c03f0009000635186a10e7a0a1c1548000800b016c35086a3000a002c39e8013050e01ec3a981048027001400d8205000a016410f8011006a002c4db8531045a03142a3804100663dda005c0c1000a006c2ce822c800b006c00283fd00d5001603880050052002c01a8026800b01c4002805b0d423ac4211800f006a016c350801b0382002c03e8013005a021401e806705823dc203ec03500b61a8400d81c11d620d9404c806680e3006c1d3806b8116001602d8035001e0014038800b00fa00a41e0804100d600d402b407d80f601f2002c08700ce001410d8660810f019c02c80da80230044033405980860162019c1d3006501f60708eb100f900a6014807701ae3982014cf9500523992042c09d002632ca041c36900cd0006000817a806f000401b40818002213203fc001010101f6000830080f70004159407980023ff203ac00105a101c600080e880df000419c406b80021642034c0010185019600085d880c70004066406180020ac202ec001123d001e8ad800680b7385400340598d96001a02bc0010f790156340800680a31af4003404d8cde001a025c00106ad01160008c3a808716f4003404180020b5a01fc001060900f60008c368067000412f4031a442001a005c067001600461098d008017019c10980070002019c008801b0b7a00c47d0800b041e30ec59f835b00663dcc85582310502001419f8bbf1f1900ce00380110036083c59f86050b7a33dc1c08033176900c6003800100ce004400d85bd24a63dcc11892430009006e3e280068023001c000801b0cde1a0c35086a300223ac414680070002006c008866f1d621b347ce82d7136e00c400f800f16450046007800700361b2c7ce8e630b3a00140998f9303163e842c38011103602e40258f2f1d5a438437281368037031c003401180360044731401b859a0bd47738f0d029e3e72008c01b1e1a102c0088ee68077024c65d4039800207ba01ad0e3000d00060008006805b004c59c402585c219ac101400f801e001a008c1531f39003e6c18671001e004400084af18820c1403582490f8a17042c9859d0076010416b808a801f0044000802d001e1af422d857900e600d42a183570005003e000802d001e1fb408f8125095e359c33883d502ae138c01282b700a2343a012c4af0ce2055c2718001005a003c3f683d50f9e0f5c08f81251ace00941ab8bc70086151c02d80c1016a46ec04b8068801f04942578d67002219c401c800f06b2056c06340398022116a016c067005a058c871402d8002247c4db8861252e008601691768023004415787ac8023343c34c80110ce2000416b84af004215cc3e2805d0806022a010c699002219c4010800105ae12bc33f816507a6017405f40218002008468740078126001a018cead04ee3dca014c3e10c1d008e02b860e803f1394307400981820022007c023001d002605e8008803b194c03240138906183a007c029007d001e0038cfe801701c467b40078062007c007800b003a001c33a85af1a02004c6014031800e003c00e86750b5e340460181551875003e00b800f00160e6433a801d0b5e001c42788170b7e003c302800b06620164033830700f6239c5da400b803e00740078067000e1994018800b00722dbc5d88bb9007a16c4886881720d62d743c2816e807b0074033800702e22ec2005c00f003e1814003800b00221a440228031003a19d42d781ff0c6a27645ca80ed00de01e45c34031800e007c005801100ea00e40078691006201e41f84031800e007c005801100ea00e433a801d001e181402d805900ce01840378a31145616c410d84e70b7e3d72016c531043d007e033820f000e2cfa00ec00707a6002a00ac6050ade094c65a861b0575003e00a83f1003a2e8c007401d88ce001c00e801f005a4504680402d802a001c2958a34803f001c65d401da43a007c00a800724e6119c622880d005a00740038a33000e32e43ab915f0ffa4a62016c015000e002c2338c45101a2ed40038a350eae216c01e8ba31925004e622880d0ed61d5c0098140802b00540f1800700160054939802d04f62e8c02a402d843e001c67580070016119c00f8c45101a00540a0800700622e8c65d401f800e) (q (ReplayFast.packedGroup 3 0x1ec6fc82a704d60a4400a9193003a39ac72983df005e0bdc0068e3e803b014c06b8fbd1f5a3d9c7db81fd17b2175c232874b0f7600bc3a180230c2e0d24243401b9cb2035c7bf40199eaa035c72640178462019a009c0050012000402183bf000e0f042ce8e751eae004c03382371f01004e002800100860efc00383c10b2e00247df80030b3a3d5c1518fbb1cea034c02784610b0e0af40209005010201ec6fc8de504d600547d781fd23263ee45ec85d70e9600bc24387430692185a004c0010086001c004400b8d0e163c03b8534800f0014001800100860efc00780070ca2194c343858f00ee01b429a80190345) (ReplayFast.packedGroup 2 0x2001c00180db00cd000600080048007000c00840058b820012003c043000b00c449c8005000e0084008400780ce084c022400581ba019a001c093176a024c033821b008a0d0c0124001801e001400380030002010c1df85870782165c2ce8593001600240098019002e006c02090050102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32063 : (runProg 6 (evenMask 217) (s32063,get4 s32063 0) p32063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h56 h64 h80 h84 h90 h91 h99 h107 h108 h109 h110 h114 h120 h127
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u82 := (R u18 Z864 18)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s32063 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z830 1),Z4992,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1857,(R (R Z5569 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u62 Z2792 62),Z6580,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z247,(R Z4316 u91 91),Z247,Z247⟩,⟨Z1110,(R Z5117 u84 84),Z1110,Z1110⟩,⟨Z2032,(R (R Z5726 u109 109) u114 114),Z2032,Z2032⟩,⟨(R Z3118 u108 108),Z6884,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4684 u56 56) u114 114) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1367,Z5248,Z1367,Z1367⟩,⟨(R Z2267 u43 43),(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3386,(R Z7184 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z631,Z4866,Z631,Z631⟩,⟨Z1654,(R Z5454 u91 91),Z1654,Z1654⟩,⟨(R u18 Z2576 18),(R Z6220 u108 108),(R u18 Z2576 18),(R u18 Z2576 18)⟩,⟨Z3616,(R Z7708 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R Z5029 u109 109),Z940,Z940⟩,⟨(R Z1919 u109 109),(R Z5607 u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2874 u120 120),Z6680,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4380,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R (R Z5151 u84 84) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u120 120),(R Z5761 u109 109),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3201 126),Z6923,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z473,(R Z4751 u84 84),Z473,Z473⟩,⟨Z1487,Z5273,Z1487,Z1487⟩,⟨(R u62 Z2358 62),(R Z5990 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3443,(R Z7339 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4901 u56 56) u120 120),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1724,(R (R Z5483 u91 91) u109 109),Z1724,Z1724⟩,⟨(R u99 Z2655 99),Z6404,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3689,(R Z7762 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4036,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z986 18),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1951,(R Z5646 u127 127),Z1951,Z1951⟩,⟨(R u121 Z2950 121),(R Z6760 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4448 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1193,(R (R Z5186 u84 84) u127 127),Z1193,Z1193⟩,⟨Z2149,(R (R Z5783 u56 56) u120 120),Z2149,Z2149⟩,⟨(R u126 Z3306 126),(R Z7032 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4799 u91 91),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1559,(R (R Z5302 u114 114) u127 127),Z1559,Z1559⟩,⟨(R Z2427 u43 43),Z6052,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3517,(R Z7588 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4926,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1759 u114 114),(R (R Z5502 u91 91) u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6464,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3735,(R Z7833 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z165,(R Z4176 u84 84),Z165,Z165⟩,⟨Z1070,(R (R Z5092 u84 84) u91 91),Z1070,Z1070⟩,⟨(R u7 Z1987 7),(R Z5687 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,(R Z6840 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4579 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5221 u91 91) u127 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 (R u99 Z2235 99) 107),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3339,(R Z7124 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z583 80),Z4836,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1606,(R Z5427 u91 91),Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z6132 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,(R Z7643 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u80 Z799 80),Z4966,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1831,(R Z5524 u109 109),Z1831,Z1831⟩,⟨Z2746,Z6524,Z2746,Z2746⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z5001 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5580 u127 127),Z1871,Z1871⟩,⟨(R (R Z2821 u114 114) u120 120),Z6594,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨Z269,(R Z4332 u91 91),Z269,Z269⟩,⟨(R Z1125 u82 82),(R (R Z5126 u84 84) u127 127),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R Z2054 u56 56),(R (R Z5731 u109 109) u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6890,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4723 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5257 u127 127),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2302,(R (R (R Z5870 u56 56) u120 120) u127 127),Z2302,Z2302⟩,⟨Z3413,(R Z7244 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4882 u109 109) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u1 Z1677 1),(R Z5459 u91 91),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2614,Z6244,Z2614,Z2614⟩,⟨Z3632,Z7732,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5035 u109 109) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1923 u109 109),(R (R Z5614 u56 56) u120 120),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u57 Z2938 57),(R Z6694 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4399 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),(R (R Z5156 u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2100 57),(R Z5766 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3208 126),(R Z6988 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4764 u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1498,(R Z5285 u109 109),Z1498,Z1498⟩,⟨(R u62 Z2365 62),Z6008,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3451,Z7362,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z692 80),(R Z4907 u84 84),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1734,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1734,Z1734⟩,⟨Z2661,(R Z6412 u28 28),Z2661,Z2661⟩,⟨Z3696,(R Z7766 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4072,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z5060 u84 84),Z1044,Z1044⟩,⟨Z1960,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1960,Z1960⟩,⟨(R u121 Z2954 121),(R Z6808 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,(R Z4467 u127 127),Z334,Z334⟩,⟨Z1203,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1203,Z1203⟩,⟨(R Z2159 u58 58),(R Z5788 u127 127),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3319,Z7059,Z3319,Z3319⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R (R Z4810 u56 56) u91 91) u120 120),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1572,Z5308,Z1572,Z1572⟩,⟨Z2454,Z6068,Z2454,Z2454⟩,⟨Z3524,(R (R Z7593 u28 28) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),Z4933,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1763 u114 114),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2722,Z6484,Z2722,Z2722⟩,⟨Z3752,(R Z7845 u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4187 u84 84) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1075,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z1075,Z1075⟩,⟨(R u71 Z2007 71),(R (R Z5697 u114 114) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3029 57),(R Z6847 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4627 u109 109) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),Z5225,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,(R Z5839 u114 114),Z2255,Z2255⟩,⟨Z3353,(R (R Z7133 u28 28) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z596 u108 108),(R Z4843 u114 114),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u80 Z1635 80),(R Z5432 u91 91),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2518 57),Z6160,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,(R Z7663 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z803 80),Z4975,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1835,(R (R Z5539 u56 56) u120 120),Z1835,Z1835⟩,⟨Z2764,(R Z6534 u28 28),Z2764,Z2764⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u18 Z877 18),(R (R Z5009 u56 56) u120 120),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1885,(R (R Z5584 u56 56) u120 120),Z1885,Z1885⟩,⟨(R Z2848 u56 56),Z6620,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z291,(R (R Z4348 u91 91) u114 114),Z291,Z291⟩,⟨Z1129,(R Z5138 u84 84),Z1129,Z1129⟩,⟨Z2067,(R Z5739 u114 114),Z2067,Z2067⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6895,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4732 u127 127),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1447,Z5263,Z1447,Z1447⟩,⟨Z2313,Z5960,Z2313,Z2313⟩,⟨Z3422,(R Z7255 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z659,Z4887,Z659,Z659⟩,⟨(R u65 Z1694 65),(R (R Z5465 u91 91) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z6256 u28 28),Z2635,Z2635⟩,⟨Z3641,(R Z7739 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z971 18),(R Z5042 u114 114),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1927,(R Z5630 u109 109),Z1927,Z1927⟩,⟨(R u57 Z2942 57),Z6713,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4412 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z5770,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3230,Z7003,Z3230,Z3230⟩⟩,⟨⟨(R Z491 u90 90),(R Z4776 u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1536 126),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2404,Z6022,Z2404,Z2404⟩,⟨Z3488,(R Z7384 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4915 u84 84) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1738,(R (R Z5494 u91 91) u114 114),Z1738,Z1738⟩,⟨Z2675,(R Z6436 u108 108),Z2675,Z2675⟩,⟨Z3710,(R Z7783 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4108,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,(R Z5066 u84 84),Z1051,Z1051⟩,⟨(R Z1971 u110 110),(R (R Z5660 u56 56) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2959 121),Z6817,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4524 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,(R Z5211 u91 91),Z1210,Z1210⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z5824 u109 109) u114 114),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3323,Z7099,Z3323,Z3323⟩⟩,⟨⟨Z555,Z4816,Z555,Z555⟩,⟨Z1581,(R Z5312 u127 127),Z1581,Z1581⟩,⟨(R Z2475 u64 64),Z6094,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3547,(R Z7601 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z787 80),(R Z4955 u91 91),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u99 Z1797 99),Z5511,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2729,(R Z6494 u28 28),Z2729,Z2729⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4231 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1080,(R Z5105 u84 84),Z1080,Z1080⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5707 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6855,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5234 u127 127),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2259,(R (R Z5847 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3372,Z7147,Z3372,Z3372⟩⟩,⟨⟨Z606,(R Z4848 u127 127),Z606,Z606⟩,⟨(R u80 Z1642 80),(R Z5438 u91 91),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2547 121),Z6172,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,(R Z7689 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u80 Z808 80),Z4980,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1843 u35 35),Z5547,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2770,(R Z6550 u28 28),Z2770,Z2770⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5015 u114 114),Z917,Z917⟩,⟨Z1895,(R Z5600 u109 109),Z1895,Z1895⟩,⟨Z2863,(R Z6660 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z295,(R Z4364 u91 91),Z295,Z295⟩,⟨(R u7 Z1139 7),(R Z5146 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u120 120),(R Z5746 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3195 126),Z6899,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4745 u114 114),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1469 u30 30),(R Z5267 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2320,Z5980,Z2320,Z2320⟩,⟨Z3428,(R Z7283 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4893 u114 114) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2646,(R Z6280 u108 108),Z2646,Z2646⟩,⟨Z3665,(R (R Z7755 u28 28) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3976,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z977,(R (R Z5046 u114 114) u127 127),Z977,Z977⟩,⟨Z1936,(R Z5638 u114 114),Z1936,Z1936⟩,⟨(R u57 Z2946 57),Z6739,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4432,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R (R Z5179 u84 84) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z5775 u114 114),Z2136,Z2136⟩,⟨(R Z3234 u64 64),Z7026,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z505,Z4780,Z505,Z505⟩,⟨(R Z1547 u90 90),(R (R Z5295 u56 56) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2423 u43 43),Z6031,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3501,(R Z7568 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4920 u84 84) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R (R (R Z5498 u91 91) u114 114) u127 127),Z1749,Z1749⟩,⟨Z2686,Z6448,Z2686,Z2686⟩,⟨Z3727,(R Z7804 u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4131 u84 84) u91 91),Z161,Z161⟩,⟨Z1058,(R Z5071 u84 84),Z1058,Z1058⟩,⟨(R Z1976 u110 110),Z5670,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2963 121),Z6831,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4560 u109 109),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5216 u91 91) u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3328,Z7107,Z3328,Z3328⟩⟩,⟨⟨Z574,(R Z4832 u114 114),Z574,Z574⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5421 u91 91),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u80 Z2490 80),Z6120,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3566,(R Z7619 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u80 Z795 80),(R (R Z4960 u91 91) u114 114),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5517,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2738,Z6512,Z2738,Z2738⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4243 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u18 Z1089 18),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5712,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6870 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4648 u109 109) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1360,Z5242,Z1360,Z1360⟩,⟨(R Z2263 u43 43),(R (R Z5856 u114 114) u127 127),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3380,(R Z7163 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z621,Z4861,Z621,Z621⟩,⟨(R u80 Z1649 80),(R (R Z5442 u91 91) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2556 u114 114),(R Z6196 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3611,(R Z7695 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R Z4985 u114 114),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R u99 Z1850 99),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u62 Z2780 62),(R Z6560 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4995,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1860,(R (R (R Z5574 u56 56) u114 114) u120 120),Z1860,Z1860⟩,⟨(R u126 Z2806 126),Z6584,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z259,(R Z4320 u91 91),Z259,Z259⟩,⟨Z1116,(R Z5120 u84 84),Z1116,Z1116⟩,⟨Z2041,(R Z5728 u109 109),Z2041,Z2041⟩,⟨(R Z3120 u108 108),Z6885,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4699 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1439,(R Z5250 u109 109),Z1439,Z1439⟩,⟨Z2268,(R (R Z5862 u114 114) u127 127),Z2268,Z2268⟩,⟨Z3388,Z7185,Z3388,Z3388⟩⟩,⟨⟨Z646,(R Z4867 u127 127),Z646,Z646⟩,⟨Z1659,(R (R Z5456 u91 91) u109 109),Z1659,Z1659⟩,⟨(R u18 Z2579 18),Z6224,(R u18 Z2579 18),(R u18 Z2579 18)⟩,⟨Z3618,(R Z7719 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z942,(R (R Z5030 u109 109) u114 114),Z942,Z942⟩,⟨Z1920,Z5610,Z1920,Z1920⟩,⟨(R (R Z2875 u120 120) u127 127),Z6682,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z303 7),Z4383,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1148 7),(R Z5153 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u120 120),(R (R Z5762 u109 109) u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3203 126),(R Z6928 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z479,(R Z4754 u84 84),Z479,Z479⟩,⟨Z1495,(R (R Z5274 u56 56) u120 120),Z1495,Z1495⟩,⟨(R u62 Z2360 62),(R Z5992 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3445,(R Z7349 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z683,(R Z4903 u127 127),Z683,Z683⟩,⟨Z1726,(R (R Z5484 u91 91) u109 109),Z1726,Z1726⟩,⟨(R u99 Z2656 99),Z6406,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3690,(R (R Z7763 u28 28) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4047 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R Z5056 u127 127),Z989,Z989⟩,⟨Z1953,(R (R Z5647 u56 56) u120 120),Z1953,Z1953⟩,⟨(R u121 Z2951 121),Z6770,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4459 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1194,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1194,Z1194⟩,⟨Z2151,(R Z5785 u127 127),Z2151,Z2151⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7033 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4800 u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1560,(R (R Z5304 u56 56) u120 120),Z1560,Z1560⟩,⟨(R u107 Z2432 107),Z6056,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3519,(R Z7589 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4927,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1760,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1760,Z1760⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6472,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3737,(R Z7838 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z166,(R (R (R Z4179 u56 56) u84 84) u120 120),Z166,Z166⟩,⟨Z1072,(R (R (R Z5094 u84 84) u91 91) u109 109),Z1072,Z1072⟩,⟨(R u7 Z1992 7),Z5691,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),(R Z6843 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4587 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5222,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3341,Z7126,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z584 80),(R Z4837 u127 127),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5428 u56 56) u91 91) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6136,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R (R Z7648 u28 28) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u80 Z800 80),Z4969,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1832,Z5528,Z1832,Z1832⟩,⟨Z2757,Z6526,Z2757,Z2757⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5002,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1873,(R (R Z5581 u56 56) u120 120),Z1873,Z1873⟩,⟨Z2825,Z6596,Z2825,Z2825⟩⟩,⟨⟨Z270,(R (R Z4339 u91 91) u109 109),Z270,Z270⟩,⟨Z1126,(R Z5131 u84 84),Z1126,Z1126⟩,⟨(R Z2055 u56 56),(R Z5732 u114 114),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z436,(R (R Z4724 u56 56) u120 120),Z436,Z436⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5258,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2304,(R Z5871 u127 127),Z2304,Z2304⟩,⟨Z3415,(R Z7248 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z651 u109 109),(R Z4883 u114 114),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1678 1),(R Z5460 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2620,Z6248,Z2620,Z2620⟩,⟨Z3633,(R Z7735 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3880,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5036 u114 114),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1924,Z5615,Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R Z6700 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4408,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R Z5168 u84 84) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2102 57),(R (R Z5767 u109 109) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6992 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z488,(R (R (R Z4765 u56 56) u84 84) u120 120),Z488,Z488⟩,⟨Z1499,(R (R Z5286 u109 109) u114 114),Z1499,Z1499⟩,⟨(R u62 Z2367 62),Z6012,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3454,Z7364,Z3454,Z3454⟩⟩,⟨⟨Z695,(R Z4910 u84 84),Z695,Z695⟩,⟨Z1735,(R (R Z5488 u91 91) u114 114),Z1735,Z1735⟩,⟨Z2666,Z6416,Z2666,Z2666⟩,⟨Z3703,(R Z7768 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4084,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R Z5062 u84 84),Z1046,Z1046⟩,⟨Z1962,(R Z5652 u127 127),Z1962,Z1962⟩,⟨(R u121 Z2955 121),Z6809,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4468 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u56 56),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2161 u58 58),(R (R Z5817 u109 109) u114 114),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3320,(R Z7064 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z546,(R Z4811 u91 91),Z546,Z546⟩,⟨Z1574,(R Z5309 u127 127),Z1574,Z1574⟩,⟨Z2455,Z6080,Z2455,Z2455⟩,⟨Z3525,(R Z7594 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4934 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1764 u114 114),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2723,Z6486,Z2723,Z2723⟩,Z3753⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z4196 u91 91),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1076,(R (R Z5100 u84 84) u91 91),Z1076,Z1076⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5703,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3031 57),Z6848,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,(R (R Z4628 u109 109) u114 114),Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z5227 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,(R (R (R Z5840 u56 56) u114 114) u120 120),Z2256,Z2256⟩,⟨Z3355,Z7139,Z3355,Z3355⟩⟩,⟨⟨Z599,Z4845,Z599,Z599⟩,⟨Z1637,(R Z5433 u91 91),Z1637,Z1637⟩,⟨(R u57 Z2524 57),Z6162,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3591,(R Z7674 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4976 u56 56) u120 120),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1836,(R Z5543 u109 109),Z1836,Z1836⟩,⟨Z2766,(R Z6536 u28 28),Z2766,Z2766⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 (R u18 Z879 18) 26),Z5010,(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨Z1888,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1888,Z1888⟩,⟨(R Z2849 u56 56),Z6622,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z292,(R Z4356 u91 91),Z292,Z292⟩,⟨(R u7 Z1132 7),(R Z5141 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,(R (R (R Z5740 u56 56) u114 114) u120 120),Z2069,Z2069⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6896,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4733 u84 84),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1459,Z5264,Z1459,Z1459⟩,⟨Z2316,Z5964,Z2316,Z2316⟩,⟨Z3424,(R Z7261 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z661,(R Z4890 u114 114),Z661,Z661⟩,⟨(R u65 Z1695 65),(R Z5466 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u99 Z2642 99),Z6260,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3654,(R Z7743 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3885,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z973 18),(R Z5043 u114 114),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1928,(R (R Z5631 u109 109) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2943 57),(R Z6727 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4417 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z5172 u84 84) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R (R Z5771 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,(R Z7005 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R Z492 u90 90),Z4777,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u126 Z1541 126),(R (R Z5291 u109 109) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2411,Z6024,Z2411,Z2411⟩,⟨Z3491,(R Z7388 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z719 7),(R Z4917 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1739,(R (R Z5495 u91 91) u114 114),Z1739,Z1739⟩,⟨Z2680,Z6440,Z2680,Z2680⟩,⟨Z3713,(R Z7787 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4111 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,(R (R Z5067 u84 84) u114 114),Z1053,Z1053⟩,⟨(R Z1972 u110 110),Z5665,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2960 121),Z6821,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4529 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,(R Z5212 u91 91),Z1222,Z1222⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R (R (R Z5825 u56 56) u109 109) u114 114) u120 120),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3325,Z7102,Z3325,Z3325⟩⟩,⟨⟨Z561,(R Z4820 u114 114),Z561,Z561⟩,⟨Z1582,(R Z5418 u91 91),Z1582,Z1582⟩,⟨(R (R Z2477 u16 16) u64 64),Z6100,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3550,Z7603,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z788 80),(R Z4956 u91 91),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5513 u109 109),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2731,(R Z6496 u28 28),Z2731,Z2731⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4237,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u18 Z1082 18),(R (R Z5107 u84 84) u109 109),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u71 Z2018 71),(R Z5709 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6857,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4644 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,Z5236,Z1352,Z1352⟩,⟨Z2260,(R (R Z5850 u56 56) u120 120),Z2260,Z2260⟩,⟨Z3373,(R Z7148 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z609,(R Z4853 u114 114),Z609,Z609⟩,⟨Z1643,(R Z5439 u91 91),Z1643,Z1643⟩,⟨(R u121 Z2548 121),Z6184,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3608,(R Z7692 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u80 Z809 80),Z4981,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u99 Z1845 99),(R (R Z5548 u56 56) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2771,(R Z6552 u28 28),Z2771,Z2771⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R (R Z5018 u56 56) u120 120),Z926,Z926⟩,⟨Z1897,Z5601,Z1897,Z1897⟩,⟨Z2864,Z6664,Z2864,Z2864⟩⟩,⟨⟨Z296,(R (R Z4367 u91 91) u127 127),Z296,Z296⟩,⟨(R u7 Z1141 7),(R (R Z5147 u84 84) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2078,(R (R Z5747 u56 56) u120 120),Z2078,Z2078⟩,⟨(R u126 Z3197 126),Z6900,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4748 u56 56) u120 120),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1470 u30 30),(R Z5269 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2351 62),Z5984,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3430,(R Z7287 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4898 u56 56) u120 120),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1712,(R (R Z5472 u91 91) u127 127),Z1712,Z1712⟩,⟨(R u99 Z2647 99),Z6284,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3668,(R Z7758 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3984,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,Z5052,Z980,Z980⟩,⟨Z1937,(R (R (R Z5640 u56 56) u114 114) u120 120),Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R Z6744 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4439 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1177,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z1177,Z1177⟩,⟨Z2140,(R (R (R Z5776 u56 56) u114 114) u120 120),Z2140,Z2140⟩,⟨(R Z3235 u64 64),(R Z7027 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z514,(R (R Z4781 u56 56) u120 120),Z514,Z514⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨(R Z2424 u43 43),Z6032,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),(R Z4922 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1751,(R Z5499 u91 91),Z1751,Z1751⟩,⟨(R Z2689 u56 56),Z6452,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3729,(R Z7808 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z162,(R Z4152 u84 84),Z162,Z162⟩,⟨Z1060,(R (R Z5072 u84 84) u127 127),Z1060,Z1060⟩,⟨Z1977,(R Z5671 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z6837,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4564,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5217 u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 (R u99 Z2230 99) 107),(R (R (R Z5832 u56 56) u109 109) u120 120),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3331,(R Z7114 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z575,Z4833,Z575,Z575⟩,⟨(R Z1603 u127 127),(R (R Z5423 u91 91) u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u80 Z2500 80),Z6124,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3568,(R Z7627 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u80 Z796 80),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1818,(R (R Z5518 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2740,Z6516,Z2740,Z2740⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R (R Z5114 u84 84) u127 127),Z1104,Z1104⟩,⟨(R u71 Z2023 71),Z5713,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6874 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4663 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R (R Z5244 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2264 u43 43),(R (R (R Z5857 u56 56) u114 114) u120 120),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3382,(R Z7167 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z623,(R Z4862 u114 114),Z623,Z623⟩,⟨Z1650,(R (R Z5448 u91 91) u114 114),Z1650,Z1650⟩,⟨Z2561,Z6200,Z2561,Z2561⟩,⟨Z3613,(R Z7701 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R (R Z4988 u56 56) u120 120),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R u99 Z1851 99),(R (R Z5565 u109 109) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u62 Z2781 62),(R Z6562 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z4996 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1863,(R Z5575 u114 114),Z1863,Z1863⟩,⟨(R u126 Z2807 126),(R Z6588 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z267,(R Z4328 u91 91),Z267,Z267⟩,⟨(R Z1123 u82 82),(R (R Z5121 u84 84) u114 114),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨Z2052,(R (R (R Z5729 u56 56) u109 109) u120 120),Z2052,Z2052⟩,⟨(R Z3121 u108 108),Z6888,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4711 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5254,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2299,(R (R Z5866 u56 56) u120 120),Z2299,Z2299⟩,⟨Z3390,(R Z7217 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4877 u109 109) u114 114),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1666 1),(R Z5457 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u58 58),Z6226,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3619,(R Z7723 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R (R (R Z5033 u56 56) u109 109) u120 120),Z943,Z943⟩,⟨(R Z1921 u109 109),(R Z5611 u114 114),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6688,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4391 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z5764 u109 109),Z2083,Z2083⟩,⟨(R u126 Z3204 126),(R Z6961 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z481,(R Z4758 u84 84),Z481,Z481⟩,⟨Z1496,Z5275,Z1496,Z1496⟩,⟨(R u62 Z2362 62),Z5996,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3446,(R Z7353 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u80 Z689 80),(R Z4904 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1729,(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),Z1729,Z1729⟩,⟨(R u99 Z2658 99),Z6408,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3691,(R (R Z7764 u28 28) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4063 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R (R Z5058 u84 84) u91 91),Z1023,Z1023⟩,⟨Z1954,(R Z5649 u127 127),Z1954,Z1954⟩,⟨(R u121 Z2952 121),(R Z6775 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4460 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1196,(R Z5188 u84 84),Z1196,Z1196⟩,⟨Z2154,(R (R Z5786 u56 56) u120 120),Z2154,Z2154⟩,⟨Z3317,(R Z7049 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4807 u91 91) u114 114),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1563,(R Z5306 u127 127),Z1563,Z1563⟩,⟨(R u107 Z2434 107),Z6060,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3521,(R Z7591 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),(R Z4929 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1761 u114 114),(R Z5504 u91 91),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2719,Z6476,Z2719,Z2719⟩,⟨Z3739,(R Z7839 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1073,(R (R Z5095 u84 84) u91 91),Z1073,Z1073⟩,⟨(R u7 Z1993 7),(R (R (R Z5695 u56 56) u114 114) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),(R (R Z6844 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4588 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5223,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2253,(R (R Z5837 u109 109) u127 127),Z2253,Z2253⟩,⟨Z3351,(R Z7128 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z586,Z4839,Z586,Z586⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5429 u91 91),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),Z6148,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3575,(R Z7656 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z801 80),(R Z4971 u109 109),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1833,(R Z5534 u109 109),Z1833,Z1833⟩,⟨Z2758,Z6528,Z2758,Z2758⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 (R u18 Z873 18) 26),Z5005,(R u26 (R u18 Z873 18) 26),(R u26 (R u18 Z873 18) 26)⟩,⟨Z1876,Z5582,Z1876,Z1876⟩,⟨Z2836,Z6600,Z2836,Z2836⟩⟩,⟨⟨Z287,(R (R Z4340 u91 91) u109 109),Z287,Z287⟩,⟨(R Z1127 u82 82),(R Z5134 u84 84),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2057,Z5734,Z2057,Z2057⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6892,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z440,(R (R (R Z4725 u56 56) u120 120) u127 127),Z440,Z440⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5260 u109 109),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2308,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2308,Z2308⟩,⟨Z3417,(R Z7252 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z652,Z4884,Z652,Z652⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R Z5461 u56 56) u91 91) u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2626,Z6252,Z2626,Z2626⟩,⟨Z3635,(R Z7736 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5039 u56 56) u120 120),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1925,(R Z5616 u127 127),Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z6708,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4409 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2105 u43 43),(R Z5768 u114 114),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3228,(R Z6996 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R Z489 u90 90),Z4772,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u126 Z1530 126),(R Z5287 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2368 62),(R Z6016 u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3456,(R Z7366 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z703 u110 110),(R Z4911 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1736,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1736,Z1736⟩,⟨Z2668,Z6428,Z2668,Z2668⟩,⟨Z3706,Z7771,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4092 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1047,(R Z5063 u84 84),Z1047,Z1047⟩,⟨Z1963,Z5653,Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z6810,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4472,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),(R Z5208 u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2162 u58 58),(R Z5819 u109 109),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3321,Z7096,Z3321,Z3321⟩⟩,⟨⟨Z548,(R (R Z4812 u91 91) u127 127),Z548,Z548⟩,⟨Z1577,(R (R Z5310 u56 56) u120 120),Z1577,Z1577⟩,⟨Z2459,Z6084,Z2459,Z2459⟩,⟨Z3545,(R Z7595 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),(R Z4952 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R (R Z5508 u91 91) u127 127),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2725,Z6488,Z2725,Z2725⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4197,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u18 Z1077 18),(R (R (R Z5101 u84 84) u91 91) u127 127),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u71 Z2012 71),(R Z5704 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),(R Z6852 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4635 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5231,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2257,(R Z5841 u114 114),Z2257,Z2257⟩,⟨Z3357,(R Z7141 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z602,(R (R Z4846 u56 56) u120 120),Z602,Z602⟩,⟨(R u80 Z1638 80),(R (R Z5435 u91 91) u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2525 57),Z6164,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3593,(R Z7682 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u80 Z806 80),Z4977,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1837,Z5544,Z1837,Z1837⟩,⟨Z2767,(R Z6538 u28 28),Z2767,Z2767⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 (R u18 Z882 18) 26),(R Z5013 u109 109),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨Z1893,(R Z5586 u127 127),Z1893,Z1893⟩,⟨(R Z2850 u56 56),Z6628,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z293,(R (R (R Z4359 u56 56) u91 91) u120 120),Z293,Z293⟩,⟨(R u7 Z1135 7),(R (R Z5142 u84 84) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,(R Z5741 u114 114),Z2071,Z2071⟩,⟨(R u62 Z3191 62),(R Z6897 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z453,Z4737,Z453,Z453⟩,⟨Z1461,(R (R Z5265 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2318,Z5968,Z2318,Z2318⟩,⟨Z3425,Z7262,Z3425,Z3425⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z4891 u56 56) u114 114) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5467 u91 91) u114 114),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2643,Z6272,Z2643,Z2643⟩,⟨Z3661,(R (R Z7744 u28 28) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z974 18),(R (R (R Z5044 u56 56) u114 114) u120 120),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1931,(R Z5632 u114 114),Z1931,Z1931⟩,⟨(R u57 Z2944 57),Z6735,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4419 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R Z5173 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5772,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3232 u64 64),Z7022,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z493,(R Z4778 u114 114),Z493,Z493⟩,⟨(R u126 Z1542 126),(R Z5292 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2415,Z6028,Z2415,Z2415⟩,⟨Z3498,(R Z7392 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),Z1740,Z1740⟩,⟨Z2681,Z6442,Z2681,Z2681⟩,⟨Z3715,(R Z7791 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,Z4116,Z141,Z141⟩,⟨Z1054,(R Z5069 u84 84),Z1054,Z1054⟩,⟨(R Z1974 u110 110),(R Z5666 u114 114),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2961 121),(R Z6829 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4531 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),(R (R Z5214 u91 91) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2187 u110 110),(R (R Z5826 u109 109) u114 114),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3326,(R Z7103 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4825 u127 127),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1600 u91 91),(R Z5419 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6104,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3563,Z7607,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z790 80),(R (R Z4958 u91 91) u109 109),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5515 u114 114),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2732,Z6500,Z2732,Z2732⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4239,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u18 Z1083 18),(R Z5108 u84 84),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u71 Z2019 71),Z5710,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R Z6859 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4645 u109 109) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1353,Z5237,Z1353,Z1353⟩,⟨Z2261,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2261,Z2261⟩,⟨Z3375,Z7158,Z3375,Z3375⟩⟩,⟨⟨Z615,(R (R Z4856 u56 56) u120 120),Z615,Z615⟩,⟨(R u80 Z1644 80),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2550 121),Z6188,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3609,(R (R Z7693 u28 28) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u80 Z810 80),(R Z4983 u109 109),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u99 Z1847 99),(R Z5550 u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2772,(R (R Z6555 u28 28) u108 108),Z2772,Z2772⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z5019,Z935,Z935⟩,⟨Z1900,(R Z5602 u114 114),Z1900,Z1900⟩,⟨(R (R Z2872 u120 120) u127 127),Z6668,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z297,(R (R Z4368 u91 91) u127 127),Z297,Z297⟩,⟨(R u7 Z1143 7),(R (R Z5149 u84 84) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u120 120),(R (R Z5750 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3199 126),(R Z6913 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z462,Z4749,Z462,Z462⟩,⟨(R Z1471 u30 30),Z5270,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2354 62),Z5986,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3439,(R Z7322 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u80 Z679 80),Z4899,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1714,(R (R Z5481 u91 91) u109 109),Z1714,Z1714⟩,⟨(R u99 Z2649 99),Z6288,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3670,(R (R Z7759 u28 28) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4012,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z982 18),(R Z5053 u127 127),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1940,(R Z5641 u114 114),Z1940,Z1940⟩,⟨(R (R u57 Z2948 57) u58 58),Z6746,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4440 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R (R (R Z5182 u84 84) u114 114) u127 127),Z1182,Z1182⟩,⟨Z2141,(R Z5777 u114 114),Z2141,Z2141⟩,⟨(R u126 Z3302 126),Z7030,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4782,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1554,(R Z5299 u114 114),Z1554,Z1554⟩,⟨Z2425,Z6036,Z2425,Z2425⟩,⟨Z3505,Z7579,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4923,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1753,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1753,Z1753⟩,⟨Z2700,(R Z6456 u28 28),Z2700,Z2700⟩,⟨Z3732,Z7811,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4167 u84 84) u114 114),Z163,Z163⟩,⟨Z1064,(R (R Z5088 u84 84) u91 91),Z1064,Z1064⟩,⟨(R u7 Z1981 7),(R Z5683 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6838,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4568 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5218 u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z5833 u109 109),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3333,Z7120,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z577 80),Z4834,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5425 u91 91) u114 114),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6128,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3569,(R Z7628 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u80 Z797 80),(R Z4964 u91 91),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1829,Z5519,Z1829,Z1829⟩,⟨Z2741,(R Z6518 u108 108),Z2741,Z2741⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4313 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5115 u84 84),Z1105,Z1105⟩,⟨Z2030,(R (R Z5714 u56 56) u120 120),Z2030,Z2030⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6878 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4671 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),Z5245,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2265 u43 43),(R Z5858 u114 114),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3384,(R Z7169 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z625,Z4863,Z625,Z625⟩,⟨(R u80 Z1651 80),(R Z5450 u91 91),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u18 Z2567 18),Z6212,(R u18 Z2567 18),(R u18 Z2567 18)⟩,⟨Z3614,Z7703,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z823 1),Z4989,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1854 99),(R Z5566 u114 114),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u62 Z2789 62),(R Z6568 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z5000,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1870 u108 108),(R (R Z5576 u114 114) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2818 126),Z6592,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z268,(R Z4331 u91 91),Z268,Z268⟩,⟨(R Z1124 u82 82),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R Z2053 u56 56),(R Z5730 u109 109),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3124,Z6889,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z430 65),Z4716,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5255 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2300,(R (R Z5869 u56 56) u120 120),Z2300,Z2300⟩,⟨Z3412,(R Z7234 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4880 u56 56) u109 109) u120 120),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u1 Z1668 1),(R (R Z5458 u91 91) u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2613,Z6232,Z2613,Z2613⟩,⟨Z3620,(R Z7727 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z5034 u109 109),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R Z1922 u109 109),Z5612,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R Z2877 u127 127),(R Z6692 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4392 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5155 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),(R Z6967 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z484,(R (R Z4762 u84 84) u114 114),Z484,Z484⟩,⟨Z1497,(R Z5276 u127 127),Z1497,Z1497⟩,⟨(R u62 Z2364 62),Z6000,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3447,(R (R Z7358 u28 28) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4906 u84 84) u91 91),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1732,(R (R Z5486 u91 91) u109 109),Z1732,Z1732⟩,⟨(R u99 Z2659 99),(R Z6410 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3694,(R (R Z7765 u28 28) u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4064 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,(R Z5059 u84 84),Z1032,Z1032⟩,⟨Z1957,(R (R Z5650 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u121 Z2953 121),Z6807,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4464,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1199,(R (R Z5189 u84 84) u127 127),Z1199,Z1199⟩,⟨(R Z2157 u58 58),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3318,(R Z7058 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u107 Z526 107),(R Z4809 u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1566,(R (R Z5307 u56 56) u120 120),Z1566,Z1566⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6062 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3522,(R Z7592 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),(R Z4931 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1762 u114 114),(R (R Z5505 u91 91) u127 127),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2720,(R Z6480 u108 108),Z2720,Z2720⟩,⟨Z3741,(R Z7844 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4184 u84 84),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1074,(R (R (R Z5096 u84 84) u91 91) u114 114),Z1074,Z1074⟩,⟨(R u7 Z1997 7),(R Z5696 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z6846 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4624 u109 109),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1248 57),Z5224,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,(R Z5838 u114 114),Z2254,Z2254⟩,⟨Z3352,(R Z7132 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z589 80),Z4842,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5430 u91 91) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),Z6152,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3579,Z7662,Z3579,Z3579⟩⟩,⟨⟨(R u80 Z802 80),(R Z4973 u114 114),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1834,Z5538,Z1834,Z1834⟩,⟨Z2761,Z6532,Z2761,Z2761⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 (R u18 Z875 18) 26),(R Z5006 u114 114),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨Z1879,(R Z5583 u127 127),Z1879,Z1879⟩,⟨Z2839,Z6608,Z2839,Z2839⟩⟩,⟨⟨Z290,(R Z4344 u91 91),Z290,Z290⟩,⟨(R Z1128 u82 82),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨Z2061,(R (R Z5735 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6893,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u26 Z446 26),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5262 u114 114),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2310,Z5956,Z2310,Z2310⟩,⟨Z3420,(R (R Z7253 u28 28) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z657,(R (R Z4886 u56 56) u120 120),Z657,Z657⟩,⟨(R u65 Z1692 65),(R (R Z5463 u91 91) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2631,(R Z6254 u28 28),Z2631,Z2631⟩,⟨Z3637,(R (R Z7737 u28 28) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z969 u67 67) u91 91),Z5040,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1926,(R (R (R Z5629 u56 56) u109 109) u120 120),Z1926,Z1926⟩,⟨(R u57 Z2941 57),Z6712,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4411 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z5170 u84 84) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5769,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3229,(R (R Z6997 u28 28) u108 108),Z3229,Z3229⟩⟩,⟨⟨(R Z490 u90 90),Z4774,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 Z1535 126),(R Z5288 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,Z6020,Z2401,Z2401⟩,⟨Z3458,Z7367,Z3458,Z3458⟩⟩,⟨⟨Z705,(R Z4914 u84 84),Z705,Z705⟩,⟨Z1737,(R (R Z5493 u91 91) u127 127),Z1737,Z1737⟩,⟨Z2670,Z6432,Z2670,Z2670⟩,⟨Z3708,(R Z7772 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4096,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R Z5065 u84 84) u109 109),Z1049,Z1049⟩,⟨Z1969,Z5656,Z1969,Z1969⟩,⟨(R u121 Z2958 121),Z6816,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4523 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u56 56),(R Z5209 u91 91),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2171,(R (R (R Z5820 u56 56) u109 109) u120 120),Z2171,Z2171⟩,⟨Z3322,(R Z7097 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z550,Z4813,Z550,Z550⟩,⟨Z1579,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1579,Z1579⟩,⟨Z2465,Z6092,Z2465,Z2465⟩,⟨Z3546,(R Z7596 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z785 80),(R Z4953 u91 91),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5510,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2726,Z6492,Z2726,Z2726⟩,Z3755⟩⟩,⟨⟨⟨Z194,Z4208,Z194,Z194⟩,⟨Z1079,(R Z5102 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R (R Z5705 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),Z6854,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4636 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R Z5232 u56 56) u120 120),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2258,(R (R Z5842 u114 114) u127 127),Z2258,Z2258⟩,⟨Z3359,Z7146,Z3359,Z3359⟩⟩,⟨⟨Z603,Z4847,Z603,Z603⟩,⟨(R u80 Z1640 80),(R (R Z5437 u91 91) u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2544 121),Z6168,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3595,(R Z7688 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u80 Z807 80),(R Z4978 u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1838,(R Z5545 u114 114),Z1838,Z1838⟩,⟨Z2769,(R Z6548 u28 28),Z2769,Z2769⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 Z887 18),Z5014,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1894,Z5598,Z1894,Z1894⟩,⟨Z2851,Z6656,Z2851,Z2851⟩⟩,⟨⟨Z294,(R (R (R Z4360 u56 56) u91 91) u120 120),Z294,Z294⟩,⟨(R u7 Z1137 7),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,(R (R Z5742 u114 114) u127 127),Z2074,Z2074⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6898,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),Z4741,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1464,Z5266,Z1464,Z1464⟩,⟨Z2319,Z5978,Z2319,Z2319⟩,⟨Z3427,(R Z7279 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4892 u114 114),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5469 u91 91),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u99 Z2645 99),Z6276,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3663,(R Z7746 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3922,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R Z5045 u114 114),Z976,Z976⟩,⟨Z1935,(R (R Z5635 u56 56) u120 120),Z1935,Z1935⟩,⟨(R u57 Z2945 57),Z6737,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4420 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5774 u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3233 u64 64),(R Z7023 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z499,Z4779,Z499,Z499⟩,⟨(R u126 Z1546 126),Z5294,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2417,Z6030,Z2417,Z2417⟩,⟨Z3500,(R Z7394 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R Z4919 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R (R Z5497 u91 91) u114 114),Z1743,Z1743⟩,⟨Z2682,Z6444,Z2682,Z2682⟩,⟨Z3725,Z7803,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z160,(R Z4119 u127 127),Z160,Z160⟩,⟨Z1056,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1056,Z1056⟩,⟨(R Z1975 u110 110),(R (R Z5669 u56 56) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2962 121),Z6830,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4543 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5215 u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R (R Z5827 u109 109) u114 114) u127 127),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3327,Z7105,Z3327,Z3327⟩⟩,⟨⟨(R u80 Z573 80),Z4828,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5420 u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u80 Z2489 80),Z6108,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3564,(R Z7608 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z791 80),(R Z4959 u91 91),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5516,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2735,Z6504,Z2735,Z2735⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4240,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u18 Z1088 18),(R Z5111 u84 84),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5711 u114 114),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6862,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4647 u109 109) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1358,(R Z5241 u114 114),Z1358,Z1358⟩,⟨Z2262,(R (R (R Z5854 u56 56) u114 114) u120 120),Z2262,Z2262⟩,⟨Z3376,(R Z7159 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z620,(R Z4858 u127 127),Z620,Z620⟩,⟨(R u80 Z1646 80),(R Z5441 u91 91),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2551 121),Z6192,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3610,(R Z7694 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z811,Z4984,Z811,Z811⟩,⟨(R u99 Z1848 99),(R Z5562 u109 109),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u62 Z2777 62),(R Z6558 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,(R Z5020 u127 127),Z938,Z938⟩,⟨Z1903,(R (R Z5605 u56 56) u120 120),Z1903,Z1903⟩,⟨(R (R Z2873 u120 120) u127 127),Z6672,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z298,Z4372,Z298,Z298⟩,⟨(R u7 Z1145 7),(R Z5150 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u120 120),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3200 126),Z6920,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z470,(R Z4750 u127 127),Z470,Z470⟩,⟨(R Z1472 u30 30),(R Z5271 u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2356 62),Z5988,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3441,Z7334,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z680 80),(R Z4900 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1723,(R (R (R Z5482 u91 91) u109 109) u114 114),Z1723,Z1723⟩,⟨(R u99 Z2651 99),Z6292,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3672,(R Z7761 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4028 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z983 18),(R (R Z5054 u56 56) u120 120),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1949,(R (R Z5642 u114 114) u127 127),Z1949,Z1949⟩,⟨(R u121 Z2949 121),Z6756,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4445 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1183,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1183,Z1183⟩,⟨Z2147,(R (R Z5778 u114 114) u127 127),Z2147,Z2147⟩,⟨(R u126 Z3303 126),(R Z7031 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4783 u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1557,(R (R (R Z5300 u56 56) u114 114) u120 120),Z1557,Z1557⟩,⟨(R Z2426 u43 43),Z6040,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3506,Z7586,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4924,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1756,(R Z5501 u91 91),Z1756,Z1756⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6460,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3733,(R Z7814 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z164,(R Z4172 u84 84),Z164,Z164⟩,⟨Z1067,(R (R Z5089 u84 84) u91 91),Z1067,Z1067⟩,⟨(R u7 Z1986 7),(R (R Z5686 u109 109) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4575,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1235,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1235,Z1235⟩,⟨(R u107 (R u99 Z2233 99) 107),(R (R Z5834 u109 109) u127 127),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3337,Z7123,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4835 u56 56) u120 120),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5426 u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2507,(R Z6130 u28 28),Z2507,Z2507⟩,⟨Z3570,Z7632,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4965 u91 91) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1830,(R Z5520 u127 127),Z1830,Z1830⟩,⟨Z2744,(R Z6520 u108 108),Z2744,Z2744⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4315 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R Z5116 u84 84),Z1106,Z1106⟩,⟨Z2031,(R Z5716 u127 127),Z2031,Z2031⟩,⟨Z3115,Z6883,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R Z5246 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2266 u43 43),(R (R (R Z5860 u56 56) u114 114) u120 120),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3385,Z7179,Z3385,Z3385⟩⟩,⟨⟨Z628,(R (R Z4865 u56 56) u120 120),Z628,Z628⟩,⟨(R u80 Z1652 80),(R (R Z5453 u91 91) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u18 Z2573 18),Z6216,(R u18 Z2573 18),(R u18 Z2573 18)⟩,⟨Z3615,Z7707,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z828 1),(R Z4990 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1856,Z5568,Z1856,Z1856⟩,⟨(R u62 Z2790 62),Z6572,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32063 ok32063)
