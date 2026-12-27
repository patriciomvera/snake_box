import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s22678 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1116978477951549468) (lf 286725) (lf 286725)) (node (lf 169328347856932) (lf 119855223881786) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510223393) (lf 134705745166440) (lf 6510223393) (lf 6510223393)) (lf 3408249)) (node (node (lf 1433745) (lf 136352864600136) (lf 1433745) (lf 1433745)) (node (lf 141300197744817) (lf 8486457149184428113996) (lf 141300197744817) (lf 141300197744817)) (node (lf 1117020816129425608) (lf 130854232637448) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 900819990092513334)) (node (node (lf 50031738724379) (lf 918828890439909420) (lf 50031738724379) (lf 50031738724379)) (node (lf 15638012101) (lf 137998775795720) (lf 15638012101) (lf 15638012101)) (node (lf 206716307161192) (lf 8191264177221939052564) (lf 206716307161192) (lf 206716307161192)) (lf 819738698957897752)) (node (node (lf 1368103) (lf 981884780365168694) (lf 1368103) (lf 1368103)) (node (lf 14295916741) (lf 138001058578458) (lf 14295916741) (lf 14295916741)) (node (lf 3457325) (lf 127550328717344) (lf 3457325) (lf 3457325)) (lf 7822239228152575868956))) (node (node (node (lf 1335443) (lf 475188) (lf 1335443) (lf 1335443)) (node (lf 105015642841255) (lf 7822338327135587500096) (lf 105015642841255) (lf 105015642841255)) (node (lf 1035953273856082082) (lf 134706147213382) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 83571943882776)) (node (node (lf 1812127763) (lf 123159932829786) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 1035940071595622476) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324327) (lf 6272559594774731063308) (lf 69826438324327) (lf 69826438324327)) (lf 116557561544788)) (node (node (lf 103914386186389) (lf 94566456573996) (lf 103914386186389) (lf 103914386186389)) (node (lf 44535388921925) (lf 16844898312) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007229) (lf 792716002487304214) (lf 2007229) (lf 2007229)) (lf 8265096191712208519192)) (node (node (lf 95669055742090) (lf 8043699250522946633782) (lf 95669055742090) (lf 95669055742090)) (node (lf 1843353) (lf 138003608223776) (lf 1843353) (lf 1843353)) (node (lf 3391803) (lf 882809992917844030) (lf 3391803) (lf 3391803)) (lf 1116978477548388380))) (node (node (node (lf 13221601413) (lf 116560447045686) (lf 13221601413) (lf 13221601413)) (node (lf 1116998273120780440) (lf 8486511185782886891584) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9003074085041039229092) (lf 999880487445102600) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 85771235967004)) (node (node (lf 86321931657363) (lf 15436071014) (lf 86321931657363) (lf 86321931657363)) (node (lf 125908377182403) (lf 1026937271729553492) (lf 125908377182403) (lf 125908377182403)) (node (lf 679987) (lf 999900281742016524) (lf 679987) (lf 679987)) (lf 702645108646051864)) (node (node (lf 4362346521) (lf 105561572507700) (lf 4362346521) (lf 4362346521)) (node (lf 16040730831) (lf 1130485979774369812) (lf 16040730831) (lf 16040730831)) (node (lf 3318163) (lf 7674755344256643710998) (lf 3318163) (lf 3318163)) (lf 10469457948)) (node (node (lf 8707709976289488486564) (lf 1008906380545622070) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107521051) (lf 1103489671985922086) (lf 6107521051) (lf 6107521051)) (node (lf 3293511) (lf 7674728344649111994430) (lf 3293511) (lf 3293511)) (lf 8412616103305648078876))) (node (node (node (lf 1207006483456303108) (lf 1032250) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 8523358271) (lf 8265123239698251857992) (lf 8523358271) (lf 8523358271)) (node (lf 1108013067185963174) (lf 4697882632) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 15301927012)) (node (node (lf 100615582834835) (lf 819749698637578284) (lf 100615582834835) (lf 100615582834835)) (node (lf 1468229558448218178) (lf 1035951066711900256) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 9224480056518695862450) (lf 855765297221861396) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 116558433779736)) (node (node (lf 15235080355) (lf 1117009263874179124) (lf 15235080355) (lf 15235080355)) (node (lf 1008921229322158224) (lf 1130496975025029142) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195157) (lf 91264163037216) (lf 3195157) (lf 3195157)) (lf 774704904928591900)) (node (node (lf 4362477613) (lf 109959619084346) (lf 4362477613) (lf 4362477613)) (node (lf 794653) (lf 1103489672657010736) (lf 794653) (lf 794653)) (lf 3457381) (lf 8265123215508996046876)))) (node (node (node (node (lf 1161964990027153412) (lf 105564659515436) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1499191) (lf 123153758814266) (lf 1499191) (lf 1499191)) (node (lf 17248821457) (lf 1130517868430622782) (lf 17248821457) (lf 17248821457)) (lf 3539321)) (node (node (lf 1433735) (lf 123158993305676) (lf 1433735) (lf 1433735)) (node (lf 9445602264933595545776) (lf 8265123241897275113548) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61030076604459) (lf 107756837699592) (lf 61030076604459) (lf 61030076604459)) (lf 100064887128118)) (node (node (lf 119857237680266) (lf 9150539918246993887276) (lf 119857237680266) (lf 119857237680266)) (node (lf 58829979623499) (lf 134701180551176) (lf 58829979623499) (lf 58829979623499)) (node (lf 141303956300009) (lf 693636808134836246) (lf 141303956300009) (lf 141303956300009)) (lf 864774695634288664)) (node (node (lf 127005875298467) (lf 1116992771199549494) (lf 127005875298467) (lf 127005875298467)) (node (lf 1098995421161226388) (lf 1130517866014703642) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3309873) (lf 8560081973902582349860) (lf 3309873) (lf 3309873)) (lf 819740901202378780))) (node (node (node (lf 1089541) (lf 14227767348) (lf 1089541) (lf 1089541)) (node (lf 135802505322647) (lf 918839884214009920) (lf 135802505322647) (lf 135802505322647)) (node (lf 1603338648727339044) (lf 1103512764146368586) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 1008889888475185176)) (node (node (lf 14161191059) (lf 14630764634) (lf 14161191059) (lf 14161191059)) (node (lf 46734143692867) (lf 1117004866230616140) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040706222) (lf 7674521151578461880332) (lf 16040706222) (lf 16040706222)) (lf 1035947770391609434)) (node (node (lf 846763051944411276) (lf 1008906378532012084) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 114912724082829) (lf 138002668584968) (lf 114912724082829) (lf 114912724082829)) (node (lf 1720444884563640382) (lf 101165136658454) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 8265123213309972791320)) (node (node (lf 26941055131685) (lf 8043735279319965663286) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101239497) (lf 1103478676735262756) (lf 15101239497) (lf 15101239497)) (node (lf 3350935) (lf 107764488126532) (lf 3350935) (lf 3350935)) (lf 7822284264148849655836))) (node (node (node (lf 1237127) (lf 12214681654) (lf 1237127) (lf 1237127)) (node (lf 1414164371814629418) (lf 1035933474525855808) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1892455) (lf 882787994900283400) (lf 1892455) (lf 1892455)) (lf 11543863340)) (node (node (lf 117108525703317) (lf 819749693805723692) (lf 117108525703317) (lf 117108525703317)) (node (lf 125908377247941) (lf 116556689129556) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007251) (lf 7231799298206673846292) (lf 2007251) (lf 2007251)) (lf 8043483061248158040088)) (node (node (lf 53330676293657) (lf 1026930672914726964) (lf 53330676293657) (lf 53330676293657)) (node (lf 1712209) (lf 1103478675661520916) (lf 1712209) (lf 1712209)) (node (lf 3514795) (lf 747682203089240090) (lf 3514795) (lf 3514795)) (lf 116558702215196)) (node (node (lf 8707709976289488437388) (lf 100064014712886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610245001371) (lf 1103496269055787046) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162443) (lf 1044942872669372484) (lf 3162443) (lf 3162443)) (lf 8043699236229295472668))) (node (node (node (lf 112710479126669) (lf 123158187999296) (lf 112710479126669) (lf 112710479126669)) (node (lf 12886466742) (lf 1008916276150272072) (lf 12886466742) (lf 12886466742)) (node (lf 66527500755045) (lf 127550328406024) (lf 66527500755045) (lf 66527500755045)) (lf 1138794)) (node (node (lf 1253401) (lf 1026915279751823404) (lf 1253401) (lf 1253401)) (node (lf 44535120453701) (lf 1117015861346893920) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023543) (lf 936830091722489876) (lf 2023543) (lf 2023543)) (lf 126454038577176)) (node (node (lf 1351717) (lf 119855223881780) (lf 1351717) (lf 1351717)) (node (lf 1745107) (lf 1130507970141470742) (lf 1745107) (lf 1745107)) (node (lf 3277089) (lf 107764488110112) (lf 3277089) (lf 3277089)) (lf 864776894657495068)) (node (node (lf 105564995961004) (lf 1035940071326974010) (lf 105564995961004) (lf 105564995961004)) (node (lf 12839366270349736509468) (lf 1103496269726875696) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3391851) (lf 981870489130188828)))) (node (node (node (node (lf 1335429) (lf 119858310889516) (lf 1335429) (lf 1335429)) (node (lf 105015777091763) (lf 126452293746746) (lf 105015777091763) (lf 105015777091763)) (node (lf 7181475939) (lf 1103496271069052996) (lf 7181475939) (lf 7181475939)) (lf 3359103)) (node (node (lf 11879456909) (lf 13691240524) (lf 11879456909) (lf 11879456909)) (node (lf 1153027620096901296) (lf 981896877409255500) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1630361895557480490) (lf 114354578571272) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 900825487650652224)) (node (node (lf 18143888236557) (lf 8412724198492798189612) (lf 18143888236557) (lf 18143888236557)) (node (lf 120410282221763) (lf 138000520839176) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056411) (lf 936831191234117654) (lf 2056411) (lf 2056411)) (lf 83569997725720)) (node (node (lf 1035927981061849222) (lf 9150449851752004452406) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 2023575) (lf 138000118136864) (lf 2023575) (lf 2023575)) (node (lf 3473717) (lf 1044936279760633894) (lf 3473717) (lf 3473717)) (lf 900805692213379100))) (node (node (node (lf 4630585349) (lf 15435874356) (lf 4630585349) (lf 4630585349)) (node (lf 9076626847213796245654) (lf 8265096213702441074752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108474425541) (lf 1103512766159634536) (lf 128108474425541) (lf 128108474425541)) (lf 774704907143184412)) (node (node (lf 7748434236364146507923) (lf 136354475212896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55531042054213) (lf 9150566961834990714964) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449747505) (lf 7010456379322219577356) (lf 7449747505) (lf 7449747505)) (lf 1035951068926492768)) (node (node (lf 516129) (lf 119852807700532) (lf 516129) (lf 516129)) (node (lf 114912724033677) (lf 137998104789004) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248821441) (lf 1071957876451164182) (lf 17248821441) (lf 17248821441)) (lf 1026904285038542872)) (node (node (lf 1351106279510458404) (lf 9150539923744552026166) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16711852185) (lf 134701180829732) (lf 16711852185) (lf 16711852185)) (node (lf 3522881) (lf 114361557975110) (lf 3522881) (lf 3522881)) (lf 8486367050803601473564))) (node (node (node (lf 145140366778372) (lf 13690830906) (lf 145140366778372) (lf 145140366778372)) (node (lf 12953559213) (lf 8265060189303468556360) (lf 12953559213) (lf 12953559213)) (node (lf 61029808136231) (lf 1044917583901540360) (lf 61029808136231) (lf 61029808136231)) (lf 13422878792)) (node (node (lf 7822122132367603810436) (lf 1035922479140732972) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8412670172896167502018) (lf 1008926170412744794) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2023635) (lf 8559964871516177481748) (lf 2023635) (lf 2023635)) (lf 702645113209454616)) (node (node (lf 2885984291) (lf 1008918473160097844) (lf 2885984291) (lf 2885984291)) (node (lf 1513262256791060552) (lf 134700107087892) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 3211529) (lf 84667093221402) (lf 3211529) (lf 3211529)) (lf 126454307012636)) (node (node (lf 16040468655) (lf 1008911876090232890) (lf 16040468655) (lf 16040468655)) (node (lf 1126021967331803290) (lf 1103512761730449446) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3342685) (lf 1044946171204288582) (lf 3342685) (lf 3342685)) (lf 9150503880653881835548))) (node (node (node (lf 112711552835717) (lf 12885934144) (lf 112711552835717) (lf 112711552835717)) (node (lf 1581121) (lf 1026930674659786824) (lf 1581121) (lf 1581121)) (node (lf 8121032805) (lf 1044928579017981960) (lf 8121032805) (lf 8121032805)) (lf 819749699509993516)) (node (node (lf 18143619751945) (lf 7822284272944942678060) (lf 18143619751945) (lf 18143619751945)) (node (lf 44535120453641) (lf 125352782151780) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523800679) (lf 8191102047635353419796) (lf 8523800679) (lf 8523800679)) (lf 774702702281457688)) (node (node (lf 10773348923200854310916) (lf 123153758814260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1794259) (lf 1103496267982045206) (lf 1794259) (lf 1794259)) (node (lf 3162407) (lf 127555697704992) (lf 3162407) (lf 3162407)) (lf 1008892084880834588)) (node (node (lf 1466419) (lf 981901273039798330) (lf 1466419) (lf 1466419)) (node (lf 123710025195727) (lf 134702926594110) (lf 123710025195727) (lf 123710025195727)) (lf 3375473) (lf 1008892086894460956)))) (node (node (node (node (lf 1597575) (lf 11543593004) (lf 1597575) (lf 1597575)) (node (lf 105015777091735) (lf 7527172407557188288576) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789635) (lf 134704133701702) (lf 15369789635) (lf 15369789635)) (lf 3539327)) (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (node (lf 5033746499) (lf 1008918475173527628) (lf 5033746499) (lf 5033746499)) (node (lf 130307430383788) (lf 1044949469739221000) (lf 130307430383788) (lf 130307430383788)) (lf 1008918476045942860)) (node (node (lf 18143888187405) (lf 1026915281496997932) (lf 18143888187405) (lf 18143888187405)) (node (lf 981897982156300426) (lf 138001460477960) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2105589) (lf 8560027923010472411158) (lf 2105589) (lf 2105589)) (lf 8412580072309605793816)) (node (node (lf 1342130966025822242) (lf 8412616117599299239990) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 2040021) (lf 138001460477984) (lf 2040021) (lf 2040021)) (node (lf 3408183) (lf 8781505956480817807402) (lf 3408183) (lf 3408183)) (lf 1008892084880883740))) (node (node (node (lf 2483200005) (lf 12214288438) (lf 2483200005) (lf 2483200005)) (node (lf 136902151184567) (lf 9150539929242110165056) (lf 136902151184567) (lf 136902151184567)) (node (lf 130307766132933) (lf 81366008102920) (lf 130307766132933) (lf 130307766132933)) (lf 900805696441352220)) (node (node (lf 46731190542357) (lf 136354743648356) (lf 46731190542357) (lf 46731190542357)) (node (lf 117111478853827) (lf 9150593983432754987092) (lf 117111478853827) (lf 117111478853827)) (node (lf 202317119488048) (lf 76970511826956) (lf 202317119488048) (lf 202317119488048)) (lf 9329164394)) (node (node (lf 778267) (lf 918839882200645684) (lf 778267) (lf 778267)) (node (lf 1062962225558880396) (lf 134699570216972) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3195139) (lf 8560172038198548529174) (lf 3195139) (lf 3195139)) (lf 1116976278928293912)) (node (node (lf 130304007577741) (lf 981884781439172662) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794139) (lf 1103478676869480486) (lf 1794139) (lf 1794139)) (node (lf 3227973) (lf 999913478834339920) (lf 3227973) (lf 3227973)) (lf 7527172387765978988572))) (node (node (node (lf 1400971) (lf 15301640250) (lf 1400971) (lf 1400971)) (node (lf 35738356244535) (lf 918844283602698312) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143526567) (lf 91262015504392) (lf 131407143526567) (lf 131407143526567)) (lf 14228185172)) (node (node (lf 954848893111279748) (lf 7822239236948668891180) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8412670172895966150788) (lf 1035947769519194202) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056371) (lf 7010456383720266088468) (lf 2056371) (lf 2056371)) (lf 10201022488)) (node (node (lf 12013838499) (lf 112158642372660) (lf 12013838499) (lf 12013838499)) (node (lf 1008921229322191048) (lf 1130488178931875862) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3326217) (lf 90164651393056) (lf 3326217) (lf 3326217)) (lf 6715389547731715719196)) (node (node (lf 12819226791) (lf 1008916274136809530) (lf 12819226791) (lf 12819226791)) (node (lf 745549) (lf 1130507971483648042) (lf 745549) (lf 745549)) (lf 3490145) (lf 8412670146501176623132))) (node (node (node (lf 7527046280383705464964) (lf 123158724870216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106115691421881) (lf 109959619362888) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608659657) (lf 12348604424) (lf 128108608659657) (lf 128108608659657)) (lf 109960223064116)) (node (node (lf 12416393367) (lf 8043699245025388494892) (lf 12416393367) (lf 12416393367)) (node (lf 57729259970569) (lf 136347898544234) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023655) (lf 882786895523250196) (lf 2023655) (lf 2023655)) (lf 981868287690702872)) (node (node (lf 125355869642914) (lf 8456585268) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698569875) (lf 137999044313114) (lf 14698569875) (lf 14698569875)) (node (lf 3326247) (lf 936856480001851424) (lf 3326247) (lf 3326247)) (lf 819740897981153308)) (node (node (lf 3959873587) (lf 1117009263874179130) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 138002266783818) (lf 1843297) (lf 1843297)) (lf 3359091) (lf 9150620974244193681436))))) (node (node (node (node (node (lf 548869) (lf 11543150636) (lf 548869) (lf 548869)) (node (lf 169328347856916) (lf 1026943867054456890) (lf 169328347856916) (lf 169328347856916)) (node (lf 1585320401457250336) (lf 138001460543550) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424633)) (node (node (lf 1695889) (lf 13422805064) (lf 1695889) (lf 1695889)) (node (lf 106115557171377) (lf 954875278302806092) (lf 106115557171377) (lf 106115557171377)) (node (lf 136355080093896) (lf 882809985133166600) (lf 136355080093896) (lf 136355080093896)) (lf 954863185889493046)) (node (node (lf 6107389979) (lf 8043735273822407524396) (lf 6107389979) (lf 6107389979)) (node (lf 15638077641) (lf 137999044263944) (lf 15638077641) (lf 15638077641)) (node (lf 206716307161192) (lf 8191291198819703324692) (lf 206716307161192) (lf 206716307161192)) (lf 7084369463003828371480)) (node (node (lf 161631833481250) (lf 1008906378532044854) (lf 161631833481250) (lf 161631833481250)) (node (lf 14295916693) (lf 1130507970409906202) (lf 14295916693) (lf 14295916693)) (node (lf 3178801) (lf 1044949469739221024) (lf 3178801) (lf 3178801)) (lf 8043600157037493141532))) (node (node (node (lf 1597587) (lf 12885426228) (lf 1597587) (lf 1597587)) (node (lf 105015642841239) (lf 8043699256020504772672) (lf 105015642841239) (lf 105015642841239)) (node (lf 1876069) (lf 138004682096710) (lf 1876069) (lf 1876069)) (lf 900803497418096664)) (node (node (lf 10134659219) (lf 125358956118106) (lf 10134659219) (lf 10134659219)) (node (lf 1017928978064244931) (lf 1035940072937799756) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16040902862) (lf 7010429357724455305228) (lf 16040902862) (lf 16040902862)) (lf 1117009265149542484)) (node (node (lf 86321998758028) (lf 918834384642424884) (lf 86321998758028) (lf 86321998758028)) (node (lf 44535388921869) (lf 134703730999304) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941693) (lf 7674638250666331865110) (lf 1941693) (lf 1941693)) (lf 8412670144302153367576)) (node (node (lf 94569476931722) (lf 8265060179407863906358) (lf 94569476931722) (lf 94569476931722)) (node (lf 2040009) (lf 134705744511008) (lf 2040009) (lf 2040009)) (node (lf 3440955) (lf 104465953243198) (lf 3440955) (lf 3440955)) (lf 85770363158556))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (node (lf 136352328261784) (lf 1008911876761583680) (lf 136352328261784) (lf 136352328261784)) (node (lf 9003056068993060733092) (lf 1044916484389896200) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 1116978478555529244)) (node (node (lf 117108257235091) (lf 16643981418) (lf 117108257235091) (lf 117108257235091)) (node (lf 125907840344261) (lf 1035944469642133588) (lf 125907840344261) (lf 125907840344261)) (node (lf 1666396739890462770) (lf 5682272796012252938260) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 7084252369413516525592)) (node (node (lf 35736342732825) (lf 918844280247222324) (lf 35736342732825) (lf 35736342732825)) (node (lf 14966972619) (lf 1130488178797658132) (lf 14966972619) (lf 14966972619)) (node (lf 3326211) (lf 8191291199919214952470) (lf 3326211) (lf 3326211)) (lf 105563585773596)) (node (node (lf 8707655931444491223180) (lf 1026920777712959542) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232909905947) (lf 134701315047462) (lf 52232909905947) (lf 52232909905947)) (node (lf 3342663) (lf 936853181466984510) (lf 3342663) (lf 3342663)) (lf 9150485866255372320796))) (node (node (node (lf 1207006484530044932) (lf 109964048269376) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 69823216705591) (lf 8412724213885960978504) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108016365720846502) (lf 111055640723464) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 15301959780)) (node (node (lf 12282175639) (lf 918828887084318764) (lf 12282175639) (lf 12282175639)) (node (lf 179227241021511) (lf 1035951068054077536) (lf 179227241021511) (lf 179227241021511)) (node (lf 2040053) (lf 882786895388737556) (lf 2040053) (lf 2040053)) (lf 119856968712216)) (node (node (lf 12013887651) (lf 116556688949300) (lf 12013887651) (lf 12013887651)) (node (lf 1008921229187940496) (lf 134702523662358) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3162391) (lf 936839987327189024) (lf 3162391) (lf 3162391)) (lf 9150359765465805717532)) (node (node (lf 167130062790700) (lf 954875276826345530) (lf 167130062790700) (lf 167130062790700)) (node (lf 696397) (lf 134701986136112) (lf 696397) (lf 696397)) (lf 3539301) (lf 8412697168098940895260)))) (node (node (node (node (lf 1106053) (lf 109962706092076) (lf 1106053) (lf 1106053)) (node (lf 34638307581975) (lf 125351439925306) (lf 34638307581975) (lf 34638307581975)) (node (lf 140752589668560) (lf 1130525565012131902) (lf 140752589668560) (lf 140752589668560)) (lf 3187075)) (node (node (lf 1695879) (lf 125358016593996) (lf 1695879) (lf 1695879)) (node (lf 1153027620231151800) (lf 8412697194487219961932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1630363545429098570) (lf 936856480001851400) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 109960223064122)) (node (node (lf 119857170497674) (lf 954857687458938924) (lf 119857170497674) (lf 119857170497674)) (node (lf 1486237360156401730) (lf 137999715434504) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 17249018041) (lf 693636810684973078) (lf 17249018041) (lf 17249018041)) (lf 954846689523875864)) (node (node (lf 127005875364007) (lf 7822284278442500816950) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728663) (lf 1130525562596212762) (lf 1728663) (lf 1728663)) (node (lf 3375413) (lf 1044936279626416164) (lf 3375413) (lf 3375413)) (lf 9150404801462079504412))) (node (node (node (lf 872488965) (lf 14630469684) (lf 872488965) (lf 872488965)) (node (lf 7010591510958326464662) (lf 9150503900445091135552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1603336999258325028) (lf 1130525566220091472) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1116976279532273688)) (node (node (lf 10403111059) (lf 125359358771296) (lf 10403111059) (lf 10403111059)) (node (lf 55530236715075) (lf 8265123246295321624660) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407076245678) (lf 6125012663782550487052) (lf 131407076245678) (lf 131407076245678)) (lf 119856096428122)) (node (node (lf 103364630315148) (lf 100064014286900) (lf 103364630315148) (lf 103364630315148)) (node (lf 130305886871749) (lf 134705744510984) (lf 130305886871749) (lf 130305886871749)) (node (lf 1720444884563509310) (lf 936849887629803542) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 8412724187497681911832)) (node (node (lf 26941055131661) (lf 8265096208204882935862) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101239449) (lf 134702523777060) (lf 15101239449) (lf 15101239449)) (node (lf 3375425) (lf 936856486981271620) (lf 3375425) (lf 3375425)) (lf 8043645193033766928412))) (node (node (node (lf 1368199) (lf 12214845494) (lf 1368199) (lf 1368199)) (node (lf 1414164371814629402) (lf 1116998269160849472) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029942616135) (lf 82468069883912) (lf 61029942616135) (lf 61029942616135)) (lf 1105972)) (node (node (lf 117108257235077) (lf 94561892728876) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111747289221) (lf 1117009264277127252) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007219) (lf 675621312663830548) (lf 2007219) (lf 2007219)) (lf 8264843990133075312664)) (node (node (lf 10625756967207516209176) (lf 1117002666804314164) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 5436448841) (lf 134702523645972) (lf 5436448841) (lf 5436448841)) (node (lf 3547567) (lf 765696601867157530) (lf 3547567) (lf 3547567)) (lf 119857237147676)) (node (node (lf 11879702699) (lf 1116992771602710582) (lf 11879702699) (lf 11879702699)) (node (lf 120410684874907) (lf 1130517866820010022) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195211) (lf 8560199085085080240196) (lf 3195211) (lf 3195211)) (lf 8265060165114212745244))) (node (node (node (lf 112711552868493) (lf 125357211287616) (lf 112711552868493) (lf 112711552868493)) (node (lf 12886466734) (lf 8486529204579442917448) (lf 12886466734) (lf 12886466734)) (node (lf 8121032807) (lf 130849265942536) (lf 8121032807) (lf 8121032807)) (lf 16644104312)) (node (node (lf 18143619768341) (lf 94565114003500) (lf 18143619768341) (lf 18143619768341)) (node (lf 57729259987013) (lf 1035953265735155812) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523817079) (lf 999880487445200916) (lf 8523817079) (lf 8523817079)) (lf 10201415704)) (node (node (lf 55528894275619) (lf 1026943867054456884) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698586323) (lf 1103489670912180246) (lf 14698586323) (lf 14698586323)) (node (lf 3178789) (lf 12348604448) (lf 3178789) (lf 3178789)) (lf 918820090991247388)) (node (node (lf 97318457409680) (lf 112157300195386) (lf 97318457409680) (lf 97318457409680)) (node (lf 1826911) (lf 1130525564072607792) (lf 1826911) (lf 1826911)) (lf 3441003) (lf 8412724189696705167388)))) (node (node (node (node (lf 1597573) (lf 123156845821996) (lf 1597573) (lf 1597573)) (node (lf 101717107957927) (lf 136347495776314) (lf 101717107957927) (lf 101717107957927)) (node (lf 6778806339) (lf 1103509465208782916) (lf 6778806339) (lf 6778806339)) (lf 3383707)) (node (node (lf 14026940557) (lf 119860995244116) (lf 14026940557) (lf 14026940557)) (node (lf 1597507) (lf 8486511192379956658252) (lf 1597507) (lf 1597507)) (node (lf 15906676941) (lf 127550328717320) (lf 15906676941) (lf 15906676941)) (lf 954873081225707592)) (node (node (lf 2214830107) (lf 1008900881645305900) (lf 2214830107) (lf 2214830107)) (node (lf 120410416439491) (lf 16443179016) (lf 120410416439491) (lf 120410416439491)) (node (lf 2105595) (lf 1044917583901622294) (lf 2105595) (lf 2105595)) (lf 83571339903000)) (node (node (lf 1400875) (lf 7527172402059630149686) (lf 1400875) (lf 1400875)) (node (lf 135254830104726) (lf 16443179040) (lf 135254830104726) (lf 135254830104726)) (node (lf 3506485) (lf 1071957877524906022) (lf 3506485) (lf 3506485)) (lf 918820090991296540))) (node (node (node (lf 1409392645) (lf 868404) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651826838) (lf 8412670166292385923136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108474425509) (lf 693631310173929480) (lf 128108474425509) (lf 128108474425509)) (lf 85770967089180)) (node (node (lf 1220629) (lf 15033417824) (lf 1220629) (lf 1220629)) (node (lf 55531042086981) (lf 981901275455766612) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047094321) (lf 693631313126834188) (lf 7047094321) (lf 7047094321)) (lf 1117015861950873696)) (node (node (lf 778273) (lf 123151745237044) (lf 778273) (lf 778273)) (node (lf 130306155323533) (lf 1103478675124649996) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303889002688) (lf 882787995034877974) (lf 141303889002688) (lf 141303889002688)) (lf 1026904286380720152)) (node (node (lf 97318390292621) (lf 954863185017077814) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101141145) (lf 1103496268921569316) (lf 15101141145) (lf 15101141145)) (node (lf 3547567) (lf 122058139484230) (lf 3547567) (lf 3547567)) (lf 864776897476165660))) (node (node (node (lf 145140366901257) (lf 14227767354) (lf 145140366901257) (lf 145140366901257)) (node (lf 12953559197) (lf 8412634141893413404744) (lf 12953559197) (lf 12953559197)) (node (lf 108203214782563847118798886) (lf 84664543035400) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 13422911560)) (node (node (lf 954848893111279762) (lf 1116987273641361452) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7822338331541218279556) (lf 9150593986731289870426) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2023603) (lf 6125012668180596998164) (lf 2023603) (lf 2023603)) (lf 94568200896536)) (node (node (lf 2886000675) (lf 1026932871938015284) (lf 2886000675) (lf 2886000675)) (node (lf 123709085573325) (lf 1103496267847827476) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227913) (lf 828755800259641370) (lf 3227913) (lf 3227913)) (lf 10469851164)) (node (node (lf 11745452199) (lf 105560230330426) (lf 11745452199) (lf 11745452199)) (node (lf 1126020317460381850) (lf 1103478677137915946) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3318163) (lf 1044949469739221062) (lf 3318163) (lf 3318163)) (lf 918820094346887196))) (node (node (node (lf 112711552966797) (lf 112163608428616) (lf 112711552966797) (lf 112711552966797)) (node (lf 175926223028272) (lf 1035937872572366920) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258185) (lf 101166881308680) (lf 7047258185) (lf 7047258185)) (lf 954857688331354156)) (node (node (lf 1261025489527668744) (lf 8265006130714777223212) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 57729259986953) (lf 1117019159479009382) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523800631) (lf 855785094202769428) (lf 8523800631) (lf 8523800631)) (lf 8412490000317058220056)) (node (node (lf 125905692565667) (lf 125352782102580) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728707) (lf 1130525562327777302) (lf 1728707) (lf 1728707)) (node (lf 3211559) (lf 130854232637472) (lf 3211559) (lf 3211559)) (lf 1026906483658752028)) (node (node (lf 3691421747) (lf 1008922871206674490) (lf 3691421747) (lf 3691421747)) (node (lf 15101321423) (lf 134703329247300) (lf 15101321423) (lf 15101321423)) (lf 3408241) (lf 1026906484061798428)))) (node (node (node (node (lf 1204363) (lf 136350985551916) (lf 1204363) (lf 1204363)) (node (lf 135802505339063) (lf 8412616123096857378880) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369789603) (lf 138002668585030) (lf 15369789603) (lf 15369789603)) (lf 702645113813434392)) (node (node (lf 1812111379) (lf 14227947604) (lf 1812111379) (lf 1812111379)) (node (lf 13624713411) (lf 1026932872340865100) (lf 13624713411) (lf 13624713411)) (node (lf 7449960551) (lf 1071984262045827080) (lf 7449960551) (lf 7449960551)) (lf 981901276328181844)) (node (node (lf 2214830101) (lf 1035922479409578028) (lf 2214830101) (lf 2214830101)) (node (lf 981896882577490058) (lf 134703328296968) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2105581) (lf 828753600967917590) (lf 2105581) (lf 2105581)) (lf 864774699795087384)) (node (node (lf 1342130966965354539) (lf 9150485880549023481910) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1745049) (lf 16442245152) (lf 1745049) (lf 1745049)) (node (lf 3424567) (lf 8560172049193664806954) (lf 3424567) (lf 3424567)) (lf 1026906483658801180))) (node (node (node (lf 4630814725) (lf 105565330604086) (lf 4630814725) (lf 4630814725)) (node (lf 136352328261814) (lf 954868682575216704) (lf 136352328261814) (lf 136352328261814)) (node (lf 128108474179749) (lf 101165002031112) (lf 128108474179749) (lf 128108474179749)) (lf 954848891969896476)) (node (node (lf 46732801155093) (lf 15301853284) (lf 46732801155093) (lf 46732801155093)) (node (lf 125907571876035) (lf 1008922873220038740) (lf 125907571876035) (lf 125907571876035)) (node (lf 974947) (lf 8560027917512914272268) (lf 974947) (lf 974947)) (lf 136348771008632)) (node (node (lf 516119) (lf 954868679756480564) (lf 516119) (lf 516119)) (node (lf 1062963875027648652) (lf 1103496267310956556) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3252619) (lf 936831191234428950) (lf 3252619) (lf 3252619)) (lf 94568469331996)) (node (node (lf 103915460010125) (lf 8412724203990356328502) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376087579) (lf 1130500274633703462) (lf 6376087579) (lf 6376087579)) (node (lf 3162439) (lf 1044949475108126800) (lf 3162439) (lf 3162439)) (lf 7822320292945868685340))) (node (node (node (lf 1663115) (lf 15435874362) (lf 1663115) (lf 1663115)) (node (lf 4362592315) (lf 8265096218100487585864) (lf 4362592315) (lf 4362592315)) (node (lf 135805726941351) (lf 96760244731912) (lf 135805726941351) (lf 135805726941351)) (lf 14228217940)) (node (node (lf 1237015) (lf 8264961094718503436332) (lf 1237015) (lf 1237015)) (node (lf 8412670172896167501956) (lf 119855224012890) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859795) (lf 8191048004439824875540) (lf 1859795) (lf 1859795)) (lf 105563317338136)) (node (node (lf 15235063971) (lf 981901273039798324) (lf 15235063971) (lf 15235063971)) (node (lf 8265082710607389065360) (lf 134700240994326) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195149) (lf 936838887815544864) (lf 3195149) (lf 3195149)) (lf 7527046286976412385308)) (node (node (lf 16040452263) (lf 1026930672914726970) (lf 16040452263) (lf 16040452263)) (node (lf 745501) (lf 1130525563669954602) (lf 745501) (lf 745501)) (lf 3514795) (lf 954848890023739420))) (node (node (node (lf 7527046286980976582794) (lf 125357748158536) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106115691421873) (lf 1117002667207360584) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835899593) (lf 114361557975048) (lf 136904835899593) (lf 136904835899593)) (lf 116557292929076)) (node (node (lf 12416393365) (lf 8265060173910305767468) (lf 12416393365) (lf 12416393365)) (node (lf 57729796874249) (lf 134699569741832) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781943) (lf 7674728321559367811092) (lf 16577781943) (lf 16577781943)) (lf 1026904284635496472)) (node (node (lf 125355399856260) (lf 136347898544180) (lf 125355399856260) (lf 125355399856260)) (node (lf 1744981) (lf 1130494776270176282) (lf 1744981) (lf 1744981)) (node (lf 3195179) (lf 999906875724562464) (lf 3195179) (lf 3195179)) (lf 7084369465202851627036)) (node (node (lf 12282388643) (lf 116556688949306) (lf 12282388643) (lf 12282388643)) (node (lf 6510338129) (lf 134704134553680) (lf 6510338129) (lf 6510338129)) (lf 3391859) (lf 1035913684658733084))))) (node (node (node (node (node (lf 286739) (lf 100067101294636) (lf 286739) (lf 286739)) (node (lf 1387137825643986964) (lf 123152416636986) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101321425) (lf 1130514569895690302) (lf 15101321425) (lf 15101321425)) (lf 3449251)) (node (node (lf 1433739) (lf 116561923440716) (lf 1433739) (lf 1433739)) (node (lf 141300197695665) (lf 9150539935839179931724) (lf 141300197695665) (lf 141300197695665)) (node (lf 136355080077512) (lf 104458302767112) (lf 136355080077512) (lf 136355080077512)) (lf 981884783653765174)) (node (node (lf 120407060603027) (lf 8486457131592242069548) (lf 120407060603027) (lf 120407060603027)) (node (lf 127557309112516) (lf 16441933832) (lf 127557309112516) (lf 127557309112516)) (node (lf 25233924214) (lf 8560226080294565445652) (lf 25233924214) (lf 25233924214)) (lf 8412535036313332006936)) (node (node (lf 161635054706722) (lf 1026920777309962294) (lf 161635054706722) (lf 161635054706722)) (node (lf 117112149942421) (lf 137999044624410) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211569) (lf 8560054952304818077732) (lf 3211569) (lf 3211569)) (lf 8264961085922410414108))) (node (node (node (lf 1597603) (lf 13422362676) (lf 1597603) (lf 1597603)) (node (lf 100617327796375) (lf 8265060184905422045248) (lf 100617327796375) (lf 100617327796375)) (node (lf 57731139018789) (lf 1103496271471706186) (lf 57731139018789) (lf 57731139018789)) (lf 954846692946640920)) (node (node (lf 10403094675) (lf 14630600794) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 1117004865827848268) (lf 1613893) (lf 1613893)) (node (lf 16040902830) (lf 8191020978444014092300) (lf 16040902830) (lf 16040902830)) (lf 116557561708628)) (node (node (lf 103364630364308) (lf 954863182198259764) (lf 103364630364308) (lf 103364630364308)) (node (lf 44535388872717) (lf 138002265882632) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153058959936815292) (lf 855785094336987158) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 9150539907251877609496)) (node (node (lf 95668988559498) (lf 918834386655871030) (lf 95668988559498) (lf 95668988559498)) (node (lf 1646745) (lf 138004682096672) (lf 1646745) (lf 1646745)) (node (lf 3473723) (lf 1044939579503476798) (lf 3473723) (lf 3473723)) (lf 7379562406379015110684))) (node (node (node (lf 13221666949) (lf 125356540198966) (lf 13221666949) (lf 13221666949)) (node (lf 34638576115755) (lf 9150593972437638709312) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003074083391570215076) (lf 82465519747080) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1116978478823964700)) (node (node (lf 117108525670547) (lf 1032298) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377215173) (lf 1035944470984310868) (lf 125908377215173) (lf 125908377215173)) (node (lf 2023669) (lf 675621310113693716) (lf 2023669) (lf 2023669)) (lf 7379400274593406222360)) (node (node (lf 53328528777241) (lf 981894675969933364) (lf 53328528777241) (lf 53328528777241)) (node (lf 16040714443) (lf 137998641659924) (lf 16040714443) (lf 16040714443)) (node (lf 3449251) (lf 8560226081394077073430) (lf 3449251) (lf 3449251)) (lf 109961632350236)) (node (node (lf 8707709976289488486540) (lf 1026920779055136822) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232909840411) (lf 1103492970520854566) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408201) (lf 936856480001867844) (lf 3408201) (lf 3408201)) (lf 900805695837372444))) (node (node (node (lf 86321394720901) (lf 112163071557696) (lf 86321394720901) (lf 86321394720901)) (node (lf 106115691372719) (lf 1008916274808094792) (lf 106115691372719) (lf 106115691372719)) (node (lf 1908841) (lf 114354578259976) (lf 1908841) (lf 1908841)) (lf 15436144742)) (node (node (lf 12282159251) (lf 954857684640153644) (lf 12282159251) (lf 12282159251)) (node (lf 179227241013314) (lf 1117015860944126048) (lf 179227241013314) (lf 179227241013314)) (node (lf 2007269) (lf 81368558338068) (lf 2007269) (lf 2007269)) (lf 123155503644696)) (node (node (lf 15235113123) (lf 1008926169741606964) (lf 15235113123) (lf 15235113123)) (node (lf 1728595) (lf 138001058545686) (lf 1728595) (lf 1728595)) (node (lf 3424537) (lf 93463186325536) (lf 3424537) (lf 3424537)) (lf 819740897712701468)) (node (node (lf 106114751783085) (lf 981896874993221690) (lf 106114751783085) (lf 106114751783085)) (node (lf 696349) (lf 138000521019440) (lf 696349) (lf 696349)) (lf 3457383) (lf 981870487788011548)))) (node (node (node (node (lf 1138821) (lf 112161729380396) (lf 1138821) (lf 1138821)) (node (lf 11437512784544503578662) (lf 125352782102586) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1859683) (lf 1103509464806129726) (lf 1859683) (lf 1859683)) (lf 3219847)) (node (node (lf 1695919) (lf 13691076684) (lf 1695919) (lf 1695919)) (node (lf 1153027620231151792) (lf 8486484170782192386124) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1630363545429098538) (lf 999906875724562440) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 116557561364538)) (node (node (lf 1286173) (lf 8265123224305089069100) (lf 1286173) (lf 1286173)) (node (lf 1486246157188948034) (lf 134701314785288) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 16712016057) (lf 101165136347158) (lf 16712016057) (lf 16712016057)) (lf 1008889885857628184)) (node (node (lf 819750800901554310) (lf 8265006136212335362102) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 2023647) (lf 1130534358689366042) (lf 2023647) (lf 2023647)) (node (lf 3391797) (lf 101166210400294) (lf 3391797) (lf 3391797)) (lf 819740902544556060))) (node (node (node (lf 1409359877) (lf 15033172020) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651925158) (lf 918839885556187200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1603338648727093284) (lf 1103509466014089296) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 83571944439832)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (node (lf 46734412161093) (lf 8486484175180238897236) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407076245678) (lf 6272586616372495335436) (lf 131407076245678) (lf 131407076245678)) (lf 1117012563684425818)) (node (node (lf 270363) (lf 105557411708980) (lf 270363) (lf 270363)) (node (lf 112713566560397) (lf 138004279394312) (lf 112713566560397) (lf 112713566560397)) (node (lf 17249018081) (lf 999900282413105174) (lf 17249018081) (lf 17249018081)) (lf 9150593950447406153752)) (node (node (lf 24741897609229) (lf 8412670160794827784246) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711852233) (lf 1103486373316771876) (lf 16711852233) (lf 16711852233)) (node (lf 3408193) (lf 999906881764573252) (lf 3408193) (lf 3408193)) (lf 8265006121918684200988))) (node (node (node (lf 145137145552900) (lf 12885426234) (lf 145137145552900) (lf 145137145552900)) (node (lf 1414164371814563866) (lf 7822338331533634011208) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 61029942616103) (lf 936831191234035720) (lf 61029942616103) (lf 61029942616103)) (lf 12214951990)) (node (node (lf 117108525670533) (lf 918828887084269612) (lf 117108525670533) (lf 117108525670533)) (node (lf 125907840311429) (lf 8412724223781565628506) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056439) (lf 7674521155976508391444) (lf 2056439) (lf 2056439)) (lf 8412417942723020161048)) (node (node (lf 1335331) (lf 109959619084340) (lf 1335331) (lf 1335331)) (node (lf 6510223437) (lf 138001058529300) (lf 6510223437) (lf 6510223437)) (node (lf 3383707) (lf 101165404782618) (lf 3383707) (lf 3383707)) (lf 123155772080156)) (node (node (lf 11879702695) (lf 918839882200645690) (lf 11879702695) (lf 11879702695)) (node (lf 1126021967331868874) (lf 1130525563401519142) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178833) (lf 8560226106682844512324) (lf 3178833) (lf 3178833)) (lf 8412634117704157593628))) (node (node (node (lf 95118293049477) (lf 12885770304) (lf 95118293049477) (lf 95118293049477)) (node (lf 105565935550638) (lf 1026930673317609544) (lf 105565935550638) (lf 105565935550638)) (node (lf 7047274569) (lf 1044925280483049480) (lf 7047274569) (lf 7047274569)) (lf 16644137080)) (node (node (lf 13745439023113) (lf 1116987273641410604) (lf 13745439023113) (lf 13745439023113)) (node (lf 40136939708425) (lf 9150621013826612281444) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147495) (lf 1044916484389994516) (lf 8121147495) (lf 8121147495)) (lf 136349643374616)) (node (node (lf 55528894341157) (lf 1035951066443415604) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916739) (lf 134700241305622) (lf 14295916739) (lf 14295916739)) (node (lf 3195173) (lf 114361557975072) (lf 3195173) (lf 3195173)) (lf 954848888547082268)) (node (node (lf 105564995960976) (lf 1117004865827602490) (lf 105564995960976) (lf 105564995960976)) (node (lf 69825498701915) (lf 1103509463866605616) (lf 69825498701915) (lf 69825498701915)) (lf 3457387) (lf 1008892085552283676)))) (node (node (node (node (lf 1204359) (lf 125355869110316) (lf 1204359) (lf 1204359)) (node (lf 101717107957911) (lf 8456585274) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181492323) (lf 1103512763743715396) (lf 7181492323) (lf 7181492323)) (lf 3408255)) (node (node (lf 14027202705) (lf 123159530176596) (lf 14027202705) (lf 14027202705)) (node (lf 4765294659) (lf 1008918473831350348) (lf 4765294659) (lf 4765294659)) (node (lf 15906676909) (lf 1044946171204288520) (lf 15906676909) (lf 15906676909)) (lf 1008916276754251848)) (node (node (lf 15944730714125) (lf 9150593961442522431532) (lf 15944730714125) (lf 15944730714125)) (node (lf 8043708269824413548682) (lf 16845832200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056429) (lf 738672806958759958) (lf 2056429) (lf 2056429)) (lf 7822284261949826400280)) (node (node (lf 58827831877675) (lf 7822320307239519846454) (lf 58827831877675) (lf 58827831877675)) (node (lf 1843413) (lf 16845832224) (lf 1843413) (lf 1843413)) (node (lf 3522869) (lf 8560081977201117233194) (lf 3522869) (lf 3522869)) (lf 954848888547131420))) (node (node (node (lf 2483134469) (lf 16643981364) (lf 2483134469) (lf 2483134469)) (node (lf 9076653868811560468630) (lf 8486457142587358347328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 130307497681093) (lf 76967961526280) (lf 130307497681093) (lf 130307497681093)) (lf 819740903416971292)) (node (node (lf 29139004465171) (lf 126459138850916) (lf 29139004465171) (lf 29139004465171)) (node (lf 97926090784102505085681668) (lf 8412724220483030745172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 202317522337872) (lf 765688905285763084) (lf 202317522337872) (lf 202317522337872)) (lf 1117015862219309152)) (node (node (lf 221207) (lf 126450682773556) (lf 221207) (lf 221207)) (node (lf 1062963875027697860) (lf 134702523580428) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3162371) (lf 7674728322658879438870) (lf 3162371) (lf 3162371)) (lf 1116976278525526040)) (node (node (lf 95119232770189) (lf 8265123229802647207990) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711950489) (lf 1103509463061299236) (lf 16711950489) (lf 16711950489)) (node (lf 3178821) (lf 127555697705030) (lf 3178821) (lf 3178821)) (lf 9150449837458353291292))) (node (node (node (lf 1155211) (lf 14630469690) (lf 1155211) (lf 1155211)) (node (lf 12684992669) (lf 918844282260521032) (lf 12684992669) (lf 12684992669)) (node (lf 128108608643239) (lf 882790193923571720) (lf 128108608643239) (lf 128108608643239)) (lf 13691314252)) (node (node (lf 954846693886673028) (lf 94566456131628) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8412634141899923931268) (lf 1008926171754922074) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056419) (lf 6272586620770541846548) (lf 2056419) (lf 2056419)) (lf 10200973336)) (node (node (lf 11208532131) (lf 1035940071326974004) (lf 11208532131) (lf 11208532131)) (node (lf 123709085556937) (lf 1103509461987557396) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260681) (lf 999900282681540634) (lf 3260681) (lf 3260681)) (lf 136349911810076)) (node (node (lf 12819226795) (lf 1116998268757737530) (lf 12819226795) (lf 12819226795)) (node (lf 794715) (lf 1130500274902138922) (lf 794715) (lf 794715)) (node (lf 3408225) (lf 1071984262045827142) (lf 3408225) (lf 3408225)) (lf 8043735265026314502172))) (node (node (node (lf 6346382602072256233604) (lf 116561655005256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 175926223028256) (lf 9150620998433449492552) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500738633) (lf 104465953177608) (lf 66527500738633) (lf 66527500738633)) (lf 981879286095626284)) (node (node (lf 101715094462613) (lf 7527172396562072010796) (lf 101715094462613) (lf 101715094462613)) (node (lf 57729796874309) (lf 126452293779558) (lf 57729796874309) (lf 57729796874309)) (node (lf 2040055) (lf 909828289731313684) (lf 2040055) (lf 2040055)) (lf 83566776451096)) (node (node (lf 125905692565637) (lf 126450951569460) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728659) (lf 1103509462121775126) (lf 1728659) (lf 1728659)) (node (lf 3227943) (lf 104458302767136) (lf 3227943) (lf 3227943)) (lf 1116978477548339228)) (node (node (lf 3959857203) (lf 1026937269984591930) (lf 3959857203) (lf 3959857203)) (node (lf 14967070927) (lf 16443179078) (lf 14967070927) (lf 14967070927)) (lf 3457393) (lf 1026906485403975708)))) (node (node (node (node (lf 1335435) (lf 11543756844) (lf 1335435) (lf 1335435)) (node (lf 101717107859607) (lf 8486403099391829803072) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007363) (lf 138003608223814) (lf 15504007363) (lf 15504007363)) (lf 10201653272)) (node (node (lf 3422724115) (lf 136353669906516) (lf 3422724115) (lf 3422724115)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (node (lf 8523735147) (lf 5534689831825006821388) (lf 8523735147) (lf 8523735147)) (lf 1008922874092453972)) (node (node (lf 1946329101) (lf 1035922480751755308) (lf 1946329101) (lf 1946329101)) (node (lf 981897982089117834) (lf 138001863180296) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105533) (lf 747680006213517334) (lf 2105533) (lf 2105533)) (lf 8412616101106624823320)) (node (node (lf 1342130966965346338) (lf 900819989488533558) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1843401) (lf 138002265882656) (lf 1843401) (lf 1843401)) (node (lf 3522871) (lf 1044928579018211370) (lf 3522871) (lf 3522871)) (lf 1035913683047759900))) (node (node (node (lf 10000375941) (lf 109963377180726) (lf 10000375941) (lf 10000375941)) (node (lf 1116998273120780440) (lf 8265123235300205346880) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 130307497435301) (lf 81368558239752) (lf 130307497435301) (lf 130307497435301)) (lf 954848892238331932)) (node (node (lf 46732801187861) (lf 15435907174) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111747289283) (lf 1026937270387376212) (lf 117111747289283) (lf 117111747289283)) (node (lf 974899) (lf 8560054939110678544396) (lf 974899) (lf 974899)) (lf 85772107743256)) (node (node (lf 778263) (lf 1008911876090232884) (lf 778263) (lf 778263)) (node (lf 14027448523) (lf 1103509461450686476) (lf 14027448523) (lf 14027448523)) (node (lf 3260675) (lf 999881586957139990) (lf 3260675) (lf 3260675)) (lf 10469408796)) (node (node (lf 130303739076749) (lf 1008906379203444790) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586635) (lf 138001058676774) (lf 6107586635) (lf 6107586635)) (node (lf 3211591) (lf 1071984267011932264) (lf 3211591) (lf 3211591)) (lf 8043681221830785957916))) (node (node (node (lf 1155085) (lf 868410) (lf 1155085) (lf 1155085)) (node (lf 69823350956091) (lf 8412670170690432434248) (lf 69823350956091) (lf 69823350956091)) (node (lf 1108016365787996386) (lf 12348293128) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 14630871130)) (node (node (lf 3691192343) (lf 8412535047308448284716) (lf 3691192343) (lf 3691192343)) (node (lf 56629748359235) (lf 9150612004428334268512) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859763) (lf 765693303332274196) (lf 1859763) (lf 1859763)) (lf 109961363914776)) (node (node (lf 11476983971) (lf 1008922871206674484) (lf 11476983971) (lf 11476983971)) (node (lf 941365585509941392) (lf 137998775877654) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3244301) (lf 1044925280483049504) (lf 3244301) (lf 3244301)) (lf 7822194192156302082076)) (node (node (lf 16040583343) (lf 1035937872303685690) (lf 16040583343) (lf 16040583343)) (node (lf 794709) (lf 1103509463463952426) (lf 794709) (lf 794709)) (lf 3391845) (lf 9150539909450900865052))) (node (node (node (lf 1187979) (lf 126457259802696) (lf 1187979) (lf 1187979)) (node (lf 106115691389105) (lf 8043735291414593568844) (lf 106115691389105) (lf 106115691389105)) (node (lf 1117020816129425608) (lf 122058139484168) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 119856096297012)) (node (node (lf 101165338640532) (lf 8486421102795223040044) (lf 101165338640532) (lf 101165338640532)) (node (lf 12101532530700077006856) (lf 134700106678280) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2023607) (lf 8191237155624174780436) (lf 2023607) (lf 2023607)) (lf 1116976278525083672)) (node (node (lf 1026915284114751620) (lf 918834384642457654) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5704933445) (lf 1130496975293464602) (lf 5704933445) (lf 5704933445)) (node (lf 3244331) (lf 1044942872669356064) (lf 3244331) (lf 3244331)) (lf 7379517370382741323804)) (node (node (lf 12282388627) (lf 1008926169741606970) (lf 12282388627) (lf 12282388627)) (node (lf 6510338081) (lf 138002669437008) (lf 6510338081) (lf 6510338081)) (lf 3252619) (lf 1116978477548781596))))) (node (node (node (node (node (lf 548899) (lf 11543199788) (lf 548899) (lf 548899)) (node (lf 169328347742228) (lf 1117015860944044090) (lf 169328347742228) (lf 169328347742228)) (node (lf 17248821471) (lf 1103496270666399806) (lf 17248821471) (lf 17248821471)) (lf 3473785)) (node (node (lf 1695883) (lf 119860458373196) (lf 1695883) (lf 1695883)) (node (lf 869299194305118384) (lf 954875279644983372) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076801067) (lf 936853181466918920) (lf 61030076801067) (lf 61030076801067)) (lf 1008906381418037302)) (node (node (lf 85772310036618) (lf 954857686116761644) (lf 85772310036618) (lf 85772310036618)) (node (lf 1663051) (lf 16844587016) (lf 1663051) (lf 1663051)) (node (lf 25233924200) (lf 8560289130689348747284) (lf 25233924200) (lf 25233924200)) (lf 819738703521300504)) (node (node (lf 1324114369164140578) (lf 100062672142390) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14295802005) (lf 1130514567479771162) (lf 14295802005) (lf 14295802005)) (node (lf 3244337) (lf 828759099465662500) (lf 3244337) (lf 3244337)) (lf 8412535038512355262492))) (node (node (node (lf 7158066364012550996100) (lf 13690830900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015642742935) (lf 8486421113790339317824) (lf 105015642742935) (lf 105015642742935)) (node (lf 1603338648727339076) (lf 1103509465611436106) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 981868290710913048)) (node (node (lf 12013707411) (lf 136354072559706) (lf 12013707411) (lf 12013707411)) (node (lf 42336097181763) (lf 112158642618444) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407076245678) (lf 5682272791614206427148) (lf 131407076245678) (lf 131407076245678)) (lf 1008926172627337306)) (node (node (lf 103364630364300) (lf 981884780365135924) (lf 103364630364300) (lf 103364630364300)) (node (lf 114912724082885) (lf 134704133701640) (lf 114912724082885) (lf 114912724082885)) (node (lf 1720444884563640414) (lf 882806692101259286) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 954846692342661144)) (node (node (lf 1417261) (lf 918834387998048310) (lf 1417261) (lf 1417261)) (node (lf 2039961) (lf 1103473179177041956) (lf 2039961) (lf 2039961)) (node (lf 3522875) (lf 1071961177267748926) (lf 3522875) (lf 3522875)) (lf 7527136358968959959068))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (node (lf 34638576050203) (lf 1008911878103760960) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003074085041038983332) (lf 101165136265224) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 85771236130844)) (node (node (lf 86321931657349) (lf 16644030584) (lf 86321931657349) (lf 86321931657349)) (node (lf 125907571875973) (lf 1117009263874359380) (lf 125907571875973) (lf 125907571875973)) (node (lf 2007267) (lf 828744804740546580) (lf 2007267) (lf 2007267)) (lf 7822122132363240767512)) (node (node (lf 53330676293661) (lf 1008916274136809524) (lf 53330676293661) (lf 53330676293661)) (node (lf 16040845519) (lf 1103473178103300116) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 8560289131788860375062) (lf 3482023) (lf 3482023)) (lf 112160655638556)) (node (node (lf 8707709974640019669132) (lf 1035927978309894198) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610245066907) (lf 1130514568285077542) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457353) (lf 999906875724578884) (lf 3457353) (lf 3457353)) (lf 7822338307344378200092))) (node (node (node (lf 95118293082253) (lf 116561118134336) (lf 95118293082253) (lf 95118293082253)) (node (lf 105565935550638) (lf 9150593976835685220424) (lf 105565935550638) (lf 105565935550638)) (node (lf 7047274597) (lf 122052099178504) (lf 7047274597) (lf 7047274597)) (lf 1106026)) (node (node (lf 819738705199775878) (lf 1008900880973905964) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1646665) (lf 123153758896224) (lf 1646665) (lf 1646665)) (node (lf 2007253) (lf 909808493555613716) (lf 2007253) (lf 2007253)) (lf 125354526933016)) (node (node (lf 8338730055520019054755) (lf 1117012562409111604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12470404363979179180050) (lf 1103486372377247766) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3490073) (lf 96761721258016) (lf 3490073) (lf 3490073)) (lf 85765799706652)) (node (node (lf 106114751766673) (lf 1008918473160097850) (lf 106114751766673) (lf 106114751766673)) (node (lf 630813) (lf 1130514568956166192) (lf 630813) (lf 630813)) (lf 3359083) (lf 9150566931048665137180)))) (node (node (node (node (lf 1204357) (lf 116559775957036) (lf 1204357) (lf 1204357)) (node (lf 11437512784544503578646) (lf 126450951569466) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6913040483) (lf 134703328313412) (lf 6913040483) (lf 6913040483)) (lf 3416479)) (node (node (lf 927837190414745734) (lf 136353133035596) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1153027620231119024) (lf 981896876067078220) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1630363545428901930) (lf 1044942872669356040) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 119856096297018)) (node (node (lf 18143888236565) (lf 981879283881033772) (lf 18143888236565) (lf 18143888236565)) (node (lf 120410416455883) (lf 134701985955848) (lf 120410416455883) (lf 120410416455883)) (node (lf 9445854497302812360888) (lf 82468069965846) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1026904284635545624)) (node (node (lf 1035923583015338118) (lf 864791191127326774) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1826967) (lf 137999849668640) (lf 1826967) (lf 1826967)) (node (lf 3424565) (lf 999900283486847014) (lf 3424565) (lf 3424565)) (lf 864776894657544220))) (node (node (node (lf 2483101701) (lf 15301640244) (lf 2483101701) (lf 2483101701)) (node (lf 9076653869361651925142) (lf 8043735284817523802176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 130307766132963) (lf 1103509466953613406) (lf 130307766132963) (lf 130307766132963)) (lf 10470121500)) (node (node (lf 14161240211) (lf 15033253984) (lf 14161240211) (lf 14161240211)) (node (lf 55530505183301) (lf 981901274113589332) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449944113) (lf 828747003226963980) (lf 7449944113) (lf 7449944113)) (lf 119856096591962)) (node (node (lf 270359) (lf 116553870164020) (lf 270359) (lf 270359)) (node (lf 130306155323589) (lf 134706147213320) (lf 130306155323589) (lf 130306155323589)) (node (lf 17249018049) (lf 1044936278686892054) (lf 17249018049) (lf 17249018049)) (lf 1008889887871205400)) (node (node (lf 26941055082509) (lf 954863183674900534) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295834777) (lf 1103489671851704356) (lf 14295834777) (lf 14295834777)) (node (lf 3440961) (lf 1044942878038360132) (lf 3440961) (lf 3440961)) (lf 8412580074508629049372))) (node (node (node (lf 1188989885655097348) (lf 13422362682) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1414162721943142426) (lf 8043699260418551283784) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731273252903) (lf 999881586956746760) (lf 57731273252903) (lf 57731273252903)) (lf 1138746)) (node (node (lf 702645114753925252) (lf 1008900880973856812) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 125908377182341) (lf 8486511200076538052698) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023651) (lf 8191029990041315360788) (lf 2023651) (lf 2023651)) (lf 9150287705672744402968)) (node (node (lf 2617548835) (lf 981896874993221684) (lf 2617548835) (lf 2617548835)) (node (lf 6510223433) (lf 1103489670777962516) (lf 6510223433) (lf 6510223433)) (node (lf 3178761) (lf 855768595756744730) (lf 3178761) (lf 3178761)) (lf 125354795368476)) (node (node (lf 12819243183) (lf 954868679756480570) (lf 12819243183) (lf 12819243183)) (node (lf 1126021967331868826) (lf 1103509463195516966) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277139) (lf 8781695121958818873412) (lf 3277139) (lf 3277139)) (lf 918820093004709916))) (node (node (node (lf 112710479093893) (lf 136352327729216) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819284142) (lf 9150611991234194735176) (lf 12819284142) (lf 12819284142)) (node (lf 66527500755017) (lf 936839987327189000) (lf 66527500755017) (lf 66527500755017)) (lf 1138814)) (node (node (lf 18143619768329) (lf 94566456180780) (lf 18143619768329) (lf 18143619768329)) (node (lf 57729796874311) (lf 1035953267077333092) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121147447) (lf 8191093040436098662420) (lf 8121147447) (lf 8121147447)) (lf 10201579544)) (node (node (lf 55528894275589) (lf 1117015860944044084) (lf 55528894275589) (lf 55528894275589)) (node (lf 14295916691) (lf 1130514567211335702) (lf 14295916691) (lf 14295916691)) (node (lf 3227941) (lf 122058139484192) (lf 3227941) (lf 3227941)) (lf 981870486713958428)) (node (node (lf 105564995944592) (lf 112158642372666) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101321435) (lf 1130534360165761072) (lf 15101321435) (lf 15101321435)) (lf 3285391) (lf 9150593952646429409308)))) (node (node (node (node (lf 1335431) (lf 126455380754476) (lf 1335431) (lf 1335431)) (node (lf 105015777091751) (lf 136347898544186) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504023779) (lf 138002265882694) (lf 15504023779) (lf 15504023779)) (lf 3441023)) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (node (lf 5570601027) (lf 9150593979034708475980) (lf 5570601027) (lf 5570601027)) (node (lf 15906480301) (lf 999913472794427400) (lf 15906480301) (lf 15906480301)) (lf 981896878281670732)) (node (node (lf 1946378261) (lf 1008900882987483180) (lf 1946378261) (lf 1946378261)) (node (lf 927853687049044106) (lf 134702925594632) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056381) (lf 7674584207470803320854) (lf 2056381) (lf 2056381)) (lf 8265006119719660945432)) (node (node (lf 1342104577746755618) (lf 8265042165009354391606) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1745097) (lf 134702925594656) (lf 1745097) (lf 1745097)) (node (lf 3359031) (lf 909828291207708714) (lf 3359031) (lf 3359031)) (lf 981870486714007580))) (node (node (node (lf 4630618117) (lf 1032244) (lf 4630618117) (lf 4630618117)) (node (lf 106115288719513) (lf 954868681233039424) (lf 106115288719513) (lf 106115288719513)) (node (lf 125909316706469) (lf 675621309442588680) (lf 125909316706469) (lf 125909316706469)) (lf 85771235573788)) (node (node (lf 29139004497941) (lf 15301689444) (lf 29139004497941) (lf 29139004497941)) (node (lf 97926681079912863791333380) (lf 1008922871877861460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 202317522337840) (lf 855760899175350284) (lf 202317522337840) (lf 202317522337840)) (lf 136348770959466)) (node (node (lf 516123) (lf 8456192052) (lf 516123) (lf 516123)) (node (lf 1062963875027697804) (lf 1130507969470382092) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3187075) (lf 8191237156723686408214) (lf 3187075) (lf 3187075)) (lf 83571340296216)) (node (node (lf 97318390243469) (lf 8412697182392592056374) (lf 97318390243469) (lf 97318390243469)) (node (lf 1117015867118911640) (lf 1103512761596231716) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3195205) (lf 130854232637510) (lf 3195205) (lf 3195205)) (lf 864776898818342940))) (node (node (node (lf 1269899) (lf 15033172026) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 9150503904843137646664) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 90162369658888) (lf 131407277777063) (lf 131407277777063)) (lf 13691347020)) (node (node (lf 954848892909928580) (lf 7527091331768779194412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8412670170696942895236) (lf 1035947768177016922) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056403) (lf 828747003763834900) (lf 2056403) (lf 2056403)) (lf 100065759117336)) (node (node (lf 11476967587) (lf 1117004865827602484) (lf 11476967587) (lf 11476967587)) (node (lf 123709085556881) (lf 1130531059751780372) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293449) (lf 8191210137324945391642) (lf 3293449) (lf 3293449)) (lf 10470015004)) (node (node (lf 16040452267) (lf 918844280247222330) (lf 16040452267) (lf 16040452267)) (node (lf 745557) (lf 138001058709546) (lf 745557) (lf 745557)) (node (lf 3440993) (lf 8781695128555888640080) (lf 3440993) (lf 3440993)) (lf 8265096193911231774748))) (node (node (node (lf 7526974222789667537028) (lf 119860189937736) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 175926222913568) (lf 1035937873914544200) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121032777) (lf 107764488110088) (lf 8121032777) (lf 8121032777)) (lf 1116987274916986924)) (node (node (lf 10268893333) (lf 8412616112101741101100) (lf 10268893333) (lf 10268893333)) (node (lf 44535120437257) (lf 1117019159881777254) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130743) (lf 936849887495585812) (lf 16712130743) (lf 16712130743)) (lf 954846689523826712)) (node (node (lf 94569074278532) (lf 126452293746740) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569923) (lf 1130534358420930582) (lf 14698569923) (lf 14698569923)) (node (lf 3309863) (lf 107756837699616) (lf 3309863) (lf 3309863)) (lf 85770363109404)) (node (node (lf 3557187603) (lf 116555346772026) (lf 3557187603) (lf 3557187603)) (node (lf 123160269373646) (lf 16845832262) (lf 123160269373646) (lf 123160269373646)) (lf 3482023) (lf 1035913683316555804)))) (node (node (node (node (lf 1597579) (lf 12214255668) (lf 1597579) (lf 1597579)) (node (lf 135802102669463) (lf 9150485886046581620800) (lf 135802102669463) (lf 135802102669463)) (node (lf 15504007331) (lf 134705744511046) (lf 15504007331) (lf 15504007331)) (lf 83571943833624)) (node (node (lf 5570207763) (lf 14228111444) (lf 5570207763) (lf 5570207763)) (node (lf 15235326147) (lf 1026932873683042380) (lf 15235326147) (lf 15235326147)) (node (lf 8523735143) (lf 666609712812425228) (lf 8523735143) (lf 8523735143)) (lf 1035944471588290644)) (node (node (lf 86322065875085) (lf 1116987273641803820) (lf 86322065875085) (lf 86322065875085)) (node (lf 1679437) (lf 16442245128) (lf 1679437) (lf 1679437)) (node (lf 2007277) (lf 7674593214670058078230) (lf 2007277) (lf 2007277)) (lf 8043735262827291246616)) (node (node (lf 783720904639398026) (lf 7822338321638029361206) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 2040033) (lf 134705073340448) (lf 2040033) (lf 2040033)) (node (lf 3359035) (lf 1044936280431722544) (lf 3359035) (lf 3359035)) (lf 85769020981276))) (node (node (node (lf 11074117765) (lf 112162400469046) (lf 11074117765) (lf 11074117765)) (node (lf 136351858475160) (lf 8412724209487914467392) (lf 136351858475160) (lf 136351858475160)) (node (lf 9003074085041039229124) (lf 936830091722391560) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 981870490002604060)) (node (node (lf 83418980732527781374738436) (lf 136354877866086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 125907840311491) (lf 9150611997831264501844) (lf 125907840311491) (lf 125907840311491)) (node (lf 811059) (lf 8560081960708442816524) (lf 811059) (lf 811059)) (lf 702645108243398680)) (node (node (lf 778303) (lf 1026926274868150324) (lf 778303) (lf 778303)) (node (lf 14966989007) (lf 1103464382010146836) (lf 14966989007) (lf 14966989007)) (node (lf 3293443) (lf 1044917583901933590) (lf 3293443) (lf 3293443)) (lf 100066027552796)) (node (node (lf 6936768500368374268044) (lf 9150593966940080570422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107586587) (lf 1130507971215212582) (lf 6107586587) (lf 6107586587)) (node (lf 3227975) (lf 882809985267433534) (lf 3227975) (lf 3227975)) (lf 8265042150715703230492))) (node (node (node (lf 1206988891270258692) (lf 16643981370) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 69823350956087) (lf 9150539933640156676168) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076870068535266394278) (lf 107756703186952) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 15033491552)) (node (node (lf 1252030384833749010) (lf 819749697295401004) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 179225227747394) (lf 1026943868799320160) (lf 179225227747394) (lf 179225227747394)) (node (lf 1728691) (lf 101165002129428) (lf 1728691) (lf 1728691)) (lf 112160387203096)) (node (node (lf 12013854883) (lf 1026937269984591924) (lf 12013854883) (lf 12013854883)) (node (lf 1008921229322190992) (lf 1130494776001740822) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293453) (lf 101166210138144) (lf 3293453) (lf 3293453)) (lf 8043555121041219354652)) (node (node (lf 1450033) (lf 109958276907066) (lf 1450033) (lf 1450033)) (node (lf 794701) (lf 1130507971886301232) (lf 794701) (lf 794701)) (lf 3424613) (lf 954848891365916700))) (node (node (node (lf 1187975) (lf 13422641224) (lf 1187975) (lf 1187975)) (node (lf 141300197744825) (lf 8265096220299510841420) (lf 141300197744825) (lf 141300197744825)) (node (lf 136355080093924) (lf 127555697704968) (lf 136355080093924) (lf 136355080093924)) (lf 126452897726516)) (node (node (lf 1269787) (lf 9150503889449974857772) (lf 1269787) (lf 1269787)) (node (lf 14027399365) (lf 134700240912392) (lf 14027399365) (lf 14027399365)) (node (lf 2039929) (lf 936830091722801172) (lf 2039929) (lf 2039929)) (lf 83571339853848)) (node (node (lf 125355869642884) (lf 954863182198292534) (lf 125355869642884) (lf 125355869642884)) (node (lf 5704818709) (lf 1130500273828397082) (lf 5704818709) (lf 5704818709)) (node (lf 3309867) (lf 114354578571296) (lf 3309867) (lf 3309867)) (lf 7527091322972686172188)) (node (node (lf 100067571941522) (lf 119853881704506) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332689952801) (lf 134705074077790) (lf 53332689952801) (lf 53332689952801)) (lf 3375481) (lf 85770363551772))))))
set_option maxRecDepth 524288 in
private def p22678 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4dc5d08343141e066c6028e4517f1066e0818a0f17420d1c0bf8b3105e2020c046808b053212240cd818f029a067429d857c8337112474b85bd03d618340d3857b0335283e09b8ba116620d0c0468103141e3014135827d17f1283e5d08347099a1354231813702fe02342448a0f08a22ef2598c13716623a845b28e4117b13a865d0834716622f5e0bf84d5099a118c081891d08a212c45dd4b31826e2cc45b28bd717b12cc65d0834702fe0d0c19f84d5099a118c0818ea11d562cc47428b60966304b45984eab8a2a017419183371d5327ac4f784a113d13a9e19f8c1a9d4b012c0e6808e9d47020c04681ea9d432f1c48e4e9f868e3a760ed84a897430eec5d04e8583963a125d0c12d17412fde601826b04fa2fda5decbbf04d609f45de4e9b8056018a74cc08303d93a5e14c82f105c13a567148537089212922c1c1a90b05399e1a284a897af39145eb4b8d87da399c5c6460f89120c322fdc60f0bf6130a749c25d10713a462a985869d1f00bc0264e8d889212b2745cba5099a135c1c9457f8ba615fa71ac0591c6916e62fe85b89d13055c0e24e8781462e722e1c5a90b853a1602a81b303413a0e0e884a89d0300fc0da815702ed2f565ea824717bd2d9602c8b649c9305547244e4b8086392a73fc5530ab92d0e0258b428b1b183c2c64e7d9c3602940954e7784ba09ca735c1cb0349397613b85b10a0e16cc3044e238c2a168630785a0968b02445a2455f8afe174c2af4b838c0616ba5b2c15d03a606925acc6090ccd2d160db81ea96870734711466789d6140a301c6050c050fb642e88c50a2e144c1f6825704ba098c4368849051608e411b88c3106613ac0fa866716862d043758517016602dc0788753024a2e945804b43846e1bac4198b831c2a39f2333c85d118a0fb413188490a2e144c12b825d10da0a2c41981f50472230c275823716f22e945ae86671683080c2ccc5950b66182428243ed90ba16645bc8ba51cba2d745a283ed0ccf1bac0768b068b33166473b43ed9cd60fb22ccc0e9025e2da43338b65168203c42cc82191601166642e88c5109207e4279820f0b32183c2d0824a96832d045d2821901ce028c5a14b4196b239745a04b6596ca2e065d28b809cd7185430785a11cd539de37583ed0c2a183c2d08e7687db144445288c5074e230c70b83ed074222ba73ec0eb040539ee0fa82029cf307d41254b838472383c4614b6997322e0c5d2812f16d139de735885c9ceb11242514e7383ea0802738c057034639be0108e1a9cdb07e4131824a9cd7092c0fa88329cd30d0425446118c26184470b4e6796fa12245c34e65868e12a2731c341011d2d7e0ee826e8b07160c0ef8b5e9cc307742544e5d814a386a725c15502ed2e760248e4a8b0739740ee8b7716c209bc135820904e2160c7144b6f973a04bc5b74e4b8432039a5c8ce4b16b204b45ae4b61972204b40978b7d174a2d8272ec81d1cba05fa72fc451117a127446045758bfa15d272ec49d1031154e2fe855296bf39045af8ba516f6396e0968b8e96bf39045af812f171d167e309859e9cb338542814e4b825e04d45bc4c17805a01322c6c58d04012f1e5e38451182d156e306855a9c5b2dec2288b849423054c72a81990ae715cc306857a8ff712743fd491d942212745074571893a24722a0c33d1c5914de2b885770a6e15042a785c11c9601422dfc5fd0b7d395e2588bcb183639542bb85410b820b8a72ac1530309394e2288e529c5b01542888e2c9ca70a641724e51830638a40a68bd51c9f07540d24ba580ae2e922c2c60d0b09393624e86ee8b1315042c44b8b96e62e2c09e8b5896e704d409c8b729c97000c1704e4183b2145c2898e408ac7182c2b14e4983b2012c10b818c9c8f065443084a110b5391613e821704d1390e10482711c7d160e2c181e29c8309bc1358217052138be71785709c7f078c2c181829c7b182c2b84e3b8a2e145471cc1c5039201640ea8e349c6f072471ac157034916ee30585ba8a7714ec2df82de9c671444084c057021138c613e826a9c5f182c2a745618c1a15825bbc05916ed38b619483189c4f18542f4c60f0bd12e962888e2696ef07540d0417f96ee2e920bcc179002205fa5bbc511025a04bc5c68b771c57015c7134e2982a6060a713c0ab02153896040826e9c4705540c645f5870e03522a3c5470be938866f285009c3f004c01281769c3b0d2419a4e1b8a2237a602b810a8b3b13ac6f4454b8a961672703ce070b3d057e0af816109c13866705854d8a9a184270bc4eb0a553816702859e9c2b1804709c60f0b19151630185450b5e09ca2a6c54d0bfe1412708c0b30405383e27585049c1b17340134e0b89e614aa704c14904e9165e30985968b1f163c13a85450b5d381e309858a8acf07cc10145498a92159a702c6130bfd166e2a2859b041d380e302858e8be3124c164833486c7149c25a86110c2617c21acc35901060d8a700c00f00460b4a6ffc0a7019d160e2b8860b0b0537f612885249bf7021c04580268b9b05640ad84e086a30d442dd860b0b9937e612a85249bef094c2924df583ae06826f9c503085237c630085dd8c1e17726f7c4970a4937b60548deb815e04926f4c5031bcf14a46f2c5ff1bc7184c3084de189de14126efc36d06de009a6eec1e10971376e0fc8259049137661a5834f152d) (q (ReplayFast.packedGroup 6 0xb7e14a82de84530d1c0ee42238452088c2704035835a00d2302c1f5049117f67398e07049106f61008e130b5a09ca0ddc1bd0376149213fc27f048517e62868449090517de13f85248957009416a41dd83ba12aa2f7c40506c117b600b81768bcf069c03c45e580a238bc71445e1852a0b820e1c0a301cd06fe0e18523037d177e0ee826c8bb700840be455f88760b5a0a8c093066201e201ac03502a2017c2af8198853f0a7c14e84e0846713f411a422b8456134c11945658c0a15922e4c6050bbd15be2fe856e8a6b182c29a45b38c1617222d8c5b30b61169e2d985a68b2b16cc2ca45d98bb617622e8c5f70bd9173e2fb85e48b8f17dc2e345b78bee1782261c613098516a630985e687d316a41f443678bde0d9a2b4c5ef0ad114e630685388adb18342db45438c1a15b2261c5f909850fa62e883e886cf173c1b340098a86002229fc53f001114f629e80088a7314e400445358a6a0022590c0431bfd0c5602d831480f3015403c444189ca11020c6c04b03190c5e02d83168637016c18d4191809606420c7c04b031d069602c81a4833f01640cf41a180b206820d1c05903450f3e28883ce87a314441e843d38a220f4a1e6c5110799039e02480e680ef015403b407580aa01d203dc05500f510fe272843e888f1394223444389ca110a222c4e508890e2627383888a1f138c287410780ae041a58ec0591cd52c6607a8e86962b040c5944b1182062c82585c10316392c1e0818b0a9607040c5834b0182062c0256cc10316592b5e24985248b0b16442c0c5f70b0115ee2c2857a941f14c41288dee851f0fdc1b883d2850f0a3c28e82869403247419181cf1c6127fe04881ec863b015c18e491d82062c52191c323020604c458345d382aa05ea2e0c0591be915f60818b028aef075c256454180b2145c28a8e3703410cfe0818b108647040c58c431d812a0cfc047429382062c92085c1d103d9040e2be810303b209bc113810b063a2e44745834305250c760818e410af9042e2be810303b209bc10b826b0a2e144c148810b0afa040c0ec826f044e2d9414985d31d160d1c0bf410b8afa040c0ec826f044e2d945c58e9f0645040e288857700b6040c0858023063a0d0c74541038aee016c48e857d020614445bd8b7f0a822df40ea826b04de06941388209004a2b5c18e4541923a040c5bd8577170a15f41f684d5099a17040bf84631c5a391c40b8e551c7614dc2a082f1171117062be81dd1ccd15de2be85110aee015c08580211c9e15dc5d285c102fe174e08183ed16c212245b745c18afa07747328e8a8aef24742be810316f62dfc2bb805916ee07540d281a704d609bc0a68e428aef040c5c3857d06462df40ee826f041238a42bb84a9094a174c1a084490b822e2474b8b84923b15f408184d9099a073c135826f04fa2e04118457d82062da42be810302622de22becba5027604c45ae42938a2e1444149432382062e32149c0571c66042c00a80a5011e0244095419b8b76153a081c103033605fc28888a9093a22920cdc29303ba066c09c8a0f09510a4e09b812d173106762758e58833706740cd82930962308a149c32303362f920cec19b033a39841a38139183906760ce819b8646040c28884d5099a066c1498e4102fe118c258891d17750a4e191819b026e15f40bf419b83363a7409b829283370c8c0818a0116ca066c72089ff096205fa4ffc51117aa27fc5f7419b940202341a3819b17ce2dca500c2f106462b6409b817f09622f7c5dd8a0108a214da56cc08d05e20c8c1a3813903362f345f5826b04de09c41048ad71d2a2f6a56bc08d010e06940d0814d034e38fa500c08d04de08240438e5117750c8e19181cd1401283e1a383411855280609b8bf693ff27fc24e8a0086470c8c0e7826b04fa04b45ca4323826e040c1918e83180605fc5078bbe86470c8c09b8c09177e040c28884d5099a0d04601846302fe2476228891c864704dc5df819b02060c8c741817f1806283e28884d5099a1144231891d95b2127456b432382060d1c1a18c0302fe301422882991d2e0c8c2e5c5bd0c1a172a307c0590396023a18cc05b06310c8e307830b17b20c8c7428b36833704dc09c8c0a8207247408185111742066c1fb8405183524765078b311c822472598c13717f2283e0818ba1141e05fc48e8b3109b213340e7826b04de09f41c78230941f066c730891d8206067609b8c0282072e84288819b07ee04dc0ce8a0f020639045eb410389aa1334722817f08c604b40818b8f08a22472722ca0f174214440cd83f7026e39845ebc4051811283e0ce819b026e2f5c74e8a0f02fd2f5e0ce819b026e2f5c149c2f1095207740eb8bd9177e054c72282df05260a645e38c049c8b17042e985771cea06120cec137033a2fe60e68bf781fe04b45c88b9917cf089c1374bcb81223a925e3c511177b016c18e419d83363a0c0bf819d08a2396a0cec19b1d0605fc26684d508c6040c48e419b97420d1c0bf819b1d4e0674598c4b117c90676046813717ee066e09b8ba1068e05fc19f84d5099a066c604819d1c822f2c2318e5e833b023409b8ba1067e066c604826b04fa2ff20cdc13717420d1c0bf819b033a283e720857d89622f7a0cecba1068e0cfc0cd817f16620bc41a184d5099a118c0ce84890206247424f8a14833b2f9c5e38e568337) (ReplayFast.packedGroup 6 0x9cc2d8861896fb095471d47739c26080a37dc6950c46052434846bb8c96187400a800b0cb2035405d8cff05e63412332c651009600640058c91193231bc175844f19160e6433286a505ad1ae605d8c428d6f18742868015001603bc076839901aa33b235ac08900fe07b2356c0491a5231e40778d6a8c4b0f7431246a580961a8e20b84608d3b002c00b817a8d37022c03f83608007000c02745378a6e0612347c14f03090f1e1e38de88d1b0dcc15084e08d1301141c382d88d0f047c06c4685861e2df2341cbd70a0d19f612a8127025602946f4467b81fe0c1c1e845a98b52162a31dc63b0cf61b3405d87d88cf702dc05e87228c771bec3b980b912bd18ce33d8633017618ea33dc0b9016e19ea33ac6010bba109a339c3690ce313f4270466f8a6237f2334c2b10c9f1044213464d86e20e4a323c2af08ea109a31fc4170c7d190628d840906750b6e24e841105b6122a31ec49b082a122a254c255092e01cc0e243c185760b1c013401d87820074042826f010e0214326866f04c619a4254849d1b4d18de297850e8417082c1e0cca70c6e0f6c1f2868d19861a3a105c63d073e0f041058087010a016433b826f0d7612a433986b68c7b082c31e86410d6a330c1ea86ac8c83082c31e86b507ba1a8a31fc479087d18f61cc8eb10c7a1a741eb86a68c7b0e6431e4635869612d21e0c687003a0f046538635020218fc33843c180b63352105c01d0416329c1e0863519c2330c34281010c7f016402b8d53032a1a221e0c20b194e191c1e083db0c9e191c66183950d4d0f06661863f003a016c02c80570c8206546a983c11b2d191e1058ca70c8e021433a83e504de1a9413186a5010e021402c84a91b3119d6350820b194e0f94323c641010e021402c826f0c8e12a4339c2631b3116662cc8e7a8c9f0f84684863d1986193c1ea863e8c9f330c02a805704a604a405983d50cfa18c46f0463d87ba0f54758869a8c6318047098e7a803b352c31e86b9003a193a317c0bb1681007600e820b994e18c41f2867319860f6c33a401d803a329c31a83e507b61a0c6618684803b3adc042801d031a09f46508ca71d76125c317820b1d6a330c1f383db0d2d3aee1288eb980aa003402c801d02f6071a650ceb7050a0944357c4e5092a1492105cca10d5e091c1054eb784a23ab602a8059038a06fc24a8cae9d5710a46a7c5b70b2135360f980b704051ae635c864e8d0f1a1c684c3dd1a121a0a66ec2630b39082e02a805704161aba65ac6011c2639ca35ccca70c5e329c1ed86b91d6a330c32e4cad882210a235ccca1032a021413786b90d5d328602c8cad1942044408a8cdc994332b402a80591942043c65a4d4b810a09bc1914d4980aa006c006805701aa04a2684ccc307aa1a12661c05b00ae330a670c3e50d053356031868499870dac1e94ca784a63ab2322c00d003a05da105c6450416330c6848119194d334e015804c995707b40df464580aa015c6a48cd3023232aa31ec01b01ce18f47588cd51d560f6c32245a58ba21692322c3a70c8933561d386ac995b015402c8057195a352c08c8cd48d731a2413186b8996f0714042807d03d932c620b84e0995f003400e817a9947104423884288d5f015402b8ca3196118f6327801b01ce1abc07c80f707363aac657863c8d5f3ac432780db0d0a07e4357854b89de152a651cca319c2045465b463d87ae18f22cdc59b0c2d32c66588d4e995f040402a80571a9a32bc08c8cd68a97083c282854b0c113ad600d800d01ad3ace1b083369d63016c02b8eaf86e20f4a357c2630d5d3aae00d8eab01cd3ab602a8057024d3aae02a805701ee048a66cc08500fa07aa658ccd9023232c2651c10f0222328a753c1d302ba063a752c04100f13a8644b8885055e21d274ec5190a263a560b1816509c1172e0aa818e861b0a6417285cb061914d60a785349d1713c429446118c2217fa743c471085a3a0e6f88502885710442154e75896e39ae2a386069cbf0bc45c582e29cb7010c06a4e579cfe017a728c0ad1bd1393e02380269c8f107427d84e080d7079c128849700d607122bdc1e30af6065a722c4bb0a4d390e1ca839d05a538fe0dc81ef812201e20f4c1ef010207a22d7ce030b5d36660ca849d1b3138661318e189c7701cc0954e37906a38c6238882e9c5b073c1374dff881e10a22f5c52f0a490366052810681a7036400780d28b93127429442db884e17242f542d185a2004c16d4df58a8e12e26f7c09300f130ae1b58388984709741264c1d86d6306e16483889817038c604c4fd0725301627e822e98070b242224bf987de0f3a5fbc4fd01c608ba5f7c3eb079d2fae20d802697cf18042824be589ca2b5a5efc0cd07112f6e20d8419004d2f661b883ce97af2e0c13a4bd583ea093a5e6c6030bd52efe3018504977710442484ba183aa09ba5ccc00f02ed2e56021817a971f0a641798b8d85c22e2e0cd80509713046402f4b8789ca05ea5c2c03105f201425c0c03105da2dfe170819b009d2df61fa8b7b86e20f325bcc0ab020d2dce24b833896df020c04084a896d3073c0f5406386e20fbc1e64037806e0c940314b5d83d602341ae4b3780e6049a598c02f00a12cb621084e096530a7c1694b25829e3a3c71781828c2702540f642838506149207ac043014603d4067460d83a207aa305c2810a49))) (q (ReplayFast.packedGroup 6 0x3bc67146618cc2187c0748cca8cc3187c17882ed064e0b9c0248d4701de1a6c69a461f864e0bb417980a1027a187a310c3eb0cc2012427c839307061bea30fc0491a4e332469c850d01f618ac28386011c26187c73d86208cc314343304327864e005400586b7014204f4024813319891ad661982858d6a0a0e14282828d77143432a4637832a376a313c049078b136c2678392864f0c9c61b82e7188e1a6c1d086ba864f30dc17380190016311c16983270142022c03f804919ea0d8407e863700c618a431383c519ad311e61b82e7011601fc1ca8360986f02840248c37027a34aa61bc0a1186e0bc4024813d188d30de6d88c7919b635aa2fac4df09a60e4a2b2c5031c2a080a216cd4f0859048630886668223006400584e709ca0b5a050c565022202842028c67009204bc62740a18222028461b8121192e31f417480fb19163232090c0a10aca044461b82e7080e17d4174812101f62e4662e8049025e311a2c1c58316c104860248121172231240978c5e97230e1c6604121809200540908e1b1721048602480150016035406784e7070e14946248121026a3152659c08900fe07aa2fac111014215942fa8c7a986f04442b280a118f217d607d8cca822315940508111072a0bb417b82a50bea101437d8db28beb005400585f5196504462b280a1009204442028c37199a03ec66d812f1a55336e02482f1199f04bc6944ccd81421594665c3950d75330600c800b05ae124c1694c37987e30dc6b682f11ad530fe6bb82f11af104460888d7b187e322e1c386ba987f03ec6b74c37870e1bea088c015001604446e38db30d6f0e1c2fac0fb01a904462fa82e705e21adc2048395022236b437dc0fb0d750446081801900160b5c16984e509260c7c19886bb0a4a03ec37d8d550222330235bc049025e350a2fac015001603a42fa8049186e0bc435b8d32986f30dc69a80ef1af130de2028d3701de35ea330c2e70905195617384848bdf180470985668acb159432f40a181420124665812f19c9154e2028b8c81430b9c045807f0caa0bc417980a11a0a17bc68340a18aca197c173865505da0bc405041118222154a050c04b0092006400583950cc2340c6788ccf19fa390c2af8ce1064e33bc74780631a0200bc0a785510c520a6466d80a10a7119860248405199a04bc6744655809230dc0978c388acb0fe41a786550aca2e3461f456587f21592321c2eb1915159632a834f0cc215922ebc3e10c85159620185d70aca03cc30e80fb18b9198632a82e7011601fc1b086609a97105c2204661869e1982684c4850906105c2224c33811201fc242849503d51986024812f189919561a782e701ba012461986550cc203ec68482ed1a961a6c67f8d349a9703743308d47811601fc1b08d789a1303ec045807f1a120d846bf4d09811601fc02483611a7633fe077861c998f103c2134655869e0b9c045807f0caa331c17983611a0933ee7098206998f0d3c173808b00fe331a32ac34f05ce022c03f8655198f0d8467f4655869e0b9c176869b19f6342432a80dd0909195616483df0ca932ce6d88c3d85da36aa619c34f00922e3460dcd2b025e35b25c6c2e70d35157e00c800b0abd1bee00a800b0242035a34ec43b0d39154e01580610aba01362a9804c822b1bec6a8811519711bee08c810f19651ade0778d768d5b012468780ed19c91a9620886958cea141a348c36918351a2e27c86a48d0313ac2934679892e01cc19d466181f60e1c1db463184ba385a314c0151bd118962c686008c470e6c121450f8c62141a23dc47b186a0454629447b8232043c61943ad82da10b206ec6250cc2143406e83ad07320b9c00c800b0a1e31e423d864a8a1f0b9c00c800b05e20ba463b847b88f60b5a1d6c50d002a002c1d386290c6e1ab417882e90bea31da115c64b18f1037631186610a1a143c0258049002a002c07486370166037411580d504ae0eb434586910df619e41d1c58f1cf503761d1850f01d2198428680490df61a0406e8d0c8cc3189433083a3073203a400a800b01aa194434a86930d6e03ac62182ef18791ae6003800117191ade0248c5105de312a34ac04905f60bc469f80ef1b011a4e63482ef18c1198631286610c470e9c1d186228a1f0e9c28786250746351c3114661874e351a31bc049198d143e1cc850f0d260e8c00c800b0c4a18dc16b850d0ca2196433082b118ed1a4e312850f0c6e143400c800b07460b5c325869507ba1a4a325c2f105ee36a231bc47b0cbd143e1d1850e89ef13dc11c86368a1f03a42978625002a002c328850f0d6e0bc4177864b0732035435c86588d6f1adc07480150016192c1cc80d50cb202ec61e46b781d2012417d86b71a7d143e27a850e9a8f0d3c314447b88f60d3c32841bd83e606f25c0c295170134261ee865899d7353c1004cdf8c9602ec32c4cc78cca331c61d804919ab03ac6234cc780923174332c66501de03c4663466599be03b468646258c4a0e8c3328cd48d77005400580d48ccb0e641c680e9002a002c34d86650d76035467b46bb809231ec0768d2a8ccb03a428686650d76194266ac3990746335434d8db899ab0e8c312850d01d2005400580d518823354670c0ed01de33aa620c049189e31046334cd58092351c69e82f30ca131060758c408c4b0e9c31483990c49328624f852698df) (q (ReplayFast.packedGroup 6 0x127c24e8a72850b13ec20b845c84cf22040cfc46b10f9060e43d817188ee22e20a5c2b3056221ca08cc46708e611c453a411594de11ac53540af815e0f1a088c36b079d0376270829f017f107c01340a189d63884293409d81562e72045c73b0e9e05b439e407f89f21172024c4a3011a129201cc295006e14ec2ae401989da103c33a8502801711440c24005809200e400280dd00163114173808b00fe0d8417880491a21002e06e80490072045400280a105ce046401682f101e2002c18f80190d3632a46468c5e8033002c173808b00fe0d8418f80f105e20124045809d065a350414c8c170a9e16cc185813307720fdc6a1400b85ce0bb408880f105e60bc401680491602022c03f804b0032002c1ad809d1a3e351416a850d084610ec35a8d171a46053c74785510ab6150c05f81710bce32a208cc039009203745c68c97189902fe08c80be822301240888b6a81bb02841d0861d072a337a04ec04918660bb41788d348073001401c809d05da03740a58c3e81bb0b9c045807f06c2027400282ed00721014097813d1af5027601c82670142045400280b3013a03ac06e8285014200e404e80eb0c3d037605982e7187214341cc80dd07d6189c61b819e813b00e41338115000a0284173809d054e060c1db42a7816618820c1c2e70a1a1a6c193409d84ce02741cf862a813b099c23b85070bfe18b42758de3027a04ec295403984ce028404e8115030614342328039054a0bf42e386070a0e19aa142c405027a31020c1c039000a02840a5818305ce03b4142808b00fe0e541b08c64850b006400582d70d16067e0258c69033e113c62c419f8d3e02ec33f418384ce18720a5c267014203ac30e405d8a9a149a01cc12f000a0bc4173811104ce028408a80b300ba052c5818693186a143435a83b718b600e4348800505e2045435d86928073012c62c807f0032002c16a8079084610ec0d38c570072053c0b8856b0ade38f42c3818303c60824138823c829701740028115014200640058e4305e230d4196804b18b20b9c349850d069212142f882e480bb001413380a101320454019805d02960bc4173801900162c0c349850d050a0b5421c819e850b0d242f8828482970284002811504ce0174178814b05921a4c286828585e21954349414b85ce052c00c808b178e0284002811504ce0174019809900160b541cc819f88460bc4173811100963164349843b0246315c62d814f035e05c40cf856a8297022c00c832b062d048e141824280bb01741788349050a048c20382a8824702cc20583ef0c52048c319814a850b0b9c1db850d0d25099e1338285009604bc62c4285800a028413382a705ba0a141cd812f05c914d62a2850685cb0b9c04c808b0112318c34982990abe315c01c814f0012170c72982e51d1a31aa142c285025e319223dc39b05a50b76133812f027a04d46338c53079218a2154c13d18cd0a9e1338285025e187a133c267050b0b9c1d0869a84cf001405080e9025e0bb417882f3005a02640258c3f1ac6360c34e8d5b029e3a3c2a7819f9c7a14d416e8184829702cc23d81230c3504565c88115009200141788c1a822b0b9c045807f06c2012420281151a1a04cc6964115825e04f46b740bf835e017a04ec0ed0c3901860f08276809b013417b82f91ba501366e282fb1b91005617c8c0e800b31f405080051ad600546b3804d196606e45cd8b11050901360248d0f0132012c6b080b30d5a00b41738019001632e4645804d0aba017c03081a7063e17b46ac8e8f029e154429c8561054e02fc6bb837b05a5013605986ad005a013200ac0a1000a31f400a809d021a04540508c7d000a35ac04e810d0092343c05986ad182e153c09d8d750aae162471e82e700fe002c03a8077034e078c138814b1b020bec17c8d7f066235da0a5c04b1ac21ab40a58d59036a35942fc8e5482970224592820904cd02760248d0f013202cc356804b1ac2305c2a785510a8615842ad802d05ce02fc1bd809d1afe052c6bb82ad0552018462a8cb91aca3a0429a8d588297006400582d3063e0cc40308cb8813b012c6b082e701120064005801706920bdc17d8c3f1b02157c16b8d590846053c0b881a70352067c6b24005814231f401682e700960124078855319822db409781311a52347469d8d2105ee0bec1a78c171a6634fc2a785510aaa143471e85610a8615a40a58cc506f602fc002809d0306152c35983ab0c553316024804b1a3a0064005855f05ae3454211814f03c205c25b6c049199e0b9c63e8cc505f604bc588804916da34fc28686b4998b154c024812f1a75330600a810d0142041c0878049025e342a64bc34f0cbd154e09780490266154c69e4c8d9cfe305a2f6c00b0bd9322e00a810d022b041c08a44098812149263ec049189604bc6304c5f8232018262ac1530a71313e21f8c4789b60e2261cc3b70c430da41c4461f98be31941748c60864f190c64782e91931028630f83270142311c6278c6118be30e4175862118d1313e623861f18b9311e09980a0986f012c27c84609867012462486fb85d23132321c2ef0c851ade73584b48c3f1adc17c861f01420fac173813319ca35ac6c0850d01f6012400a800b01aa0e0c24184f907251ade193861f1b5233e407d80491a6633fc6bb46618c0e141a30fc61f05da0c9c02486611992) (ReplayFast.packedGroup 6 0x2622054ce731099029e05380a909c10a8e1b982a28d1739cc12e868a9c2f07d40f989829c2b32d4333456984ba15a269ac067024d34ce1bc83ce97f304141bc8bf8837b09640de4c59873a120a293c52718b10d8e24e8362840f05b4103442d885a0802624cd3518920bc469946478822191a708c193060e1242703c4110915128e2f68d0104ae128a547c3d707c62a3a136c1cf04d937fe1eb89688b1b05b42c64dfd82da19ce33984bf1b8d37d627d845e9be70acc6f946558bba19526f9c2b114ad0d5e07d823e86a70d5c1a9808e9be30f7c4ab4de789f2138405fc41d017d372615e83888bf313ac2fc4dc78cc210a2675c3dd112510ae675842a9b8b12742464db9860e3aba6d9c373083a2b0a56ecadd07ba2afa6d6c4dd00fd19862db86609b4f369c2834be789de2f9a6d4c5011b4f37c46564d9991120f64450406f80de04aa69bc49d1a6d1a760f9869c9b2f05b440e4d7b87ba258a6bcc0ff0249176e02185da9aef39142464d75882212326b7c16d1acf33ac6564d659c1216be2d782029ac70494093803d01a935866f385049ab707844334d59860e38726aac37309c1340624e8d009aa70c1c15283349a8f01040944d43893a1a6a6a0c1e1096d34fe16384429a7b2aec1f18a989a6f126c5714d2d8a360a42301c6031bc1173e1a1831688a7181c2e784529a57105c221423381c608ca61bc49d096929fe008802505a529f661b8a7f07be0f5453e4c1789ca305a52dca4d07be296a694c3d707ba26d2294c4f30a51349e249801300de0b3453a420d83e613bc1064d2380aa016c03e80871d6534862808df50c0d271e27584ef09da271a687c34d069e250a4a8cd0f12a1347e20a849b091934761a684b49a2f11dc4124d1588ee251a688c49d0141343e1ef83d5129d34361ef83d5134129d653a83389a1707841394cf599ea2432683c2a3004d2aa61ef8aa89a0713ac5a04cfd893a1a02260c4770a0d0d961b284c119f931be63785289a0339d43334aab893e11ac25a467f892619fa35bc6b70ccd29fe55583d914fd33fe059869099fb38441c44cfb936a0f644d14cf98b9a05da67ac3d911f533c624e848b097614a2677c16d08e21636275858c99b7336c1f083df0f9d33a614d831a99c713ac27789c88b1b199c6f98601097e1632316c62d0a0d338667083df07aa2a3a670cad107b22a5266fc3e107aa1f9266dca9507ce1fb266bc16d1025333e05b81430b1d333611f828a999713ec20f84e092cb259456983db0fdd25961ea83e10fcd25464a883d912c932e626d84d119712b5656a877107b6259256ac3d507c21dba548cad507aa0f7c5484cc983e62d024dbc9bb07aa26da56aca9907b22b52662ccc5144a0f6451e4cc587aa0f7c5114cc18f560f543d64cb98312118a659c04505a932c65228ca987c21ed2650c1490d9d081e7558206992f25bc646c3e10ee9322e0f986728fa3322c3e883df0fdd322e1f383e1152d1aee12f8de10d7617fc1fe8de31c1531f66358a2507ce1eb2635c3df07c21e9a633c3e70e99318e6318a9907ce1fc2631c3df07c21f4a62fcc5f12a20f9c3b84c5f87be0f843b54c5b86d62ab6023804307112a0655683d91501316655983d9150d315e4d483d51355314e62983d507b61f5a629caab07c21f522a2c5450a053136741864e988b2e3471384f0988305b44044c3f87ca0f5c1ee87e08a4f0f5c1f18a9089e31284278852697cf07cc2fd8be6986f0f5c1f183dd15111bfe05c86fe986b1314263845c98670f743c24beb888e11041668bea983702dc3904c1789fa32c2312c6251bc12f3623a866888d313b42344b9b82da2e460f98200971b1054250848a97130d1404747c797122e343e383df0fad2e361f083e714fd2e261f183dd07ca1f2a5b6c03f00ed2dae0ef81c08b1f097c2c74b2585421082576c33d062d11a623485028c4b07cc3124ac5882e2b0e27c84e094f30cf41b049878a0e18047098e7b040607cc4c34a778c5a141253acbbd067a0cea286c05b004e033c2864a7385962f7a535c5a310fb13ac5df473b84a217aa2d9c2590b651aee12f85b28d73342422346b5816639ea359c0ff17a91ab6011801301a91a7e0f982048d3b02ec101469b89e6097c294469389f2118a345ce070c0906760ce8e7a8c7b0a8414d843e82cb05940ab8440865713b4195863c8cff0b0c31f4675893e11ac2ce46738c4a141a2c7c58f0acd19ae2f486558be612d2321c4f1194118e624f8ac28c6702f405d86d08c5b33ec300462b86ea1382314c37501ca3022313c4a10b39187e0728375016118762d782768113004c0bd4017802e02240d245eb89c617aa30dcbd51c0e39ca308c49b158917e630885048bdf127423880a08bdb12742ce45e78b2a080a2e3c5ef1bc116ce5eb8de08adf0b342b5c175088915a624f8e8a8ac302ec05e86ca8abf001431c455588c611fa2a9c4eb09de24aa2a6c4f31c310066234801885530d24154454385e6190a29dc4e70ce500ce0198b888a73119c6ff453784be382a295c319062e0dac286c29b0711129622882e48947077c14644398166081a1e3c15503190d6e010800f02f506460aa819086572f34282432789ba1182185c4b91cd6141a03dc09300f50b9635c853682e311cc0b842dd88e611b423b8aec85530bc402642a7854e29dc24d8a78854f)))) (q (q (ReplayFast.packedGroup 6 0x1bfc38349cb9322272a7adcde113893d661d282428c6718cc3934f578a32138c27384c90816302a591cb1b1e562c8a2e9c4e50ba53d5602382d89ea7138c1218b349e57010427284e71e553d4607482429e570a6c7954bd189c6090c5a547038daa1b8405e86bc8e031c04226844f18411c065e8844b17851bfe38087028c6718cc37f8776828b24a446d816d1375041e0a281069e9f097412f8982828f0f741f08748828b051c0a481450e85051e43481430e99041e37286db028e1af2056c0ad020d38164d989fb04b228ea620c823188221aa561c1490b5d1ac617882e9191d1a9e1b48ac28cb7124c32d465d9bc238146ed465b85923b7a32bc6570cb611c423b86630ca6124c35846579d6219741ec86568d333ac434bc6a70d320f5434b46a787b20f7c353465b8cb619b2147c511010e016c02b828e8cb70e6432d4f4d80aa016428d851d038d196e02d80571d5e196c1eb865c9bf3125c6fc45af83ea16ba026c46505e601327a5c4e5092a19ba691c4931a461ac61618ede864f134c19346a98d620f543544f49870e0b5a5f5c49317d53d1e012802303fd3d16249843e988f0b246238c028bcf193c62685e3097a179a307c1c70392005e00b860e93e727cc3cc83dd0f2927ce1f083e513e53d0e01183771e83041c1e94f3f94620f843d44e8388ea3a0a79ec7dd07ba1fba3ecc3e107ba1f624f8c9f107b60f5c3ca49f18f2e0f944f849fd9e7a27f41f087969e7b0f6c1ea879885b70cec19b82a5060e0b6a660ccc107c20f6c51e4f3b861e0fc41e64f39892e07947748353061e0cda2b5c495059e15aa79bc1c7012201da0fbc41b02e6300a05ac1f7016a080a77ec25d1dfa3aaa79ac2b30c9d3a6e59580df1859061e73f8e9a81bf0bc460f40998132037a0a7c14f030d3cce0cd82e299af335c4554f31897e0802797c4e509c61212796c32901260cf41ae4f2b865a0b625ebc4ef17ad3ca63ee80bb0ee93c9e27284e311693c9627d82349e4707d4790c195049d2dae12c8ddb04e6064c5b54eef83be3bba78fc4e71bf130ee059850e92eb03641e9418d89c2118c0af818c89570044255418d83b208840c64935892a1102285cc3b004d09fe285827e91a3234449a819512e93c762918126972b05545ca4f1b89ce3c6628885249bdf00fc6f74e839d062f32730c26303f209221a3c3471cc13c5e24984469aaf04b409981311aad075e0eb81a4916b22d445c8467117d3c5645c883502da206a45ac47108d622d2789cb99019d3c461ec875e9e1f094c0934e919d22078a14cc29905c13c3618383cc9e17041c713c00f1c4d092e0fc824a82fb011c01382c102f9389e01182d483a700940118e2682bb05740e9818c9e133c24523871b028a1eda784cf090fe2050c3974f098292051c3684f078536173a0bec04702f90a8626d83cf07a60a842e7431586860c52782c49f08d63372777c4110b6e174477784289e07167c125466b8cd6122a324c451089a36d22cdc4f30b36382a0dfc05900aa06fc3244efd9dfa16b2780c1f51a053bfe12c8e789dfb168473c4efb817a159a77cc0ff1cd937361768dcc9def0f7432f40eb81da03ac6344ef589ba133c1184ef383ea130a778ce1303ea0d942614eef9aea05a40c981c09ddb125462384449dd73a540d24b7380e62dca629c531081530fe61f8c528adf125c2b74c038926300a769c4951da5013e17b8031009d187630e8e7a9dd3079c0f2808e9dcf38047104ee5817a39ea771c04505a52f5e5eb8502968302dc5a045af8b5e3aaa770c1c9038e07940d24c6f84ba31ba76fc05500b60ce276ec05700b60f4a76dc0e5046130ee7358e8c945f1064160843e944730ec51183e3145d3b66223844108320b4a22dc45b09c13b5e129812a8e0309743804a5b94b60f741f18a509dab13ec230436f86d60dbc6f44ed3883605cc220416582ca0692768c12b024e029472d40c1820a03040944ecf83fa37a2525ceb11bf6009a4e5c9cb1495355627e8d549d9b0f7c4134c23832a308a0d8c195036133561f78bd898770f5c1ec8a208ccb199462e8cd5187516a62d4848c9d9707d42c14ec987c6209a763c1a904e53b16160836d07113b0e76189fd07b2279a761c3d507be2792729c1a90c0918ae27c862a9a7b394c69e4ebb80b63aea75fc5111d7d160e12e824a867f0cfc1918583160d3b0642883e310a523ce47883dd11e525e61ef8a20882b24dc4bb897911aa10540ca8490846708b411982429d7f39ac3384d33820a34ca0d0c1cb034119c61b8867087a339f4292428f851e0f4275ec195049102ae05580e6973300845cc4e7d9cfa049a75dc29b004d3ade18d84190536111275ac1d50349160e5bb8582878716842fd83c304953ace0ec818e9397285c12c89ca9d57097413a4dfb86f204146fd8e938b9e0f4a6fdc3cd079e0c5c0828dfa9d1f00bc72f468b832a1a2a70cc4fb1cd613824c8ce19132102a60548822907700b402746518ca23a4c41d4c7985de0bec63c4e8d89fa18aa735c1fb1cd5054602081509d1708542704e6b83fa009a328c25f04c62132002c0050ca135862758d6080bb13ac02e49d5848624724c8c9d504c62642729c3dd07be2a1a722c4fd06ea07f42704e3b80e60cda605cc0b076d1c4e12c87129c4f07fc14f4e21808a035270ec9cf04c6262a70cc25f04ba) (q (ReplayFast.packedGroup 6 0x1e84250878a81630c3428b852104aa0e9c5038371079e0fac7578edd1efa0e6c2eb87d11e8602c44b787ef0e5a02dc3d240b184ba0c1c1f087750d9e1ff40fa84a11aca31143c580b30ff20b2c665850d1cd602c2186c3a704aa2ae202ec25104aa0c343d885e7061a094412a805d0abf0f843c7405d8bce0c341b880191d5e094412a869501660e247be839705360f84635855f05960dc41e783eb1dba1484755877b1cd63afc02e80b1017d1a562f3830d04a2095478083e10ed1179e18684eb04a209543d689d1127a07d45a0871707361ec2186c37100320f3c1f582610bf1006612a80ff18360fac06c8c97003213ac1d3825104aa0c341f083e507ce1a542f389d1146207d41cd8b410e2d1a561288f7f10fa185a2f3c4eb06e2179c4f989e7072e0e2434889d9054a28fc23a8c4d14090c3618687710f321eb42f3c6311c463b2a186c4eb06e20f7c18687a70f620e6c1cb83890d221b1415287af08ea31343d9430d87ba0c343b3876d1ef20e6c35f430d87be13ac1b8861513e61e4c1cd839707121a4436282a50f3611d4626879e8033325c290851706e2095460d80ad09c210341e480d904a2318c00c87f107ba1f7c1cb83890d221f1415287f508ea1a5200ccc6306e20ee41f083e512e22aec1cd839707121a44784872f14d20a9456f80b7003211d42f38ce5061a339a64bc255074e325c400c80107c22ba264bc25501fe0e9c1288ab90736281c6588c9704ba39e477e85a31c0639ec08d8ca10fdd3bfe40083e51595281e50383e10f41344e1ef88b299e3227c1ee88b28e431dd4390877698370dc412a8b79072528fe5018a3f14d62b7a561c39b0e591aee1f08ac309de141430085a10d761e8c77f87b68d770f8473686bb0f1d2b0e3bc878d14d61dea3f6c25904951c861f087670b361da22b0c25d04b21e321d3c25504a20e641d3839f13e61c844ae83e50f620f743f887ed0ac2344c73d85910b1617446f1859f1d9603fc757830719e125761f283dd0ee11c8639087d78eda0f844ae47218e421d241f08c1a8e431ec439087df0fae2b0c363472187c21c843d28aba9a273e243d84ced99da03ac6894f9187c21dda7c7c3e10f6d3e367c687df07c22aea7c6c3e507ba1fc27c5c89b07ca1d4a3a8c3e50ea13e2612e89f29f0f1cf47c2c3e510513e0e3bb8f3f87c225c23e1c3e5125d1ec679f83e507ba1eb23d2c1430b5d1b163e287a50f861b145c1879080bb1edc3d9805d0f612f661b8825517b22de46044a6b94d63b2a77cc74f07ca225a55ac7eb07ca2ad2755c4f304c617e428283eb0c022f642d08ef88b071e8c1f289fa8a6f14dc3ca80bb0d8114de05e80b70e15128612c81f90b0614da02ec4a100b91b1636287a502921efa087c10f1d553e0612e85f89eff24cc49e863112e13df61c78b7917b13dee1318e0a9ef305245c146b185de1ac2353c4e70d4d3d0e1888f429bf700846fd4f7785f62cc25e5c055179500ae01580509dc3133426a8461009100e617480389cfb09447704dfb801e37ea706c5171cf919c62888670999707ec665460b80863832196c04105360cb416a427b84f6182a115c22b1b613dd606680c5017d2e0e7558b831c1d12e60ef834909713dce211847e9ee3055c0eb43c783b60f1a74fc4170d463a7c22e4e65831639927b7c18902cd39d673a85029af302cc6bc4d73882e300a698ced103912be600c82a508d2180477885fe95e7127424f8af295ef2bdc24d8af8990335cc69880ef19013db62498311057e0ce27b5c34106c13da620f81a48cab127432a864e9d1b0e1c7464f49808a3d22341c3871c410e46117823103b20e421fec12107fa1a0a798c16d0bba384c79884288b37097470785f90c120ff42cd461584ba3d9c2fc459b8b623aaa2c1c59b0c2a16842c14f6787d60ff45ec80ff1df9160e09a8582996b32d47074f6581fe3c8a7b1cd5d025e3462750c15f03fd27e64fc83dd140d341e06683871a0d21ee05b80bb0f5110b60fa842c8297052c43d888a9d1b011435682d690f73a840a582ad10f5052e0a58ea09aeb12746ba4d1f824e00f409245a5832a347a16ec48d0b4a092203bc03d00ed045616e81149c9f2f6c22142cb85960e2269fc41708f234fa65fc143016e1872109c213031239241918e8d1c9d32f627588a899770f8c5464b898046004c06747d586521f5405b895a865302e405d876e8097016c02581db17110c6619e83290631046608c8cbf197606a465e4f618a36148c1444f3d86aa0cea745c53104a60a2a731c34702fd38ee1b584eb07120a946264d9583e62d022c2c5850401361624a8444994b0a941838b7297df0654730465f9cda098c07f8bef0bf1175e2eb865e95733cf41f283e115711c2627385248e0f125c71d46ff89ba133c11641ad8dfe1c1c12f82630e1106ae129828c823304646ca81ad1b1104660d781ab1b09045608c8114993b00c417b805088b7116c64e838f1ec23292507c35d141e0d825a1c15d1686071a717c49b1189053e0a78c9f805e38ba1c8c15f031d0e2e17485e081cf03e4073838b07223a2a170c09505c1116e0978c9e88b3116422d4cb983f632e466542e183a2398a001c5791c7a170c2a7800305c13d860998c9e9ebf0ba416f4f5d87c21d02717ce2f00a1393e14f8e4e8e270954033812a8e0f1bfc389871a8dff) (ReplayFast.packedGroup 6 0x20ca361c2550d85157e0558124800b00142af4379800a0de21bbc00506ed142e002850a8c1700143054727800a3dd2392c0051a0d1c860028e4e8427001410940bf800a02fa38fc0051bcd0b8600282e08e2f001479c4715800a3862386c00517b505f6002817c8e17001477446fd800a292a37cc0051d751bde0028ebe86a700141a946d1800a39aa367c00517d5037600280dc878300141e0431d800a0c72047c005011d009e00280268d9700146ef43a387ca0f8c3dc4143828602dc1d146c984e6064c0ef84a88d8f125c39d46c587ae21da361c49700e6071a360c5471dde12da35fca5f1be629ba35dc1e1101519660c48df48bcf0a5415a4005800a0e5c2f386588d6311c46fe469b8a62094c148469581761662326c49b1a8119261f7864c8c6709647638dda84eb07cc13a461584aa01cc24b81c88bcf0e7477b4453881e114a2ecc49b0969175e0228d4685530aa464c8dcd1ba50aa615486b1192516be24982c9189d0c8619084b48b27106c0aa84408b1f335c41640f381e605c444045619c820c8a2afcddf0711142e6aa850a86f31444270837786f20ddc013454b892e3cf22a4c81b03c221ba29bce630645123628186010bd239d40d4848c8a5700fc0bd448b87be319a22dc0fb03330e1c069415382a60662202c40506b100ae028802b005a116a172c2f105c90c86190848a8a2f37846f2869a8a1b373c6cd84891b9513a640983dd101d13066cb883689430f9c1f187ba892336f43248d9088df204c1ef880c87fb02541b043cf95e62bda194c3431c36008c5e34183971214aa02ec2550033006402e818312ca017400c8255065109360c9824c86530e6461f427589de159211ece591cf5060e194823d030639ec2ca86090982006412a83cf04ea0f841cb83d50f790f3e02e801904aa30fc1cb87bf07b629821d3c4bd0ee50ca612a801900ba2b5211ec05d0032095456a805d0032094412a823d19810c3623c8d4a84eb006402e8274847b017411e839b003209d612a8c3e847b060c00c8255047a09d41868f7907aa1fa2186c25504ea08f400c83d50d9109d61f0823d80ba006412a823d0e520f6c365424787b21f2a11ec25500ba02dc3a641838032095402e89fc8237046c3bb414187ca1e1a09ac75507ca2272080c3d70fcd03ce238818280bb0e8400c8255073e0e5402e80f30202044c0a081350d920f5c36341418fce0f5c3ee413593e213ac28286011c2639ec5358f8107761f52080c0f300ba0e7c1ca801904aa040409a86f907ae1bda09ac143026a05041eb89308283050c1ed8b8312cd04d64b08b83125d04060808143016e16bc4f84101826a02c405e853714d6040438f413587ca1c94780870a81e70e5400c80f307ca0f6c55940f3872a006412a80f302271dbc1eb876c81e70e7c12a839500321f7c1eb87e70d921e5c65e83290b3101761ca839f0032095412880f300ba0e5408940f384a2095409a805d8f560f5c3d4401984aa09441d38019072a017407981410f6e1ed43c787690d8607d443d8d0282830e54089813587ca1c5449d89cf147202dc780411387ca28ea079c3a10031017600c83a1072a335407f825500ba03cc0a08113026a18cc5358536822702e405b811312c5050611e81410a6e02ec53587de81e7017400c83a104aa33545bc80ff01e608f412381418eee1d9c0a08b82848f095400c8cd501fe0e8402e8b7901e60fbc12387a30b3213bc5ec878c848f340c53581f30ef213f4326423d8da21afc53586c081e70e5466a80ff01e604d41f2872714d61c2a09ac3e50ded03ce1ca80f30226046e1f289628227050c5c187c281e7050c1ca83ef06e20f940798b830b1e30244bf40f380c60c1c4fd8599197e39ec25d85910b2a2b242e88609091612bc283405d84aa0e9c00c8395074233545bc83ef04a20dc477f8c0900b902c60588f29017202dc4b0405d81a609a411e899119e60174058c7250d9e02f437e405d99e62de469280ed18e900661288255074e006427c84fd00ba03cc09a80b102260f842cd87790f3a097c1fe846f072e1e42089c0b1026a094412a83a7003213f402e80f30abe3aac1f0877a816304d41288255074e006427e805d01e613e4058811314822744782898c816304d41288255074e006427e805d01e613e405841138e9a385c7a781131306333c1cd870c8227046c73d85af0b16044c781411b8236045c77e413584a209541d3801909fa017407984f909d204d44b887f11412291c57189c11c2e09641cb8a6908de159408d8bd6826b094412a8f8f04a209541d3801909fa0174079813507c215843d141359f220f843d1878d03ea1aec09a854a81e72004079896f0fde29144df8ccf158503ce6468ca907c20c347b387a080bb0e9c128825500ba3e3407983e115720f743ca86150f5103ce1f08720816325b44998f051251017612a889507ca1d3200cc25500ba3e3402e837100320f3c1f58eaf074e094412a880107360e5c0588f3f1e120c1c1f08a09148e1cbc53481f5016e2d0473d84bb0b22164c2ca8e130ba2152430485ad15ce1244079850704ea091c1798d5081633c2418383710fe21ddc3d187b70f8a0f7c3e987ff016202cc1c48691054a1fd423a86a4816339ec30e85990b22164c25d85d10bb2122c258840280bb00641d3825104aa01740588cb0861b))) (q (ReplayFast.packedGroup 6 0xf843a3477d8efe0f7c3c247798fb22ad22a1c88d07ce1d4a0a3c899028e22520bec54302f916be16485ae8ecf0f641ef8ace8e5f24c40e0467b89fe173a2a1c543072a1df22a1c47709fe01ac3b384650efa173c2a1867b06d6144427f85cf0a861e6420b84e709f21a9c7a38dfb03fe17346a585230e5d1d9e3be83950ef119ee33d87668e5f13fc2e785430e5e0e6c27c84ef199202cc0928e9f01561fe23bcc47708ca1df403584ff0b9e150c3bc4709892e1c222ccc5990a0a02cc30081250b423d922a1c4170bed0136026854319120bd4648483d98f231ec1798db08fc70f9c1ed89a0815b0da41e980ad0f851f363f183d90f991ece1ed8a8a8efb1ecc20b877d08ca345c23b896712691df63be847710e91df668b87b30efa11dc23283e3107a13bc312850502d218043048d4b0b4216c424988f5143218cc4eb494580823b5a4a1c3311c1a038241ec06b10791df64ae87b3082e139423284770efa259c4a1843d07ae251428880e107ba34524a1cf451285259e0b4806b0c4a20f23bec06b02d2345c312877c92870f8c4a1495d8f6611946a5849308ee01ac1f18a5514b2264c24e8d6104c6275a49cc84b0c4a20da456c8290c4a210244cc3e507ba1d323ebc3710e3d1ef61f28c328cbb065432e462f89de07cc31747b389fe03ca3d8c93d07be24e23d7c65708ca0e1c06287208703139421b83808f573b3c11a46fd87c60f6448146dd857e3d121afcea706bd1b1601f804302551a8e4ae87d68cf70f7c1ea8477149d18a606280cd0e4109ae160826a8bef0b247a245af88ca124c2d78f17018a259a285c4e50ce2106c37e448f832a3c8c33d848e81c314c46fb406b80d60e5407043a387d63c32112c46b11310386070817d073a01aa070c06b073a18a41f8841700d6139427f86570f560894121853101c214542918493092a0e8c70f8b991da2358c6f7803f081602bc38a40e180d61eac27f8225048614c431483f1082e119421f804701c229fc0bb86c504a20de628886ae81c318a41f88465082e10fc02384fb09ca195c15f86d10d8a03841bc422587e2105c23282251e8a17da112c7ab0dba18a448e83f1082e13ec27284650a161ab414f86a3044a1992362c4770d8a21d2070c4fb01c1142e32b80470da2119448e87150f66062428547ab874201aa314c3f108ca34ac6a58515082e139432b86291a7e0aec36886e98f5e142a314c62907e10e8e23b83a28dbb11dc36e46598cb222141f387488cb30f941f187468c53124c2fbc4770b2721d41f18872850b11ac418406b80d605f41cb82848a8311ac374435f831e07340e0428580d6084e235819f915a0f7444c417d88ee067a035c3f100d605f427d865708ca1a8c0c4830507823a7c314417d82fa0fc41098465082e24d40ba8657092a28bc1b48ed3004e039427d8e9f1811084e1f8846509f613fc10984d71d3e302a109c46507e2105c0be89350cae05d424a843f1da613947228027057e0a120bec3f1082e13ec272865708ca0d7c5cc8e1f04260da42a0843d008e05f438a85930f551506272865708ca10fc28a87b08427084c23dc4ff076d09e613c85f686bf0fc420b865708ca1104695851506be0b0435381fb04d50d7e1f8841708ca0d7c22042138736084c1f8835f89260a1623b8a5a84d7105c16787bc84270fc42328d4b082e10fc1098e1f008e11ea109c3f108ca352c5cc865707e2119420b843f1a96011c15f84fb004e03862c986a280d70fc427f846512da0d7c1428465082e24d40ba8495087e3b4c4b684e50cae0d641fe836106620b2415f86d1004e0edc04084fb00d609ac109406b81c2020403582370a82029c07e435f88ca0fc44b68659050b19fc1af8b6f050925b61a082848cb311941ac84931a96105c7a2804702ee19645b78f6a90fb21f44b3c465145e139432b843f09b6135426787b0928f03141c4493b81ca08d21c0c38109c124c65b681c4925f1b4429d422f89ba08ba43ec65708ca111c220887b859e1c32117c4cf046208bc2c98eb28427038c27d8bf7042608d2400ce0f0c1216c430085a104ba32d47298e768d6b1ad450647fd9d2a07023fcc36907251fc608883430fd11fbe6158f0b02211fa61b589748fab0f743e2c3e311111f0e273851106d613823dfc3df12e11ef627386cb0e291a2634483048f77137c11283928f7301740e347b7838214ac0e247b587c622423d9c4db1da91ec6305838887e311c41f847ab9dc219621f8c4ff01e60e743d5431387e20f3479d8c5306262bb23d5c7ab11551ebe0c48ed48f5b0f741d788968f5713fc07983dd072e225a250c99707ba26521b9c3730e3d0e8e1d184a114991ea61cd823e8f4f127468e47a584ae1e523d0c255166d173e2e788808497098c6f1859f1c160fac12580ff0221173e079884f107a220c13185cf024218042d0879d827239b23ccc99307be265a3cac53103551dee0b4877a8f2714c4148420d942208323bec3e50ef91e4624e86c08a9b0eec2a645cf8a06199c277899c8307060c2e7478f9d2a068a207c40f09da2be23c5c1490b651dee1528e868ef31de41f383e114a11de63df83df0f711da63b488248eeb37a478744b9897219e23b9c5670ee302cc5be476d854a0d945f341d383a60b523b4c16d10151d9e52883d914c11cee101872f928e0f7c4a1472d9b4e) (q (ReplayFast.packedGroup 6 0x27c0be84ef0a02180435e83e10dca24cc36a455f813e05f4312817d013e157c1ca85b28c4b13bc28086011c2624c47c345b389de14043008e13020e16cc3a08d4d0e85157e04f817d09de14043008e130cb906b620b86a6813f027c0d685170ddd06b604f817d0e3606b42f6409f8abe145c04f817d09de14043008e13113e1a7441b455f82fa157c4a085ed04c624b22afc09f02fa13bc28086011c261a7451d8e1d0bd90efe41683dd1051065e43483dd10cd027e1ca81970f1613bc0be8501013e065c28b86010b42384c5c8856702d202cc62383bf09fe090412a855f0cc9065e1ca809f02fa13bc28086011c26208c434856717220f7c0598169188e219204fc09f0e32065c38886248e33065c0be809f09de14043008e1311d23e1a04fc17d09de14042ff8de3013e1c643a8476d8606121238cc197013e1c460be84ef0a02180470988970d3a20ba31bc96304b30f8c4ac4197872a065a04fc259032e05f427785010c02168470983950c6e13bc28086010bd217743278cad0b42384c04f88f084b3065c388839504b11c460be819709de140430085dd0c9e0a946568169082217a4388841309de140430085dd0faa0ea438c419789fe05f412081970ed91f8e1cb84848edb041c6b8848508fe0c0c180844918ba35b46b48d6b193a066c1c5419789fe09043f6893f0cf60edc0cb84ff02fa12141db87e306b2084c6dd876d069e269a49fc7ed02fa13bc28086010b42384c1cb82850c6f18dc3f1c4ef0a0218042f48e130ee61f8c41747ed82fa1fb212cc25914651fb627785010c02177438885e910d61f8c3f649339c260e5449886bd1df61b82498cd4d0d3a1d223a1c3e11059197636d88231a9a1d0a31bc65d12621a74407863710a524c64018637104124466238c0311f70334062870c8cbb1b6432e86d291eb311c60180cd018a196c386478b90421b543c5882c91e33b2441448e9852e1b846a68748919f13bc28086010bba32b432785e90b42384c04fcb9b052e027a3f6c719072e1f5643383e310c91c66432864710c51c464358c41195912e625c8614828b0f740a246f195060f7c55b457f82fa13bc28086010b421c4229fc34f11f514f64988916877f23d431b8898877b23c451a85a5139d0d9e1ee8a24852f37842ff84ef03e60df212cc17d09de14043008e130e321a7449f419782fa13bc28086090b6218042d08197072a19ec12c86f30c6e1c3a12cc17d04b21f5447442598cba09647048910832f05f427785010c0216843b686f1072a065c46786371265065e0be84ef0a0218242d881490b6609dc0f088ca813f00ec208856702d62f9c14b809f0a7e14f42bf8367077a0efc5dd87ed032d269e28b8ade93430bb463f499f95060f64557499d924a26b46fe88d88fc736a42088c4d0f9705a415284128eff1f8c3bf83d90f051f263e587c88f77134c3dd499584a234d2367c6dd0d9d26460118dfa8dbb106436e436d86da37224c3c1c9163a071a392c3830e491bd62778d9481bf0bec06f46f18de218dc37a44138d8638445b942ab8556104c2134711824a03fc05587ed0cca1c424bac34b1bb91db628386011c261774208876d0c9d253e0be898710651c1638280b70f0d1fc61ed894e8fd3004c038804514e903663f4831701b21fc2261c6670f22181a1c2c4e1053e0e14771437d882231341be84c28faf144475887d6915b2b9c1ee8ac8908f2b041ee8ade8f031e041f283d70f051e064d483db0f011f6e4d683dd13751f5627785010c0e151c32e8ddd069e280a3e6c1e11ced1eb612e85ec8f3f34a462b47898f3e0f944fb47598f120f944d7446b91b20f943ac43f19dae029478741ef8a2a13840538dea82fb11ac0f7806b108e01ac0f787ad02fa0fc41d4867f10820f8c41f47ad88d607bc035884700d607bc4ba83f102fa19fc3e941ef82fa0e5c0f747518e621c646a1873283df07bc238817d0f9a1d443d647cd82fa0ecc3d6c1ef08e213fc44b8e370c5e1b9a3a8c7ad11551c8e1ee88aa8d9b098c2e446258e460f943664517893a145a0f7c97503dd084e766882c83df05f4109867f03de0a163ea889507be2212109c46502fa07bc1428213058a1f322a0cac913f628ec31b890a83df05f41cb81ee844b209c1ec882a83df05f41d9817d044a19fc20b875109de01ac23284ff047e07bc28286090b6215040b4893503d21894414880f1ab61b844ca85c701e231ca312c3e30dbe18bc41345418c4a3b24456422582fa15041cb82248a830a1431783b30a81147628d851d03811f362e38625016605a41c484db088507be33f82530d3607bc6a58d3f1c7e04ac78780a501a907be76886c5036e07ba3a8c7510fb60ea40be47b38f9a0f9c3d94751932208942358750932305f44c8867f0cb12656407806110cd26462388ef892eb0e5c0be47db82fa0e5c3ed496d816630aa3edc17d12da1f1a3e5c3d50f951f3e4ba87db07c61f3a4bac3e507ce2a0a4b7c74f07ce222a4b6c96d0cfe084a4b6c4710ef1259e24e8aee92bb066c14c494789b6251c386477d8efa189462f49318c6e282247ac90107be245a44cca0907be27ba3fcc9a707c626ca3e9c7d313460f8c4d547d9937a0f744d747d387be0f744cf477d8efa0f841f389a28f7b1ef43ef83e30fa51ef61f283e7150d1e663de89ab07c21e02245c48b1112) (ReplayFast.packedGroup 6 0x1c34042818e837f195c02a81be82cf059c270407d80b2015403e8085195506fe08c81be82cf059c36541539c5215cc0a9486d857e18ca434c5cd165921960fc8f208fe31fc46cc4849935e0f8c4d24005983a001241ecd5d1a3203bc63647f187aa0f7c44345178a2e0f6c1f288928d83078440344af895e06c21a9c353066d1afe6da89a11b5d12ae3608e271e810ab615686be853f12ac14f84208bb32a041eb8cba865717646ac832a8ebf127c6a043bd877a28da3aec6111a8223944828569121513c625a834909e11ce639c83e507b6240a1b3c36714411ce63ae83d70ebd1cd61ee8a0280270e1c009462b855e1e2a075c735093a1ce2068c62b01d6310a009c01301a11fbe53c83388d8333a478387ee8c7318441ee8d370fe222b2308c611093a18e2233c4670d8118463088ac88fbb3cdc0e042ad907a0ab455f410182022ac41ed87dc8563381470e825d04be25fa156c2ad05622a7241ec2af05622a121a6cdd906991fee1ed83e115111fc624f8ae08fdb126c4b347d5838609bc1fb83928f970f141b947a398fe35c40778d2e89bf137c1c9479f99b61f446808c628f3312143cc47659baa1d9464d457d809215f237dc6fb132515f61538dbc889b1214226412d825a04bc2be8ba516011e660798ad88ee7360c1788d808c5733b407880ef19a10bde315877305da0bdc6e1462b9b82320c1788dbe86e718ac1b980268e8713e43a183928f1735f464780ef1a711e161538c80869b295c1a68a6681d703ac628477987ce1d123b9cc8505d2321a37dc34d132d113e62487730df6312a226c2f50b9d112e225844d089e36da225cd8d0896364a154c3590099034602282d68027008c00980d0809b0134154477385ee0bb469d476b992a31c42448c9a8ecf02545ae476585e2375a3adcdd51ba212246ce42f9962a2c2c1748b1085eb0be43ad82fb05ea31da3adcc7f05ee36ba325c83d0eb508ae115864b187a31ea3adcc7f1b760bc46da475186960d3c4d1410187ca04023a5c49b0ff5192e32582e918ed09be046826e8e870d1c0c642f99b7631ec17c8daa8de30a44716828a8ca3078440645f18e1a24ba0fbc2cf019a30aa041c65b0592251a002c005188d01d63b38a8d07aa2a4a01fc3df07b20f9c3f040058cb60b242498ec514ea00fc00281f700ea020c0498bbd0be115fe32883e70fe115162a283e71e2115163ad83db11f1044e08983e507b6256a28bc74b07ae1d22278c5dd0bd2193c6a98e0689730dac2bf829b07a5091e1ed82468943391c05f87148747185436181cb1dd5096e5c683a309e1043e765810f1cf5030628b80c11091027e28b80c119c627244c7817d0cce18242d8809f11be078412d8060813f030404f8b7d0166253a04fc4a10182145c04f89a507c60eac4d744a18a2e030404f839b0fb1096e09885448183027c1d080c0828b23641ee88da81931e141ed89b48183145c3788145019205f404f80c10a0e18042d0825b07ba210a12dc8d9131624944bf81f5032a096c12440c18f3e1e6412a80731a463db4250817502e6030401344a18f32141c30485b10c0e151c30a84b903be0b0c18584a1069e263413b813104e503260be85170a0e1804709809f0592032406181690e8624a43c2862d07b602cc61589b48e870f841ea87650f06032e4b6862c8187196c6238c030186032c38640c9859203246238c2b02d21d0c1ea89291ce6260a3a1c9271ce626020a2c7430a2e027c0be839b0fb6267420881451b8d1d0e3788517013e05f41cd85070c0217a42ee87990fb610446e387cb0c9d1bc628b809f07361f4a351cd0d19f51896547899e8a2f145c351883309de05f428186011c2618242d885a10c4a21b22a0c6f107c6150238cc05900aa32da351c517106607cc35184ef013e05f42b2839b0ea602f444d46a38a2e13bc0be85030c02384c351877310651a8e04f83a10a2e1a8c04f839b0a822a0a351c09f0736145c1ef83e3156d15061ee8a948a7b311c16481f702ea001228bc5170742027a28bc09f0736145c3a184ef02fa140c2ff8de30c0216842a08d4307ba14f22a0c4ef02fa140c2ff8de30c0216846a185408a2f1a8c04f85170736125c02e84ef0e8605f428186090b6217fc6f186010b421d446a183e50eee1c643d1475189de140c2ff8de31a86227a351c7430a2e027c351839b0ea20e8402e85110d5e13fc299475189de05f428186011c261dcc2ff8de30ea2350c4b147519a8637fa351c7510e8605f404f83a10d451d4628b809f02fa13bc28186011c261dcc3a8839b07421daa38cc71919151dbe02c8055038d1a8e1cd86a3119e1de23b5c95f07ba25aa3a8c5030c0217a42ee871a8e87027c1d0809f0736065a2a5c2a50a951c6e2088c4d0f9632b228bc09f0742027c1cd871b0a2e34f238dc09f07361c6c1ee83e314491c6e4bc8a308e3305a45b5469799861a5a34ec0810349197627f84828ca31dac1ec876e8c6b127431a46338926342478b45b384c617b22bfc36b1d26044204fc09f1092027c375857f013e05f427785010c02384c4198d4d0ea515fe2bf85b302fa13bc28086090b6218042d08e13013e20cc312cb91103218cc42e457f813e20cc2d9817d09de14043008e1309fe090404f8567016609542bf45b390da027e0be809f109619442f6455f90860f74420409f8abe))))) (q (q (q (ReplayFast.packedGroup 6 0x1eaa073c5a5118901ee16782c10be101b603d825300da027c0be84ff03ae039c24a86b9059e0b040b2805503661b440d080e5034608840d641a389ca120c56c8283043106864938027126a08bc2414165892a07940e381a309060592073c4ff00f6075c036809f01ce06840488ea500f2033431041a184a63c3c09580c51bd1039e66c81f7037e0b0435c8e3f19b206fc1b582c1132207dc38682a3088613ec35c851b0a22068412984e501ce3c3c1e4828b04460e4a0dfc1f70da2142a073c99103ee1c341b5851109ca0a0c7878649088613ec117871501ce06fc1e482a284430c8c13e891c83af01ec03681df02fa075c14e822081fb08dc07e429d892a139450080e083af01b40ef817d044201b403d87671d46075c20b8c5307de0a840488bcb0c1a1a4a0ebc06d03be05f40eb82218a82340469e41d780da13fc03d84830ece094c2988c530bb20fbc1508e3f001e37a468f41a3892a09440e38059082e361427d84e50ad60b043688b6514020b120b3c905106501ee03681df02fa13fc3cf839500da077c0be87cf1a021ef2036c09f00f6105c46c825302ce12540e081c91b0a3ab4036818d05821b4429d812d825a2c0a0c6c4fb14fe2d940eb846282cf027c03d818d082e139427f816703461ae428a8f6106d2088c3a141a3813e01ec46c818d04421a5c135416791b2027c03d818d044213fc272869704d61ae428a851b0346094c27d841709ca0a34108821702cd09ae20b84e5067e09ac0d1822e8443094c27d841709ca1a6c65387950422085c5bb83730a2a059e0b38c1706de347a0c6c8d904a613fc0c686b90a360a4446c84ff013e01ec0c686b9088e1454129841709ca1a6c3ca84b90422305c6f68d630ce237a20c6c07b11b2027c20b84e50a8a094c27d82870522144c0c6812b04423b9a0c6cea500822dbc169829d031908867008a7f04a613ec0958f0f018e0e1402b8de90df20ddc11083cd068e118a2a2c8d909ca027c03d84fb0a8a3804129869b0f2a12e46b182111c42386c09580411651170666d85ed18c5137e06c8c2a88830e5432c43738a62139419f8524845f07ec7b741bf89be0dca0d1c1a30b8232e203dc09f09fe01ec1178253037e12540e081c900da016449682c10da22d9424189351da6133c4938eb5127501d66708a910c4e01d20dfc22f09fe027c03d85f904a6120c34b8629059e192422081bf132233844a88a911d8623e427585988c93145416082cf086a24ba2fcc2530a621a6c65387950422086c10b8b77090617642fc86298886136c31483888bf3145427282cf086a059a117c22f09151766272844109aa1492117c39500f713fc04f822f0bb201ec241847b04a6038c69682188bb301ec04f854589fe111e11b83b687e3120c35c80411db108be03d87c6843308bc220407b813e01ec34d879504360864324879504ae149c33a85d885430fc43ba407b89fe027c32f84470a4612e406982a10886133c2728515092a136c3c784830a6205f42a2807b08160a341f5838f01a2095c2fc86ee8a8b05f408c8544854313fc32f8443099e0a845bc8648888f197c32e84468cbf027c2728e010cb2094c34d87950972358c108821b1c42386c4a28b28897308dc3c942c584f60a0c11640fd81c603f2107c53104a61bc204fc8d90cbe027c3d384ff041e2264351817d041e13fc46c865f013e094c3d38899092a1f4c147892d058a12e43fc850701fe18042d08bd5032607040ef830b0ea21bea44cc49509ca0e6c3378849847e24723d3c17d041e23643d387d3013e094c3fc85070c02384c2d08e7b0166049407f884907be269479188d6909326f479188da8ff325f41ef89828fa7248c1ef89288f4f0e5432fc20f0cbe1f4a34ec8df0946238232fc20f11b2027c129853102fa1fe42518848841f083c3f8865f11b2264404f825506f23d3410789271b0a24c42b582c1004e0b1449a836b02fa09541bc849509fe120c12a869d07be223444885b310a1197e10787f11262083c0be84ef0a061804709865f185602cc2b382128cbf13bc28186070a8e18042d0836b097203fc32f893310ba226442887a710ad24ce7368bd5118a065440e4931841e0a123e6c89507ae2282184c3df10a10966411880310421f3441b420f91b213bc0be84e50a0217fc2cb8259092a027c337832304ae0c240f98b03025e083a12cc39504b1221e41984a3106d09660be84ef0a02236404f82530a62180412c85a11c26159c059812501fe3b0473687b5110d096641989050946096232fc8210cbe20da496cd8511f63bb247cc8f919e91a7627784f91d3a07040ef869d1532279c2d98a948d3b0c2c73a869d0696127453248f987be0f5447c4927892a106c386806d1cf9244e48383dd1225240e16288e286131254419825302fa139429880e10d963adc48183230a06095c2ff82931bc60c242e48958920b128c4b14903894625a246cc8d90cb123a61f3873e91c711e469548d9872a122a06ccb8901b1233e1fd84b48d3b29a41a58a98830f061c669453f896a350429f40778fba1a7403b4893920228b4551864d154d1d764e688e31d5235021dec5070bfe378c30385470c0217a43ae83bc837f10c40df870c910f210444f880f10a62fbc44d44438906110a365c5311e3115ce30983cb0e0d06fe02c81be87030e04615418f82c2) (q (ReplayFast.packedGroup 6 0x35c40988da480fb059c0ea807d04ae17b412383dd021501f60b3808b03aa0c3412984230a0e0a5c24e807c852f18042ee864f054a181c2a385e91c0e12d425b83070692077c19a851b0519042e085890a83ab20cc162829c818f031c037416781160c3427f842302ce01cc14b867d00e63c3c24b8ca70e2e0f24254879503aa0d4a14bcb7d0a62314c1aa84850f3237e41ab8c0082cf022c298825304e2059c28386011c26168479882a11ce6083434e82631b2d059e045853104a613fc21185531066059c3788e83052e08fa150c8eb054223ba186c06d02d219cc1864089804a0222186c06d02d21cb2106ce7b1af239e20c6c6670bfe165c30085a109d6098c0c6840f041a1812123c24712e10b4e0dd8ed0813b2c6404e8124822f045c49542c5906616344894297876619ea045c08b0181046e1ca8112811711c40458297023613bc186411b852e046c04582c505a6104462682a50a06180470983650bf607cc186c9c107c21e32169c29701163e0a14bc3950237022c44f82c502360b4c14b83e510810b4e0458756858b022c7c588330ffe27240f98ce316820e6c39b411b8116046a14ecdfd1241045e6fe88e08117199c08b808b04a2181c46c84970f21045e3a9811707c222ba08bc8330ea6022c12888d9092e199c3008e130a620f941ed829d0ace045c1f6870911350a763ac8f1b1371022e04582710cce17fc6f1860109d60f941ed829b053a104462682a505421b342358ef111910a8633386010bba32b420885e9119634046e2816b0af50a76475890f11be092c483429b8cce18042ee858d10661044656826b89d61274246408b8cce18042ee8423011632b44198dfd0ec1032606483e107aa1e0a130c6010c12384c2d085b1021d01de03b8986831b140c62684110319096e4b5872b0fd635344dd42479bfa245a117c41f045d08661ea824683070d0c0c14213818a1c920f7c0cd0f5d06863278cc715e903660f981f5107101b60be806d01b2344c44840d9872a03620c6c6010bfe0a9477840d983de01b60d0806300da03640c683df04b5063633386011c26084c44488571cf60f6445780b31c76228206cc6670bfe378c303854711560f7c54d8075893a233c67e406d81b2199c30085a11c260684036825100c613fc2988075031a128c42e418d8a62094473d80b31dae049407f8e7904ae1e540dc8f1f07521e6203ac53100da094403a818d07c6096a0c6c4a3113501d6298806d04a2018c0c683e300e9084e3e2889481b3122c03182130cb203643d9821904b503661b583a901b212ac26f425b8cce17fc6f184eb111a088e2e4813f0bdd086633386070a8e18042f484eb0a8610440f68c4c84270eac32c41a1834225643df81a112b20f8c1ca89628343018c27f8e37034220cc41386670c02177432785e90822181c0fbc54703db127419041a180c638c4036806312a607dc1288531094620ca0c6c4a3153501d62518abc80db01b403a818d034201ac6fe881c834306344ac87bf031a01b403a83950c6e01ac6fe81ec831b01d4036806b031a06842c6880d072a01ac2c683df102506861098395031b01b4031806b034101d6031807500c60e540c641f787be25aa036c17d00d9027e238881480db01b40318075013e01f20f7c7b5113d07b648083e3121501b603183950342227c40e88bb1122212c41b82b300da06fe6a783ac834306340d0858d11e1068640683e3101d063644583e3112d042e6fe8962813f11bc2c6821280fb207445d8dfd106d01d645583df111501b640e88bb173620da033c2531e31018e27f809f00da01d40318067082e15ac6c282c100fa1b440d686231239019e03a841700c6361424a830d00da027c02e8a7f09f6261c020818d0fba070403381ed0216062c231406380c607bc03a8063120605f428386011c2601b404f81a109fe090c0f481be83df0e543f841bf882e0da427d8cc30f8609ac0f8839507120d64059822b0e7506861cd806380ea018c1868d3f11c606fc04f852308f213ec20b8ed5031219646a481a080c701b427f807502fa06fc20b809f09ca090c0f781f7050a19c403183ef0f761a4c5b7834506ba08ac2c941f782fa01b403a809f09ca105c0f7821903ee19c210cc1bf08f507de03183ef05360c5c3dd83450d2507be2938a230c4a34040f086fd0ca106fe1d0828480eb01d41cb81bf050906ce072839080eb06fc0f7806d09fe14cc12d806d037e05f40d98ec300ea331412e8a90836705f40f781bf013e01b411189910d2e07dc386836b0a22141c2ff8de30c0e151c30085e91c2614ec03d81f103f630ac059872504060c1c3d88415043206ca12dc49504aa120c2ec422389fe06fc036817d03de14cc111825506f229f2111c3bd0a0e181c31c83e314b6151c29f8366844320cc2878a148433086412d8635143a1eb44ee4219906606744e989df12ea23aa0dfc395073a07bc036817d09fe06fc24a86b9092a095470083a11c420fc409541bf877a0f8c1eb81bf1446149c54787ad13c906fe1f185070bfe378c30385470c0217a41b888930eba06fc12d8569145101de01e807683df1104036817d18fa318c13085c083af1fec3e441bf91fa27a44aa8801144d06ce466875f12a9068615d84e50da207bc1e0406d80da0e5c0d041a389b623ec1c441a180da0e7414241659c56) (ReplayFast.packedGroup 6 0xcd44fc8263049a03fc73685a7056318642e4424d828e0a14274801704a62cda0adc017028e0a1427480c7047a2b743ed817d09d6140430085a102b61cd44fa415b84a6056c736423d89d20a1400b83790641005e00b8284828b04a40c986b2802f005c195824d002e0514161823d066e08f40cb81470c2a077c158424d802e22c400b8145049a274451882c3047a24f452186a506fe143a126c857002e09340a2433782d2111a126c147047a093419b8970849b0954333825d0c0218242d085b1166e093413942c3828e058c11e8add0586280c1bb896a849b077c07f824d09510dde0a383378ee2143a161c3dd028e058c56e823d16fa27d4059850f12bd0ac6185824f8802397211ec17d065506f673d858b0b3e07d412a86c30326093c0adc0ff166d051600b815b058623cc11e825d037a05141f8849d122506f610480c082b724241ee8914802f13a40a38321050a0a3c00b816306b602240ad802704aa1b120adc147050a058c1478017011206f4271801102b61bdc2af40178a22138c24b8255002d06f60a382850a22138c24b8255037a005e3618615166e107c00b8337079613d41d141bd828e0a3c0b1825501120d6c0de86c5004d06f60a382b102d2215c0ab84a903be065c0de882c85630f74429819707ba08241588147068e20a21a2c9b307ba27020eac2cd03a20752166c6151ee212a2161c8e507ba239a15fc2cd0ded059e3a48829016e1b820b1c4e504aa01cc1a28b7d04aa2cdc052805700e6059c0b1851316fa095459b80a500ae01cc27282c302e60afc7b68b731ca21a32161cb7d04aa2cdc0528de90c2a072c12a8b3702c6144c06384e50ae63baa0b1c51316fa095459b80a500ae139426884d3099e15bc0b186cf1b0a1424161871f09050c76383831d0799058e5be8255166e029402b807302c5059e0b186c2818f031c653807304aa2df459b80a502c705cc7b68de8818f0eb465384e500e6095424a86c306ee2df459b80a502ce031c386844505860afc70680270d8e058c24187d71bd1059e12a807302ce0e141de43ad994e1b7412a83ad16fa029459b434796fa02cc73d858b1c26167c2d686c90c090c5645a8dbc861b1394222851509c10b4e18686690ed1002e1ad86c500160d1c0bd400b85a605e2003c3c90629000e276845308d1000622880030016001c0008b7e85df119c26f82f305de319226fcd7f05f6318225cc6c502ed0cde7428095066d07e60fa81f9103d12de27f886d00c512ae0b48cff0c59123e60185f702d2119470a448d83e6097c6b2448b82d201b223dc1950b5239ea237c06b0b1911ae0be8d0087db0fb4435410f8b6216542d3810e82eb253473989e082e705d40b9802688cf1dcc63442e9864a0ade174855d0b7216fc14a838b056e11247b944478ce61cb2221c9b107ba26fa220c49b08cd10c62988be486a30c941a8838a883f023474c44158d7a0f9437043fb85923c5a1f8c06b0b390fb60f0881487a31b4c0f086da8783095469843bd892a261a1d6ced3004e05d436741b389fa1b440d98026872712540ba82cf0d710e1624a841b02e611121bcc5110d8d0b5e27e82d686ef0b24496437383fa187a1b7caab07f6190a061c0c300c50d861b5836086cf199c30085e90b42344424e83eb091d0d8628884e718b633e21abc87b03450d4e21881a2868f39bc6b1434589260f4205ec7f5017a25ca03ec07d10390d0e24f8af0817b02f4560433f83d203cc2428d88867b22c41f08754866b2b1c1ee8ae4865722c41ee889c86431f341ea8cea86371954652866a862f1fbc1ac430d906605b440c4247848e1b4a16bc1fd1db50b16346831a8543146c2918290853b03342eb838885372ba41ee8aca818f094c06341d79d2a1f7201fc03f03ad0a5e5548ae8848f05b436a423d922e0f74485422d9af625c2110c49d1065083e02c8055038907667b48b651da9071e02b805900aa3c740e341a19d6a2d94116401f893a13c2006c00d003e0b5c76f418d9c261684106416780e609545be8167024d045e03780c081cf3a34095407d9182039c430406f88e2022c27f8423061a01f4273806f092e06341d48116831b0c34045806f0a0e18042ee8b7d01660634152864f1c2620cc73d885c831b022c03e830d00de19e45b9833d072e0ff41b084a90c2a020471a4137865e250a08bc79901c101be27f806f00fa022c1d5823f041d01be03e806f0a0e0a9430085dd0c9e20cc798829d11d6063446f406f811601f465381a1061a188439380c50166094c03784e70a0e18042d081d9047a045c110824704ea1f5c46a893703e206544328137049108f630084eb052e08f20ecc4f906d2139c712829b03b20a8214dcb5f0d25068614d82a50cc2068214dc07d072e108c33d84ff08fa0a6c27f89c701160c3403e839b0a02181c2a386210166180411e8253052e045c66682750a360cac4bb429b84de38941b0804c80df0334037429781160c34129849d052d0686663864f03420a6c48d4247822e091c13a83d512d107660ec81eb1c810a8675084e0847b20cc798823d11d5059e0528e2082170224305407d81160c3403e810b174238b4254410b81160c3403e8073092e2df478780a504a613fc211810b02cd07561708e670e0d042e0858b7c82cf3b4406a8011130d042e085848506020c0c33c410b81f6))) (q (ReplayFast.packedGroup 6 0x2ec39e431b8dde0c6c1cc831c86371bac36a86e107c61b7c18d86e7082a0c7427180170a5a1b640fa83d70dc614446fc82470402162c2cf85910b6e1b4c656868b17de119436d84f70dad0c7618d86e70dda1bbc2758e0f0c0217742f4831d0dc210541f186df0dd605f4223871b048d0c7637686ef1c1e181c2a386010bba1b5418d86e7072e07dc23a8673048e1bac32386df092e007a18dc31b072a1b8418e83e30dbd0c76375831d0dda0c6c3778e4d08d6358420a81df04ae058c3ca83d0863b0e7c18dc01707321bb400b86e5063a05a418d83df0dbd0c6e37680170daa0c843008e1306350cae0b480b3188e018a190c5050a0e13bc03586d6863b018c1fd8d73072e120a18dc43905920e5c61c431588e212d20c7c417031d0b7632d853c838f09540e342c18a220e020fbc2c1053607da160c39f03ef0c544398779104a07dc0b4831510e621fc440817d0636194c33983e307b203f443a88770196264444182c108d605cc16e41f7862a21cc43f888102fa0c6c060806301fa220c20884eb032a313430086070bd207da18dc82511020c540368169109e05f470a8882862b0c5418d831d04a2058c096874508620f8443c431d9102202c0be8825110237f407e831d10f2005c1ea82c910ee18cc0b480ca863b0c6c41288811bfa03f444184e50926213c2988825033a38540598169188e21d41f283d70e8a019c43b431b910205f441288811106199c431831b0e8a0984427431b91060c6c0b183148637220416e817d1a0221fa18ac0fd0846220c44080f30b9e199c30086070a8e2094237880b092e007c43f430f9ce63bcc0b4840d05610656035866681fb0c6c07e819514dd03f653884eb062a2664035831b14ba0c3c50d894913b6067434a80b301fa1c7218dc39514c629c418a8999073229bc275806b0a0617fc6f186070a8e01d453643158636298c104867b06290c6e1fc8017041219ec1cc8a6e861f0c6c18789da8637173c14d839f0b9d0c3e536830f14e212741168315873e29ba187ca63129229c44ed81f504ba0f843e083df14a60d1c47b823914d90c2e131823885bf01ac28342dd8d76218a0cbc1971c5d0b6e1d8801685a7126c48f42cd96560b0e60f82ed182500ae72b802a857f02c4045863a8563300c03142a18732065214dc399002d0a3e0218f128517021404384ac8513112c248428589ca2b1213bc81f100a05b442240f7898222ea051c0f70145093e78a8baa848f091c373424d9e2a362a03ec49d092e01f2124c5f70592196c0d1423d893a1ada01ec03d014a047c067414584aa01cc0a286c2845b09741f841e983d205e4116823d049a093c13b8dfd049207844114277849e0934116823d0ce6200a127c24d045a08f4620824f03c209dc2c785070c020e741ca85dd05a6203a13bc3f91882093c0f0824d047a075424283dd101e0e6c1218247029235c2127c22d047a0c2c62081e904ee093c2c74277873a0e8424282431b3d09ce1d28484849b0fb4116823d049a310428386090b6209dc0988534849b0fb40bc81e90493361c7ac833e847b05f4116c54902f23c540f4833f1b0e090c1d981e902f2152478a8d8704860cfc1d7801683ab0e5c00b41198cae015402c8cd9023219da0d8c5230a360a845b4828a83430e5c0cfc39d002d065e24f849d117906561cf8016830f153c0adc5bb05bd051e0d78186821732bc08540a381461a0a099ce7f006d04166af8133025e363c1c78d1a818f2d5c5aa852480fb104403982db06920c6a00bc1d5002e01f4678819704ba078413985ad0b5616842f48de30342065424e8c23027235da03ec28500fa0414063806b002e0efc6fe81b080fb031c03e8417028e0c84272828f04a6005c0d3815b1c3e1b1437b415b864201f420b867f09261394063828f020a111425b82be818f04140be8321002e056c0cf80c7047a0d9c1a2419f802e041427785030c0216840ea8bef033d056e116810502fa056c4568cdd0fb108b60d0849d068a07540cfc105045a051c129801709de166203ec10500fa07540cf8f0519e101f62af810500d6005c0d381d5033e13b428186010c0e17fc2f485471bc601f42d2836f115d08e60ca8238820b04141df423d92520f744924105820a0cac0a383210a221394129852f15ae0a12082c105036108e624e824905ba169c25d82b083631c8c44b4105828e094c1908511020a17ac19541058656005c0b681d503ea06840ca810504ae17f2082c017032a0c840b681b103be3d84082861b0b2203fc2e88db91775075642b83dd10a506c60fa801702da16140d841a191360f74457415b93ee0f745024105802e05b411c8e731736031e4bf83dd1305005e190814702b6005c14284e9018e08f414781050992146426284c7034208dc0ea84a9059a2d9412685550c7222d4618424d898e1a4a0eac073092e094c0f381e5166e3b4418e830f0c1d0686039849704a60684342870a834338e41444105851e051c0ad80170a220a142748073092e031c129824d03aa136c26e84cf074617340d084a903ca3c3c18e81050d8a128459241d5850a1a140a3801709d20a1424b807302b61444126828f03aa031c11e84fd0e1612a45b286930aaa18e418a424d846e0a0c1e0415b802e051c14284e9018e08f40ad884700de0a6a0adc23d002e056c037844309e6) (q (ReplayFast.packedGroup 6 0x47c0628397003601741ac80451c3612a43848ba1033101c61cb8041090600fc17a405580921e1418d4045812a0d6424b831680830e1c012403f8736006c11f40258736006c05583990736006c11f86650635008674481c880370e5c273836909fa00fc02a801b00420e64012811509022b62012c08910d1008601084e709fa006c1b485cd00aa2ab40bd40218732015426a84fd123a008410b832280431214230401b87360e5c1b48025071200840388045004a0e5402a8399007e0da42738041003601b43cc853b08b203cc1a6807706b208746dd4077878a10146828c991a8a375c07680ea80370114020818900e2008402e803f004a0e5402a839906d2139c24b82cb06da1dbc01380e500f601dc10b80730646006c3e5407b892e00fc02e84e7123a3014384827b1d6a1472020c04500e2008402a839900ba00fc012839509fa0da42738041092e0b2c3b7807b123a0b5c06e407b80ba125c3b784fd0f3209e449d80dc80ef07243cc8282808303cc084402180e201541cc803f004a0e541b480210a2a125c29d8389065e1034152824301e636ec1a685070c021774325842701f900861cc8025072a30e402e8045007e01541cc836909ce01dc0e4804100f6144c72382d50c2a008203dc9d50a4901de02e84e700ee01ec500852480f7011402a804100e200fc1ca836909ce144c72382d5066201cc083407780e201143dc81cb03b1011602a8399090200941ca8055007e13f402e836909ce011424b862106da01dc29d870908423a540b087b903821b0c198810705060a0437f407780aa0e6408a8ad8808b009402a8399007e13f41b484e7022a2b6429d829f0711009601284970a2a015401f836909ce01147238cb3072a0d64038804d03ed011602a80250732125c23e81f7072a3a341544025808a017402a8399007e13f41b484e700ee14ec012807b02be10840c5845501e6020460281a502460702040c2170f460c6a03dc04509fa00fc11a80770a763bd402e84e704fe1492012c03f00ee14ec022805d09ce009420e852500f63bd427e803f00ba023203dc05d00ee00fc29d841d004a0d7a03bc05507321e62022c38700aa0e64038804509aa247456c821d1daa0452022c07b01ca13f402e836909ce01147be87e9019d0116022807680f701c41ca80e500ba1dbc02a8399007e0da427380cd071e01ec04080ad09422dcc08a8359009a01241538346815b24745ce83228103015401f84fd09ce02040398319058a0be45838b0b01a22b62040c05d1c56049a03dc0cd01ca015401f84fd06d2139c28887c30fae0f340888b250d0e3a543dc407180aa0e642424055825a0e5c1cd8071092a01743b7805501ca01ec040405580ba125401f812d0a760e6c038805508360da414284fd0d5e02361af827f046902061cc86b880e300fc096853b086e01541b4839900ba02040388388810310dc24a84e70346048c107407180aa0e5c1cc8243007e04b429d8437072a10cc1b48285092a13f402e84e701ea048c13c82350092172c7538081011a283c397804d054e099c0ad4055872e04b402e84e7007e0da4142853b0836106424a8399072601540d98f4b0e31015627384fd007e0da409682850722039429d841b08320e6424183930366063c66186a905160a22022c01103ad00fe1cc8055007e137424a8445072e10fc2328169008a0e540f88369071202cc03880ad069a042c10285910a8e30dc55283df15c9042e6f8882c815b141c3008e13040a20b44198d0f047901c61ac82970a0e1804709817504560854108844f02760bda02ac399072e011401f839503fa136427e836909ce0e6c1c4810b00aa01b40d04055808a0e540564045873600fc0fe81fb09ba125c76f80710c42009c06782a30f420c44767403f83fa07ec26c8045007e0154013807b057a0ae41ca82c10732022403680ad86b21214056834d01e608546c1812f1a890b061cc804503f607f401f8055004e136403d839505720e6c15e81a1848602b61ac84850c960b040d0403f872a07ec022805d070e04ac163803f0d220db465786d0807f07ec0fe80450df2137427e805d070e04ac056803e858f261c24b88d8808b07ec02e8071008a010409588d880e301741b4849700e20b2c021898685830c9c6d68e650f750a1e24282f48343045423e857c83330a1c299410980da0d341ac8c991a0a0c6c0788d8280430e641cd83950486247401088d881a3109407e402180ba14cc384401b82120fdc0d081fd01ca301427e823503320e641b98e330a76139c00d802105061c2c21a836101e603441634021834206641b98b651c6607f429d839901ca13f4010836105820b2407982ee868f1d940fb42c180da1f42010c00f00ba008416482c1086a1f72010c0211c4e125c3db410983320dcc1fa8108858f091c7b14199858e06621a2c3e10e9d0b1e22d81fd0042006c0118375001e0e947a484e5123a0a140d942bb858e0aec36884e508f2105c374433f96962d3429242e985d200da19bc1550a5506fe0df8b9a865f0cbc1ac43359cf6215a196c36b18560cb41e942ef81a20c6a083c1f7020e0bba15acca31065056e1db837b1b9e056c6eb831f1baa0a547af85bd0ada326c01882b482b7373c1db837b06b2326c6ea8031063e179c0ad85b48643098c294416787f2005a05cc1670172) (ReplayFast.packedGroup 6 0x14204ac00d09ca148428f8155043a0574047c7b702f1020660f84e5098e131429084e309ce11845e784a5186202045ee85e518aa082404b80ab1ac60afa040c3410aed017e27284e7172a03ec04080d3179e396c0d3810d00a2025c2a88c550ab62f7402f81b516790006076883b0a9e158c00082090131000660f808f000206445e7400181da04f46178001027630c41148c0c811f131c2628c35078e1182043c303009501fe02583031655012e0fb8f2f0095016602c8bf30043011c00684e50a42139c28f817901122e1c16c83310041016627284e300b21db4600405989c6139407984e700b20d540be88b9113a0acc4474015802a0b0a02dc031005e2eba025c2cd002b012c00a8b1e80970bac1798b1a8073148428c851f16562e8c07880ef018e028c5ba403588c222d2019ca17093a284a006c0350892139427180390412012c02d800d006601fc1c7848505ce0c0c0478087029e00bc5e18e5f1791023e5cb813f173d021e01c804b001a131c01a805b0d2607441c780e30a42139c0438b451da22de46ab408782622eb203fc04b098a00d42638460806700345828131162d0036019827d1626012c01a84c7098a118401c805b009600d41c7807f001a3d5a03fc03304fa016c1c78bff17ea2e4c025810500720994104803508920b9c1808303029e2fcc5fd8bab07fe2d141a88b3480b7012c01c8033006a1314265823104fa3c92025c033009601fc02d827d010e023c5ad813b172d023e077813116cd021e57f812f1609016e02d8b6280ff00e4113821d17e204fc1c78bfe8097012c27284e304e60c6a025c0390066012c11b821d00fe2e8c5ba831b01de2caa03fc4e309ca023c079404b806a00e401984e5098e148428c84e309ce147c600865700d6021c0f38e3701e6227403f83a5063602ec19f80d30d5a012c17087070d11021e27284e302f2093a01cc095010e139475184e307420e941fe8038812b021c0af8032810f021c047c4e7033d021e01981e509ca138c24280f303ee00d4263807f1cd23a6a042c3a1002d00ce0438033010a147c2908035098e073c4ff8b430bbe1a4a043c03309c608ec5f880c113950216271823b09ca05e45d58c4104ee09b407b825f17e100ce26284cb09c600cc0e781cd046500ce01a84e509c607a430989ff034e00cc01cc1f71e5e03cc74d40338892138c27382e7074a090c7a98b9317f62fd401c812f05c62fcc5b185bd01ca156c710803317a1003627284e70a3e02540428087001a0d72042c4c7098a0b84231403589ca138c23f84e309ca22d401a84e300920f3c618405b962603bc5c9405989ce005a01ac17d009230c401a819702fa012461884e500b21fb4575405982fa064c2738049186218440ef851f022e0b7c30085dd0bd222f43278f3517760a9404283071d0a0ce201ac4e702fa0124618861100b2077c2728bdd006a016c4198aeb15ea33bc2758d2112360d241f183e515421fdc361877b0cf1016e27287ed09ce18440be811705be18042ee8f35010a016c0be8487022e0b7c30085dd085205a432782a50bd2104c2b886b111a102162358aa280b70f943a54035893605f45ee84e50686045c16f86010bba0f8c1f28085006a023c342805a811f127c5534085822e05f44198dfd04122f740e68153179d00d6047803501222cf201ac0350a71016e1eb849f15b50166273805900b6021404386571d622f7461384a71862122435083d70d55057e27184e502f2139c11f8bab1e2a09dc123806f0e21056e0f08c6e828b343c416412d99160cac13a412384ba083208fc1af03c504560bc824c821306dc0364107930a35343cd408d811a1c2a07ec8311ce6216a07ac49d155d03ae204822a81a304b47a540cd83c2340441940c3857618fa05fc85f10b2013440340ad84a603840928e6f0971023665781c68107018c6938083056102062ed8e5a80f702c403582be80ef01cc76b4071895e11ea02ec0b3028900f63208407007a044202bc4cd09aa2b64770817d08be0f3c0bf405582d2030a026c04d034e045c03584c1088d013608b806b08de065430385ff0a8e378c41680751065011627f81e880830994047403f866a20b2012c397072a0d6200ec02500ba0074092402786c6127425d866a803b0e1c1cb839b007e0e6400d84e7008209a4712826f003a283c24a802680830e1c1ca839707360e6400d8041003a125c24a8359004f173c11f8286803b00fc0128995070e0e5402e839706d20a7406283990036139c0228359003a009c353805503fe0a0c1c2844c804f02fc20b8eb8803b0e5c1ca8387004a2654022835900ba0e6c1b4829d018a0e6400d801d0906009c38685cf047e0bd2013c01b003a0e1c1cc8397004e173c1cb8395070e00944ca804506b20e64241804c804f00fc062839906d20174012829d072e006c2738385087e009c0ff8db30905015600d805d06d2139c27c86a703fe05643fe404580e60c5c33c4041870e0e541cb839b01660e6400d82410182272c6d08c7500820bb46d140418636287c53d8a67133612344a5403f8736006c1b483950a2213343ea8322804b0e64012811f018a033402b839700360da4273803f008213e405f891d0d4e07fc0ac8e9507461ee424a85cf03a6011414340418082011401f839b003602ac1cb807100a901161ca803f004a)))) (q (q (ReplayFast.packedGroup 6 0x330400a83e1002200541f087970b3622a200ac82d001a215c51e87e1115200544da825d04c2050c16f872905b62b4a00ac8a9021e18646a18ad080230a6c3f3400d801a0a8400882df115218042ff84eb1c260054010802b005a1f84486846f07ce2b34544801705920d941878856805b0e5428b402b802a046c4164021801a006c28b4015801a0a84008806b11520fe40ea81f7069e08f466f401182020e544b2400d8542229c008800d002a00842bf877f005305f4096402185ba0344059817d15aa09d4064401581a2005a008c8a909d6004400a81130f0207cc5df861713e20c2c19080f507ca1f9200ac739002300341ca817d002204b456a40118f060f844da400d8116228a001c46d08ee22fa000c003001a13942718015089200ac0008b0f17a62ee472a8e3d0a9e00441738171090a2fb2008c00d09ca139c598805100a62ea4014802d01d20d6c06a8b488003138c01580150892000c000800d09ca148428f802102f20d6c0d387b700220534018802f179206142ba8e3d0b0e153c0f18271006a0b9c0b88485185900be006851f0a4213940bc87b70022069c1ad844909ce00dc01782711d220144029802d01d203545a382e516a100be01b81f709c6147c006852109ca05e43db814d00220714044835b089200d42a78e3d030a04147a8802e806f139427182e7090a037a01ac4e700a2014c01680e901aa2f42018c02b0a3e003429084e5004205e43db814d038a138c00a8449000600045938b0d096606145958579090a170c1738038805f0b9c224802f1782013c2a785bb07162f0a017c4e509ce3cac7aa8bc3178a01cc74b80d70b862d1c2ac883a805700bc740800102ae2e1c0238043005213940bc81a7002a000c271803100562c9c57d8b1b096600dc1928b2b056e2c7a015c51f067613942738035167630445a9814b05ce04740154035889200d45e082e5181d00d62248c9d0a9e15442dd855b071600dc59c4031801a2fa45878b3317c204cc64e402f801a00845d48b0f005e00045f480150892397c5f1402189c6000c00a84490002003427285210a3e00c401a8b27161a12cc3478b2b0af2121401085c305ce072401ccb1f05320e2c5914035802a138c00180310892000400684e50a42147c01a8bc909662f3c242802105ce07245e18b310a9e16ec74b838b178a3cac5e04035802a138c018802f089213943478e3d0a9e01440b8804a80631124001800116122e9c01c8bb28043005422484e509c6121417380310006003401a8b0f175200845dc403588ca1124258803516122e9c01cc2e5176100d627284e31e2a03dc2ce813f014100c60018001164e2f245d98021993e1a3a00ac00109c6139445a847f185a00345f684b1009230c2001c001001a139429084e30a3e060400a847f116a3a9c5f68c2d004200c45da81c11e2a205c40a84b1000500c600684e50a42147c0aa808e804313940d38179001a2fb45da81a917b9005601a8015000200e400a804b006200d4000803b0041012e00084e509c60b9c2428e9a807713940bc84490076115c6168c1f1d1e2ed201dc4e309ca07a41388179089200ec2588bb7005e397c610403b98322ecc01780510a9e155c2dd85890532047c6128f2b16750086272803102f200d400a8449000200ec22b802100be306201dce9b060a07da010c0210892139426384c509c6117424282e70962308401d8c14806300d400a8001006200e65958457165e12c45934031806a005400080311832307c22b84b1184100c600a844900020034290851f0062115c6168e9b03ee0c1401c81c9176a3cac01780510096309a018c0350892000427284c7098a138c22e848505ce016c02f807b182a00c401d407b896200d202fc4e318222e040748bfb047e085c10e8c0702762dc202dc00d0a42147c01c81c91e56016c5d98c25005e2574028405b89622edc614802f00a2012e0cd8e96806b0034000801517da2f8c5f4803517520034587802f00022fa45f182f103ee11241808be100772e2c1c54035801a139427180390ba60cdc0bc8be100522ccc0d382e8802b003400a8b0f00022fa417d81f708ca11245f1830505f6003401c8ba91e663dda00ac4650892000400a84b318320bcc0fb8305006a00e602385d2806b0034272852109c6147c5d9802f171e30947958b3b039206bc04f8f14802b00042598b268003005400081db1cd10006000846509ca131c26284e308ba22d200ac00108ca139426384c509c600d2000c001002a0b9c17f83030042304c5958c1f030e014200ac1f700021394271803b090a2ed400a800d17da139427382d1066200e418f8147167900ee27284e3090a2caa010c05b163600ec58440018042000402584e700b30ecc00b40018002119402c84e5098e131403d805f00fe11845ca8095167d01fe793800080bf0164000807b0096119417384e5098e131402f808115f901ee232800d09ca131c262851909c6139c45a807b08c239240d5824280bf01fc043805f169d021e23284e5098e1314040cb9508c23c9a03fc4e3047e036c18d80ed00fe13942718b51170a153c2dd85e1089222d203fc06b08ca139426384c50996138c5ca8461046a22fc380834103b9017e076831a8003012c17380590a42146428f807f010e304c60f8031052a017c063800116ea03e404a80810aa2) (q (ReplayFast.packedGroup 6 0x1fdc57a83e1010e2b840428a488113005408b82df0c02384c2d0801300ba006c3c4405d80ba2172037c013022e0b7c3008e1300de168400a805d00b2145a037c015022e006c08b82df0c0200341eb85e90bba01ac00a89f713f613ac38d89f080b3005400d8116809b39ec3a04019872e016408b82df0c0217a403580150032004c2d08e1300ba177402684eb0e362172026c013022e0b7c30085a11c26005400c805d06360e5c2f485dd00d627ec05d83a70e36285200cc019072e045c16f86011c26004c73d8583022e0b7c3008e13002639ec08b82df0c0e151c300806b002a125c00f878880330e5c04140138032045c16f86010bba0ad40b485e910660054208806b0c9e0a942098497002620b42618f908027006408b82df0c02177415a81690bd220cc00a841100d6193c15284130c0e125c2ee85470846007c220877712ee0f941ed84fb12c6003402280131e35006608b806b05be18042ee88330c9e0a9415a81690bd2005420884130031005600a806f05be17fc6f186010bba01ac0268cad00b61302026c819009a0054037806b05be180479885dd056a0054037806b05be1804798822109810136026801500de0b7c03586011e6220da026c01500de0b7c2ff8de30c0e151c34083eb062a0d2400a8c530099021e765863101fe0fac1dd81110019016e275822280a7097473c81390c6101161b58cc318560db416582a50da2021c213403d872e00aa005c0d1073a0e7c1d08253001600f40fb80450a62016c3ca809d0f32014c079848500da0bbc18d88b9111e3a34315405b801606e43cc807a807b1a6c48e81b900b5002e00e839f008a0e841298531001601b41688127063603cc24282ad0f1636bc055821f013a08740b2879506e20c4c0464013872e0eac009803c810f10343e14085892e016a041c0b90e0501767398e7b02d20172040c5e90bba10440f6864e80030004056400b8002002a033c00100cd01fe00086ca80f70004070407780021e3a03ac0010ce101c600080a680bf000406e405b800219ba029c0010375014600085cc809f0004292404b80021382024c0bf106a22e4461881b008f104473d85910b0207d40b680711add00ee000840901d610ec32540398d7e07da01ac39b051d00161ca8005006a00b40b4877c800b0e6c01a802d005613fc0fb82c902fa00145908383047e247414284830d7d00de000864502ee120c0ac871e806b0e6c01a817d018200dc41988370a0e181c2a38d01186e17b40ef87a5028900de01a81f7005600b40be816909fe18b4059839506b2188421d823f0c9500d6000802b092600b40b484ff018200d41d5884901c100d632d82c9034616bc01a882d10ae322c24789c0806b0b2428386070bfe0f542a38de3001a032c4198075127100b60158063005a00d415883fb0cb60d4a01ac02b005a005c00080c104a6018c24980e10d96135c26684d509b20034186813707ae314c191853716be38b4308856108c500b60158063005a35cc32e83fa805b00b401a83e50e7d00d60168f8b02fa0f943ab85b30e8100b67c58841113e13bc5df849d0c2e0c84429402b818200dc01c803b009201bc01589c50e6618bc560402b80de012c3008e13006a094c01586f302fa1cc4016870e805701bc02586010bfe378c2d08047135a00ac4fa404789d602ec02340358c7600d42b3814080930e540378049136e01bc024800d009618041ea85a115be215c2a68e6c809301bc01b804b0c02384c0248e7b0b8e2612024c06f00960124300404b9c1e3d6a024c037007201bc059803b072a384c2d0804904a605f428386070bfe151c0258919141a2bc479180ff065a04a2025cde302fa01bc025885700ea282a025c17d00de092c46e83671385012602580490bfe383a024c0490e0a092c0254049820e0c6a023c17d00de171c2b28a7711ba270c25f826a80770e6c0424039807601bc01c803703ee011c0258e0f00921804709825a809727143fa86f50e6501260378e0f0c0e151c1f08477069e30dc3f9403b807200ec023c39b0072005a01dc4ff003a0eda01cc03902fa00ec022853104a2011c059812b0e2604243ca825704de04841f5835d0815011e01c817d0076199c3008e13008a00dc037819d130a122c34f4045800214c4128849700ee37e403987a10d961fa4737817b130d00ee01c817d006e01bc0fb89c509de140c3008e1300762a7c35a8076807701bc4e284ef02fa140c3008251069634840ef879504ae06345064039806e01bc0be8039138a1fd40f984ef0aca02dc05e83ab0e6500e600080370072094446c84970d960f6c006403982fa01bc3c387f303e6199c30085ff1bc6236400085a109d6094424b86cb0f36003466e8f7b04c6398424383c2806f01bc417403592be159c4d64003800607da017c46d03ed003615088a5114e22a4275800d01820b7c2ff8de30b9204fc67e400d914e00bc03788a9001a2044237882a801b229c01788a9001a2294018c06f05be18042ee806b195a01f4245402f9146215445388a902fa0034129802f0a62128c452402f914e22a40be800d005e38540b48083002d00be41988a7115205f433385ff1bc6181c2a38075114100b633386010b4206746bc8f2280571e747bd40218ee206f2006c00d0a2d00562118044801b0e54006401182fa30ec623400d801a) (ReplayFast.packedGroup 6 0x2d841498489003d01f61cf800b0a62094c14681eb016604940e68e8b07420e3c11f838d00fa08d40fe807e8163126400f842f0eb61dac054850c802301fc008404f8522013c04881b9036102b601780f3082e0252055c2fd03ed02a617681f681370d3c0fb407f877237a2006c3d3001901f61f7800c80db0dec03f4045811a01f40fb81d5011a007c02280ab000a0e5403683e30152020a03ec01f008a02ac0028473013601f404140ab8156020c05683e300d902b61ca882d01560f7c04140ab82c6023203fc08d002e0f5c129807e80c7056c12e84bd0471004e0468063002e01ac1a983d507be003401e81631806004c27c836080ff01fc00640a99c6e01f204dc473069601141578655003d023604d83950119029e23981f680b706fc02d40a380a207fa026c1f503e60132050c08302da0212002c00511710126002804880670014019409f800a045204ec00505a5026e0028134813300140854097800a046204ac005117d023e0028f14811b001419e408b800a0d32044c0050161021e0028a44810b001447f4083800a255a040c005145501d60028a9680df00143b1406d800a2582035c0051161019e00288c680c700143364061800a245202ec0050ced016e00289be80b300145744055800a27b2029c00511d901360028988808b00144bd403f800a217a01ec005111d00ee00288d28063001440d402d800a20d2015c00510dd00a6002889c803f001446140159a660032009c397090617da008cb7b001900267898388800b00441fc8017000a002445d80130012001442c8663002a004427f8e0f0c02384c7398e7b02d202cc00f806b0736006c1b484fd063a20547bc886b00da0db453986d107aa00343e188b7081a09aa00fc0050079004e008800500120d12002c015002200a40158013000a0b7c3008e131eba39cc0b4801e80570e5c009402980220fe400b83970052018c0b480150022001416f86011c2639cc1844029802a13fc2498397059216bc12484ab1a11005600884ff00260054014802b02c6124c1cb82c90492001435c848309f60f541b0800c80573b3400840298e7a0f840084015801220ba009c1670023004c008801505be18047098029005620b43a6803f10ae02dc7398055063500ae1ca80298022005416f86011c2600a40158f85002a0b7c3008e13002200ac73d83e510a500ae026873c8053004400b83a10105004e0088015001220bc455874f10b20b7c3008e1300123b941ca88968023005416f86010b42384c00484ff002220bc009886b03d2095445d812310b1004e00480110056005403582530a6222ec25188b6802300ac00a82df0c02384c035801104a614c40148013001a1444033843100da05a421e8e7301963b02009c53104a601ac1eb801309460e5444f4013872a226a008c01102c6018c0b4802d00220954015849502c6018c38c801509fe004c24a8bf907de2dec0b98c590c79004e0b18063092a095438c851109fe030c1d081f7048600ea008c01505be1804709806b0022018c0b48013082e00b403a81f10402208c41b80cd1005004e008806302d2005416f86011c2603f400980a8805b005416f86011c2600341ec82251ce62142008c01505be18242d88259002a0b7c3008e13002205a4739885d109a2184360846a8023005416f802d0c1216c4008887100c204c46854011805613ac018884d0022219c34a83a10db500c600a82df0bfe378c30085a100a60784235885c805b0b7c2ff8de30c021684404881d00a6201a015c0091156005441682df0c02384c42b8e7302d2005c00fc01100c500560608015003e00ac41688131086215c45980d904c6180c2d18ebd115d00ae12984ff0a621bc411f802901b20ecc016402982fa221a00fc0150062007c40f8837100620840fc830b1065007e00f80d9005a00a41cb802a805b07dc016847702d20804645859516b2212a015c67f0766271c0be80830ac9007e00484ff003d005606084ff002a00c4068802b008a02141d9839701a608fc0418b4c802b0304004800b00290116004896e803f00ac00f882e8053011447480290cb101164138747107e00a41f288848063002400ac82d002a22aa00fc84507520ecc44b862f063900564218029002d004e16f85ff1bc6181c2a3806b002615a424f8d41100d004e16f86070a8e01ac40e864d1189002602c811700260b7c004801507c617fc6f189ef00b627aa00ac013001200541f1888d00d60b7c30084eb0bfe378c2f4837d0b9209146ba40158012004c00a83e3154d0056004806b05be18042ee80131c26193c79a837f1cf62562009c009002a004c54389e31506127411688d90062219a00cc00b002d004e0048ec105be180470985a10026005400b800b10ce006412a8123113d006616f86010c0e151c0358963010220ca009c8d90013045c00a801b0012011408b82df0c02005403585dd003207dc5e686070a8e125c00f89fa8013011408b82df0c0217a42088015002601ac33981690bba193c1528413003207dc5e6816b02de0aac037851107721684709831f1cf602cc6158017010a219c0048e7b016a026c76587de8013005c1fc800907d2098444f40458026045c16f86010b42384c00a805d1f16045c16f86011c26004c0448e7b0166005403585dd0b42017403785110bfe378c207804509f6))) (q (q (ReplayFast.packedGroup 5 0x3c0038003072e0e6c00980110662094c073401180060e641cd831b003a0e5c004862103860042009c399000600740f4400f804a001e1cd8399001208fc0038dba801b20b402d8060800f0e643f1800387360e64004823f0732000c1cd831b072e0e54348808b06b233dc63d80f11ad9000e1cc839b072e002400182c9000e003411f8038801b000c00382c9072e3d141cc80ac800f0e6c003800d16420e641cb800906d208fc48e82850905003600183990736001c021839700120da400e80c5049208fc48e803680070e640038397002a03141c3800d0cae21f41ab8515001e000a006c399072e0e54045835906d20054062800d000e010c0098dbb17fa00da00ac007006a00361cc839b000e0e5c0048369003a2c8411f891d050a0254241802f070e00e2003c00d07320e6c18d8397003a00241ca801b11ea022c05981ef01320054003859107be151c0308ddd010d006e00e800904160e641cb839512220d6404583870046004e1cc80090f51003e004836909f206b403880a2801b0e64046400987320e6c0078009072a0b2403583df0079002600983950076003c1b4800909260e2406780e5014a00cc10c800c8013003c1b4801b0076004c00483970d71004e1ca801b001e0da41c4803b09fa009c0bb8e4b00a2004c02b4027872a006c1cb800f003e0da41c480c509fa1ae431981ef0a2a0d64045803d00ee01042178483009608bc34c8213060e008c10a85f507d60f7c01380588083025c390403b801e0da41678bdf011900ce1b481831811008e6d58c7b015236c2007c399001d0056042808300aa01d4040814903c21872007c00f072a02cc00d80488023023c0bc80f3090a20f2007c399072a006c00284fd06d20e5c1cd8389014e0c6c152800f00760174030809b0022014c21680230b8a17542f980ab07be12d408180a114e60db4368804b081a109c2f183d50b2a39ec078840307d6005404e805f0129008e2ee864f003d00461f0806e801f00b40028397014e05b479885f3000a0e5c053836907120a94216839510ae026c01984b4801708fc04f4007809a080a000c001000e0ed40464007872a00041cf8088800302cc003800b0a62094c0928ed708160544049839d073e3cb4000807b066601e400780108003002c28a879900021ae2003c39f0742094c29880b31dae01040488291047e002c0598253024a14c476b8041012206ac1488b7700fe01ec0348065194e086c10880af00962dbc0278023000e0e7472180b0809f1c3424c40418166094c0928ed700fa0e7c653800b04a614c403f804f07420102058c0ad0161010611f83f3008101fe73883290a6e) (ReplayFast.packedGroup 2 0x5a4010400b9ace10ac2a580a68013007c01f802b00ce00c424e8062800f00a41f1803c80070e64001839701e60e64003801d0119001e1cc8397000e0024001800b002600440028369001a0a941c480b3001e081a009c09b00c1004604d882c80170eac242800a801b026c006400f8822007a003c399011a)) (q (ReplayFast.packedGroup 1 0x400c80088003000400f8009005200c401f800700da011c249800480030024000801680130234003803f003e0024022816300e607d400280170016) (ReplayFast.packedGroup 0 0xa84001802d011a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22678 : (runProg 6 (evenMask 217) (s22678,get4 s22678 0) p22678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h15 h20 h28 h30 h46 h56 h64 h68 h80 h84 h90 h93 h99 h107 h108 h117 h120 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s22678 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5056 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5565 u93 93) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2469 46),(R Z6562 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3859⟩,⟨⟨(R u71 Z321 71),(R (R Z5136 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1641,Z5712,Z1641,Z1641⟩,⟨(R Z2716 u84 84),(R (R Z6847 u28 28) u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z4322⟩,⟨⟨Z609,(R Z5267 u127 127),Z609,Z609⟩,⟨(R u108 Z1858 108),(R Z5964 u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7160,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4799 u93 93)⟩,⟨⟨Z917,(R Z5423 u93 93),Z917,Z917⟩,⟨(R u108 Z2164 108),(R Z6256 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3531,(R (R Z7472 u80 80) u99 99),Z3531,Z3531⟩,Z4956⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1378,Z5598,Z1378,Z1378⟩,⟨(R Z2556 u117 117),(R Z6650 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z3994 u93 93)⟩,⟨⟨(R u1 Z398 1),(R (R Z5165 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),(R Z5743 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2836,Z6889,Z2836,Z2836⟩,(R Z4576 u117 117)⟩,⟨⟨Z684,(R (R Z5309 u117 117) u127 127),Z684,Z684⟩,⟨Z1925,(R (R Z6004 u68 68) u99 99),Z1925,Z1925⟩,⟨(R u126 Z3206 126),(R Z7241 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4861⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5456,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6340 u80 80),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3591,(R Z7733 u28 28),Z3591,Z3591⟩,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5092 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1445 u84 84),Z5633,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2608,(R Z6745 u68 68),Z2608,Z2608⟩,(R Z4108 u117 117)⟩,⟨⟨Z467,(R (R (R Z5186 u20 20) u84 84) u127 127),Z467,Z467⟩,⟨Z1746,(R Z5778 u127 127),Z1746,Z1746⟩,⟨(R u57 Z2947 57),(R Z6998 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4737 u93 93)⟩,⟨⟨(R u15 Z764 15),(R (R Z5351 u90 90) u127 127),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u71 Z2013 71),Z6104,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3326,Z7278,Z3326,Z3326⟩,(R (R (R Z4907 u20 20) u84 84) u93 93)⟩,⟨⟨Z1124,(R Z5493 u127 127),Z1124,Z1124⟩,⟨(R u46 Z2304 46),Z6418,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3649,Z7771,Z3649,Z3649⟩,Z4996⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u15 Z1563 15),Z5680,(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R Z2663 u99 99),(R (R (R Z6786 u68 68) u80 80) u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨Z522,(R Z5221 u127 127),Z522,Z522⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5843 u117 117),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u121 Z2964 121),(R Z7073 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4758 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5380 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2081 u120 120),Z6188,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3413,(R (R Z7416 u80 80) u99 99),Z3413,Z3413⟩,(R Z4933 u117 117)⟩,⟨⟨(R u56 Z1197 56),(R (R Z5531 u93 93) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6502,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3780,Z5029⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5060 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1341,(R (R Z5571 u93 93) u127 127),Z1341,Z1341⟩,⟨(R u108 Z2497 108),Z6584,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3864⟩,⟨⟨(R u71 Z328 71),(R (R Z5141 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1654,Z5725,Z1654,Z1654⟩,⟨Z2735,(R (R Z6856 u68 68) u99 99),Z2735,Z2735⟩,(R Z4356 u117 117)⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z5275,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1879,(R Z5974 u68 68),Z1879,Z1879⟩,⟨Z3102,(R Z7173 u80 80),Z3102,Z3102⟩,(R Z4813 u93 93)⟩,⟨⟨Z958,(R Z5429 u93 93),Z958,Z958⟩,⟨(R Z2187 u110 110),Z6276,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3550,Z7520,Z3550,Z3550⟩,(R Z4962 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5078 u20 20) u84 84) u90 90),Z35,Z35⟩,⟨Z1386,(R Z5604 u117 117),Z1386,Z1386⟩,⟨(R (R Z2582 u54 54) u58 58),Z6670,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z4022⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1714,(R Z5752 u127 127),Z1714,Z1714⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6912,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4632⟩,⟨⟨(R Z703 u110 110),(R Z5320 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1954,(R Z6012 u68 68),Z1954,Z1954⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7250 u28 28) u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4876⟩,⟨⟨Z1077,Z5465,Z1077,Z1077⟩,⟨(R u108 Z2279 108),Z6358,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3613,(R (R Z7741 u28 28) u99 99),Z3613,Z3613⟩,Z4981⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5643 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2613,(R Z6756 u68 68),Z2613,Z2613⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z479,(R Z5193 u90 90),Z479,Z479⟩,⟨Z1755,(R (R Z5785 u117 117) u127 127),Z1755,Z1755⟩,⟨(R u121 Z2952 121),Z7045,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4743⟩,⟨⟨Z777,(R Z5357 u90 90),Z777,Z777⟩,⟨Z2030,Z6126,Z2030,Z2030⟩,⟨Z3337,(R Z7294 u80 80),Z3337,Z3337⟩,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z1128,(R (R Z5505 u117 117) u127 127),Z1128,Z1128⟩,⟨Z2336,Z6430,Z2336,Z2336⟩,⟨Z3661,(R Z7801 u99 99),Z3661,Z3661⟩,Z5004⟩⟩,⟨⟨⟨Z288,(R (R Z5120 u20 20) u84 84),Z288,Z288⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5692 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2668,(R (R Z6791 u68 68) u80 80),Z2668,Z2668⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨Z546,(R Z5229 u93 93),Z546,Z546⟩,⟨Z1819,(R Z5852 u127 127),Z1819,Z1819⟩,⟨Z3018,(R Z7077 u80 80),Z3018,Z3018⟩,(R (R Z4763 u20 20) u84 84)⟩,⟨⟨Z864,(R (R Z5396 u90 90) u127 127),Z864,Z864⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6200,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3472,(R (R Z7445 u28 28) u80 80),Z3472,Z3472⟩,(R Z4939 u90 90)⟩,⟨⟨(R (R Z1230 u84 84) u120 120),(R Z5537 u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u46 Z2370 46),Z6514,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3803,(R Z5035 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5065 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1368,(R (R Z5580 u93 93) u127 127),Z1368,Z1368⟩,⟨(R u57 Z2512 57),Z6610,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3880⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1658 u80 80),(R Z5731 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6864 u68 68) u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4422⟩,⟨⟨Z654,Z5292,Z654,Z654⟩,⟨Z1902,(R Z5988 u68 68),Z1902,Z1902⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7197 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R Z967 u84 84),Z5441,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6304 u80 80),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3568,(R Z7595 u28 28),Z3568,Z3568⟩,(R Z4967 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1391,Z5610,Z1391,Z1391⟩,⟨Z2589,Z6710,Z2589,Z2589⟩,Z4056⟩,⟨⟨Z436,(R (R Z5176 u20 20) u84 84),Z436,Z436⟩,⟨Z1726,Z5766,Z1726,Z1726⟩,⟨(R u56 Z2888 56),Z6923,(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4656⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R (R Z5332 u90 90) u93 93),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1963,(R Z6044 u80 80),Z1963,Z1963⟩,⟨(R u126 Z3306 126),(R Z7256 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4890 u117 117)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5471,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2284 108),(R Z6374 u99 99),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3619,(R (R Z7749 u28 28) u99 99),Z3619,Z3619⟩,Z4986⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z5104 u20 20) u84 84) u93 93),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u126 Z1541 126),Z5656,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2632,(R Z6762 u68 68),Z2632,Z2632⟩,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z488,(R Z5203 u90 90),Z488,Z488⟩,⟨Z1759,(R Z5819 u117 117),Z1759,Z1759⟩,⟨(R u121 Z2956 121),Z7051,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4750 u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z5366 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6142 u99 99),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3352,(R (R Z7300 u80 80) u99 99),Z3352,Z3352⟩,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u71 Z1165 71),(R Z5514 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2345 u110 110),Z6446,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3749,(R Z7821 u99 99),Z3749,Z3749⟩,Z5010⟩⟩,⟨⟨⟨Z292,(R (R (R Z5126 u20 20) u84 84) u127 127),Z292,Z292⟩,⟨Z1606,(R Z5697 u127 127),Z1606,Z1606⟩,⟨(R u56 Z2677 56),(R Z6827 u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z4196⟩,⟨⟨Z557,Z5237,Z557,Z557⟩,⟨Z1825,(R (R Z5859 u117 117) u127 127),Z1825,Z1825⟩,⟨(R u57 Z3029 57),Z7104,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4768 u90 90)⟩,⟨⟨(R Z887 u20 20),(R (R Z5402 u90 90) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6214,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3498,(R (R Z7451 u28 28) u80 80),Z3498,Z3498⟩,(R Z4945 u90 90)⟩,⟨⟨Z1235,(R Z5543 u93 93),Z1235,Z1235⟩,⟨Z2429,(R Z6534 u28 28),Z2429,Z2429⟩,Z3826,(R Z5041 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1373,Z5587,Z1373,Z1373⟩,⟨(R u121 Z2541 121),(R Z6634 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3886⟩,⟨⟨(R u1 Z389 1),(R (R Z5152 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1672 1),(R Z5737 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6876 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4528⟩,⟨⟨Z663,(R Z5302 u127 127),Z663,Z663⟩,⟨(R Z1921 u117 117),(R Z5996 u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3200 126),Z7213,(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4832⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5448,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6316 u80 80),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3574,Z7659,Z3574,Z3574⟩,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1427,Z5615,Z1427,Z1427⟩,⟨Z2598,(R (R Z6733 u68 68) u80 80),Z2598,Z2598⟩,Z4074⟩,⟨⟨Z453,(R (R Z5181 u20 20) u84 84),Z453,Z453⟩,⟨Z1740,Z5772,Z1740,Z1740⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R Z6939 u80 80) u99 99),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R Z5341 u90 90),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R Z1975 u110 110),(R Z6074 u99 99),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3319,Z7270,Z3319,Z3319⟩,(R Z4903 u127 127)⟩,⟨⟨Z1118,(R Z5484 u117 117),Z1118,Z1118⟩,⟨Z2295,Z6406,Z2295,Z2295⟩,⟨Z3635,(R Z7760 u28 28),Z3635,Z3635⟩,Z4991⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1554,(R Z5662 u127 127),Z1554,Z1554⟩,⟨Z2652,(R (R Z6780 u68 68) u80 80),Z2652,Z2652⟩,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R Z492 u90 90),Z5212,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1763,(R Z5831 u127 127),Z1763,Z1763⟩,⟨(R u121 Z2960 121),Z7059,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4754 u20 20) u84 84) u93 93)⟩,⟨⟨(R u65 Z845 65),(R (R Z5372 u90 90) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2077 u120 120),Z6172,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3359,(R (R Z7404 u80 80) u99 99),Z3359,Z3359⟩,Z4922⟩,⟨⟨(R u71 Z1172 71),(R Z5525 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6460,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3762,Z5015⟩⟩,⟨⟨⟨Z296,(R (R Z5131 u20 20) u84 84),Z296,Z296⟩,⟨Z1633,(R (R Z5704 u117 117) u127 127),Z1633,Z1633⟩,⟨Z2695,(R (R (R Z6841 u28 28) u68 68) u99 99),Z2695,Z2695⟩,(R Z4266 u90 90)⟩,⟨⟨(R u108 Z582 108),Z5260,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1834,(R (R Z5871 u117 117) u127 127),Z1834,Z1834⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7145 u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4791 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),(R Z6236 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3506,(R Z7463 u80 80),Z3506,Z3506⟩,(R Z4952 u93 93)⟩,⟨⟨(R u57 Z1248 57),(R Z5549 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,(R Z6548 u28 28),Z2454,Z2454⟩,Z3833,Z5049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5566 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6576 u99 99),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3860⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1643,(R Z5713 u117 117),Z1643,Z1643⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6848 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4332⟩,⟨⟨(R u15 Z615 15),Z5269,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u108 Z1861 108),(R Z5968 u68 68),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7164,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4800⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5424 u93 93),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u108 Z2166 108),Z6260,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3545,(R Z7481 u80 80),Z3545,Z3545⟩,Z4958⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1379,Z5600,Z1379,Z1379⟩,⟨Z2560,(R Z6652 u99 99),Z2560,Z2560⟩,Z4002⟩,⟨⟨(R u65 Z415 65),(R (R Z5166 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1706 u99 99),(R Z5746 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6892,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4584⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5316 u90 90),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1928,(R Z6006 u68 68),Z1928,Z1928⟩,⟨(R u126 Z3208 126),Z7243,(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4862⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5457,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6342 u80 80),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3593,(R (R Z7734 u28 28) u99 99),Z3593,Z3593⟩,(R (R Z4978 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5095 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5634 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2610,(R Z6746 u68 68),Z2610,Z2610⟩,Z4114⟩,⟨⟨Z470,(R (R (R Z5188 u20 20) u84 84) u117 117),Z470,Z470⟩,⟨Z1750,(R Z5779 u117 117),Z1750,Z1750⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7037,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4738⟩,⟨⟨Z770,(R Z5352 u90 90),Z770,Z770⟩,⟨(R u71 Z2018 71),Z6108,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3327,Z7284,Z3327,Z3327⟩,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨Z1125,(R Z5495 u117 117),Z1125,Z1125⟩,⟨Z2308,(R Z6422 u99 99),Z2308,Z2308⟩,⟨Z3651,(R Z7777 u99 99),Z3651,Z3651⟩,Z5000⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5115 u20 20) u84 84),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1566,Z5687,Z1566,Z1566⟩,⟨(R Z2665 u99 99),(R (R Z6787 u68 68) u80 80),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R u107 Z529 107),(R Z5224 u93 93),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),(R Z5846 u127 127),(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7074 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4760 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R Z5381 u90 90) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2082 u120 120),(R Z6194 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3422,(R Z7418 u80 80),Z3422,Z3422⟩,Z4935⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5532 u93 93),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6506 u99 99),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3783,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5061 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1358,(R (R Z5573 u93 93) u117 117),Z1358,Z1358⟩,⟨(R (R Z2504 u80 80) u110 110),Z6592,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3866⟩,⟨⟨(R u71 Z329 71),(R (R Z5142 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1655 u80 80),Z5726,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6858 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4374 u93 93)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5276 u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5976 u68 68),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u108 Z3116 108),(R Z7181 u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4816 u93 93)⟩,⟨⟨Z961,Z5433,Z961,Z961⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6284,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3563,(R Z7529 u28 28),Z3563,Z3563⟩,Z4964⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1388,Z5606,Z1388,Z1388⟩,⟨(R (R Z2585 u54 54) u58 58),Z6680,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4042⟩,⟨⟨(R u65 Z424 65),(R (R Z5172 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1715,Z5761,Z1715,Z1715⟩,⟨(R (R Z2876 u120 120) u127 127),Z6919,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4636 u117 117)⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5326 u90 90) u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1956,(R Z6022 u68 68),Z1956,Z1956⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7252 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4883⟩,⟨⟨Z1079,Z5466,Z1079,Z1079⟩,⟨(R u108 Z2281 108),(R Z6362 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3614,(R Z7743 u28 28),Z3614,Z3614⟩,Z4983⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5652 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2619,(R (R Z6757 u68 68) u99 99),Z2619,Z2619⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨Z481,(R (R Z5194 u90 90) u93 93),Z481,Z481⟩,⟨Z1756,(R Z5788 u127 127),Z1756,Z1756⟩,⟨(R u121 Z2953 121),(R Z7046 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4744⟩,⟨⟨(R Z784 u8 8),(R Z5361 u90 90),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨(R u56 Z2042 56),(R Z6130 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3339,(R Z7295 u80 80),Z3339,Z3339⟩,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R u71 Z1158 71),(R Z5508 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2339,Z6432,Z2339,Z2339⟩,⟨Z3663,Z7806,Z3663,Z3663⟩,Z5005⟩⟩,⟨⟨⟨Z289,(R (R Z5121 u20 20) u84 84),Z289,Z289⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5693,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u56 Z2671 56),(R (R Z6792 u68 68) u80 80),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z547,(R (R Z5231 u93 93) u117 117),Z547,Z547⟩,⟨Z1821,(R Z5853 u117 117),Z1821,Z1821⟩,⟨(R u57 Z3019 57),(R Z7079 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4764 u20 20) u84 84) u117 117)⟩,⟨⟨Z873,(R Z5397 u90 90),Z873,Z873⟩,⟨(R u121 Z2115 121),Z6202,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3488,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3488,Z3488⟩,(R Z4941 u90 90)⟩,⟨⟨(R (R Z1231 u84 84) u120 120),(R (R Z5538 u93 93) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2401,Z6524,Z2401,Z2401⟩,Z3805,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5066 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1369,(R (R Z5582 u93 93) u117 117),Z1369,Z1369⟩,⟨(R u57 Z2515 57),Z6622,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3881⟩,⟨⟨(R u71 Z364 71),(R (R Z5149 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1659,Z5733,Z1659,Z1659⟩,⟨(R u126 Z2815 126),(R (R Z6867 u68 68) u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4474⟩,⟨⟨(R u46 Z656 46),(R Z5294 u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1908,(R (R Z5990 u28 28) u68 68),Z1908,Z1908⟩,⟨(R u126 Z3195 126),(R Z7200 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4825 u93 93) u127 127)⟩,⟨⟨Z1023,Z5443,Z1023,Z1023⟩,⟨(R u107 (R Z2241 u99 99) 107),(R (R Z6310 u28 28) u80 80),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3569,(R Z7596 u28 28),Z3569,Z3569⟩,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1392,Z5611,Z1392,Z1392⟩,⟨Z2590,(R Z6715 u68 68),Z2590,Z2590⟩,(R Z4058 u90 90)⟩,⟨⟨Z440,(R (R (R Z5177 u20 20) u84 84) u127 127),Z440,Z440⟩,⟨Z1729,(R Z5767 u127 127),Z1729,Z1729⟩,⟨(R u56 Z2897 56),(R Z6925 u99 99),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4666⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R (R Z5333 u90 90) u93 93),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨Z1966,Z6058,Z1966,Z1966⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7265 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R Z4893 u127 127)⟩,⟨⟨Z1105,(R Z5472 u127 127),Z1105,Z1105⟩,⟨(R u108 Z2286 108),Z6382,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3620,(R (R Z7751 u28 28) u99 99),Z3620,Z3620⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z5105 u20 20) u84 84) u93 93),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u126 Z1542 126),Z5657,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2635,(R (R Z6764 u68 68) u80 80),Z2635,Z2635⟩,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨(R Z489 u90 90),(R Z5206 u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1760,Z5821,Z1760,Z1760⟩,⟨(R u121 Z2957 121),Z7055,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5367 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2058,Z6150,Z2058,Z2058⟩,⟨Z3353,(R Z7333 u28 28),Z3353,Z3353⟩,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨(R u71 Z1167 71),(R (R Z5517 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2346 u110 110),Z6450,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3756,(R Z7825 u99 99),Z3756,Z3756⟩,(R Z5011 u127 127)⟩⟩,⟨⟨⟨Z293,(R (R Z5127 u20 20) u84 84),Z293,Z293⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5698 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2678 56),(R (R Z6829 u28 28) u68 68),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z4216⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5240,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1828,(R Z5864 u117 117),Z1828,Z1828⟩,⟨(R u57 Z3031 57),(R Z7128 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4778⟩,⟨⟨Z897,(R (R Z5407 u90 90) u127 127),Z897,Z897⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6224,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3500,(R (R Z7452 u28 28) u80 80),Z3500,Z3500⟩,(R Z4946 u90 90)⟩,⟨⟨(R u57 Z1239 57),(R Z5544 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2432 107),(R Z6538 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3827,(R Z5043 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5071 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1374,Z5592,Z1374,Z1374⟩,⟨(R u121 Z2542 121),(R Z6636 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3974⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1692 65),(R Z5739 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2826 56),(R Z6883 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4560⟩,⟨⟨(R u46 Z665 46),(R Z5303 u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1922 u117 117),(R Z5998 u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3201 126),(R Z7217 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4837 u127 127)⟩,⟨⟨(R (R Z1047 u5 5) u23 23),Z5452,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R (R Z6322 u80 80) u99 99),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3575,Z7665,Z3575,Z3575⟩,(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5089 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5616 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2602,(R (R Z6738 u28 28) u68 68),Z2602,Z2602⟩,Z4082⟩,⟨⟨Z456,(R (R (R Z5182 u20 20) u84 84) u127 127),Z456,Z456⟩,⟨Z1741,(R Z5773 u127 127),Z1741,Z1741⟩,⟨(R u57 Z2939 57),Z6957,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4732 u127 127)⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5342 u90 90),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R Z1976 u110 110),Z6082,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3322,(R Z7273 u99 99),Z3322,Z3322⟩,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z1119,Z5488,Z1119,Z1119⟩,⟨(R u46 Z2299 46),Z6408,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3642,(R Z7761 u28 28),Z3642,Z3642⟩,Z4992⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u15 Z1556 15),Z5665,(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2657,(R (R Z6782 u68 68) u80 80),Z2657,Z2657⟩,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨Z493,Z5215,Z493,Z493⟩,⟨Z1764,(R (R Z5834 u117 117) u127 127),Z1764,Z1764⟩,⟨(R u121 Z2961 121),Z7065,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4755 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5374 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2078,(R Z6174 u80 80),Z2078,Z2078⟩,⟨Z3373,(R Z7406 u80 80),Z3373,Z3373⟩,Z4926⟩,⟨⟨(R u71 Z1174 71),(R Z5526 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6484,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3763,(R Z5017 u117 117)⟩⟩,⟨⟨⟨Z297,(R (R Z5132 u20 20) u84 84),Z297,Z297⟩,⟨Z1634,(R Z5707 u127 127),Z1634,Z1634⟩,⟨Z2706,(R (R Z6843 u28 28) u68 68),Z2706,Z2706⟩,(R Z4274 u90 90)⟩,⟨⟨(R u108 Z588 108),Z5261,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1837,(R Z5954 u68 68),Z1837,Z1837⟩,⟨(R u121 Z3059 121),Z7147,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4793 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5417 u90 90) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2136,Z6244,Z2136,Z2136⟩,⟨Z3519,(R Z7465 u80 80),Z3519,Z3519⟩,Z4953⟩,⟨⟨(R u121 Z1276 121),(R (R Z5550 u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2456 46),(R Z6550 u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3835,(R Z5050 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5058 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5568 u93 93) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2485 108),Z6580,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3861⟩,⟨⟨(R u71 Z325 71),(R (R Z5138 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1650,Z5715,Z1650,Z1650⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6849 u68 68) u99 99),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4340⟩,⟨⟨Z632,Z5272,Z632,Z632⟩,⟨(R (R Z1867 u68 68) u99 99),(R (R Z5970 u68 68) u80 80),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7165,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4807⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5425 u93 93),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z2171,(R Z6268 u99 99),Z2171,Z2171⟩,⟨Z3546,Z7510,Z3546,Z3546⟩,Z4959⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1381,Z5601,Z1381,Z1381⟩,⟨Z2576,Z6654,Z2576,Z2576⟩,Z4010⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1712,(R Z5748 u117 117),Z1712,Z1712⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6898,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4588 u127 127)⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5317 u90 90),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1937,(R Z6008 u68 68),Z1937,Z1937⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7248 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,Z4866⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5460 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6348 u80 80),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3594,(R Z7739 u28 28),Z3594,Z3594⟩,Z4979⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5096 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1458,Z5636,Z1458,Z1458⟩,⟨Z2611,(R (R Z6749 u68 68) u80 80),Z2611,Z2611⟩,Z4116⟩,⟨⟨Z473,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z473,Z473⟩,⟨Z1752,(R Z5782 u127 127),Z1752,Z1752⟩,⟨(R u121 Z2949 121),(R Z7038 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4739⟩,⟨⟨Z771,(R Z5355 u90 90),Z771,Z771⟩,⟨(R u71 Z2019 71),(R Z6112 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3333,Z7285,Z3333,Z3333⟩,(R (R Z4909 u20 20) u84 84)⟩,⟨⟨Z1126,(R Z5498 u127 127),Z1126,Z1126⟩,⟨Z2310,Z6426,Z2310,Z2310⟩,⟨Z3653,(R Z7798 u99 99),Z3653,Z3653⟩,(R Z5001 u127 127)⟩⟩,⟨⟨⟨Z284,(R (R Z5116 u20 20) u84 84),Z284,Z284⟩,⟨Z1584,(R Z5689 u117 117),Z1584,Z1584⟩,⟨Z2666,(R (R Z6788 u68 68) u80 80),Z2666,Z2666⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u107 Z535 107),(R Z5225 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),(R Z5848 u117 117),(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7075 u80 80) u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5390 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2083,(R Z6196 u28 28),Z2083,Z2083⟩,⟨Z3434,(R (R Z7427 u80 80) u99 99),Z3434,Z3434⟩,(R Z4937 u90 90)⟩,⟨⟨Z1210,(R Z5534 u93 93),Z1210,Z1210⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6508 u99 99),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3789,(R Z5032 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5062 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1363 u28 28),(R (R Z5576 u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2507,Z6594,Z2507,Z2507⟩,Z3868⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1656 u80 80),Z5727,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6860 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4384 u93 93)⟩,⟨⟨Z652,Z5285,Z652,Z652⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z5978 u68 68),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u108 Z3117 108),(R (R Z7192 u28 28) u80 80),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4819 u93 93)⟩,⟨⟨(R Z964 u84 84),Z5436,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6292,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3564,(R (R Z7590 u28 28) u99 99),Z3564,Z3564⟩,(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1389,(R Z5607 u127 127),Z1389,Z1389⟩,⟨(R (R Z2586 u54 54) u58 58),Z6682,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R Z4046 u127 127)⟩,⟨⟨(R u65 Z430 65),(R (R Z5173 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1723,Z5763,Z1723,Z1723⟩,⟨(R (R Z2877 u117 117) u127 127),Z6920,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4644⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R Z5327 u90 90) u93 93),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1957,(R Z6024 u68 68),Z1957,Z1957⟩,⟨(R u126 Z3302 126),(R Z7254 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4887⟩,⟨⟨Z1082,Z5467,Z1082,Z1082⟩,⟨(R u108 Z2282 108),Z6366,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3615,(R Z7745 u28 28),Z3615,Z3615⟩,Z4984⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z5102 u20 20) u84 84) u93 93),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5653,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2620,(R Z6759 u68 68),Z2620,Z2620⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z484,(R Z5197 u90 90),Z484,Z484⟩,⟨Z1757,Z5817,Z1757,Z1757⟩,⟨(R u121 Z2954 121),Z7048,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4745⟩,⟨⟨Z811,(R (R Z5362 u90 90) u127 127),Z811,Z811⟩,⟨(R u56 Z2044 56),(R Z6132 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3341,(R (R Z7297 u28 28) u80 80),Z3341,Z3341⟩,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u71 Z1161 71),(R Z5510 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2342 u110 110),Z6440,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3689,Z7810,Z3689,Z3689⟩,Z5006⟩⟩,⟨⟨⟨Z290,(R (R (R Z5123 u20 20) u84 84) u117 117),Z290,Z290⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5694 u117 117),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u56 Z2672 56),(R Z6804 u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z548,(R Z5233 u93 93),Z548,Z548⟩,⟨Z1822,Z5855,Z1822,Z1822⟩,⟨(R u57 Z3020 57),(R Z7080 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4766 u20 20) u84 84)⟩,⟨⟨Z882,(R Z5398 u90 90),Z882,Z882⟩,⟨(R u121 Z2117 121),(R Z6206 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3489,(R (R Z7448 u28 28) u80 80),Z3489,Z3489⟩,(R Z4942 u90 90)⟩,⟨⟨(R (R Z1233 u84 84) u120 120),(R Z5540 u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2404,Z6526,Z2404,Z2404⟩,Z3806,(R Z5038 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5067 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1370,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1370,Z1370⟩,⟨(R u57 Z2518 57),Z6626,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3882⟩,⟨⟨(R u71 Z370 71),(R (R Z5150 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1663 1),(R Z5734 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2816 126),(R Z6872 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4486⟩,⟨⟨Z657,Z5296,Z657,Z657⟩,⟨Z1919,(R (R Z5992 u28 28) u68 68),Z1919,Z1919⟩,⟨(R u126 Z3197 126),(R Z7208 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4828⟩,⟨⟨Z1032,Z5444,Z1032,Z1032⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z6312 u28 28) u80 80),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3570,Z7641,Z3570,Z3570⟩,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1393,Z5612,Z1393,Z1393⟩,⟨Z2592,(R (R Z6716 u68 68) u80 80),Z2592,Z2592⟩,Z4064⟩,⟨⟨Z446,(R (R Z5178 u20 20) u84 84),Z446,Z446⟩,⟨Z1734,Z5768,Z1734,Z1734⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6934 u80 80),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,Z4668⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R (R Z5335 u90 90) u93 93),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R Z1971 u110 110),(R Z6062 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3317,Z7267,Z3317,Z3317⟩,(R Z4899 u117 117)⟩,⟨⟨Z1108,Z5481,Z1108,Z1108⟩,⟨(R u108 Z2287 108),Z6394,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3632,(R (R Z7752 u28 28) u99 99),Z3632,Z3632⟩,Z4989⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u126 Z1546 126),(R Z5659 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2643,(R Z6771 u68 68),Z2643,Z2643⟩,(R (R Z4146 u20 20) u84 84)⟩,⟨⟨(R Z490 u90 90),(R (R Z5207 u90 90) u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1761,(R Z5822 u127 127),Z1761,Z1761⟩,⟨(R u121 Z2958 121),Z7056,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4752 u20 20) u84 84) u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5368 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2067,Z6162,Z2067,Z2067⟩,⟨Z3355,(R Z7359 u28 28),Z3355,Z3355⟩,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u71 Z1169 71),(R Z5519 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6452,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3759,(R Z7832 u99 99),Z3759,Z3759⟩,Z5013⟩⟩,⟨⟨⟨Z294,(R (R Z5128 u20 20) u84 84),Z294,Z294⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5700,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2680,(R (R Z6839 u28 28) u68 68),Z2680,Z2680⟩,Z4224⟩,⟨⟨Z575,Z5247,Z575,Z575⟩,⟨Z1830,(R (R Z5865 u117 117) u127 127),Z1830,Z1830⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7131 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4785 u90 90) u93 93)⟩,⟨⟨Z909,(R (R Z5408 u90 90) u117 117),Z909,Z909⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6226,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3501,(R (R Z7454 u80 80) u99 99),Z3501,Z3501⟩,(R Z4950 u90 90)⟩,⟨⟨(R u57 Z1242 57),(R Z5545 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2438 107),(R (R Z6542 u28 28) u99 99),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3829,(R Z5046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1375,Z5593,Z1375,Z1375⟩,⟨(R u121 Z2547 121),(R Z6644 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R u1 Z395 1),(R (R Z5155 u20 20) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2827 56),Z6884,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z4564⟩,⟨⟨(R u46 Z670 46),(R Z5306 u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1923 u117 117),(R Z6000 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3203 126),(R Z7220 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4843⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5453 u127 127),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6328 u80 80),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3579,(R Z7671 u99 99),Z3579,Z3579⟩,(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5090 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1443 u90 90),Z5625,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2605,(R (R Z6741 u68 68) u99 99),Z2605,Z2605⟩,Z4084⟩,⟨⟨Z459,(R (R (R Z5183 u20 20) u84 84) u117 117),Z459,Z459⟩,⟨Z1743,(R Z5775 u117 117),Z1743,Z1743⟩,⟨(R u57 Z2941 57),Z6980,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4733 u20 20) u84 84)⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z5345 u90 90),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u71 Z2007 71),Z6094,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3323,(R Z7275 u99 99),Z3323,Z3323⟩,(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨Z1121,(R Z5490 u117 117),Z1121,Z1121⟩,⟨(R u46 Z2300 46),(R Z6412 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3644,(R Z7768 u28 28),Z3644,Z3644⟩,Z4994⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z247,Z247⟩,⟨Z1557,Z5666,Z1557,Z1557⟩,⟨(R Z2660 u99 99),(R (R (R Z6783 u28 28) u68 68) u80 80),(R Z2660 u99 99),(R Z2660 u99 99)⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R u15 Z499 15),Z5216,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1768,Z5841,Z1768,Z1768⟩,⟨(R u121 Z2962 121),(R Z7070 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4756 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5375 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2079 u120 120),(R Z6176 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3375,(R Z7409 u80 80),Z3375,Z3375⟩,Z4927⟩,⟨⟨(R u71 Z1175 71),(R Z5527 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6486,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3776,Z5019⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5133 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1637,Z5709,Z1637,Z1637⟩,⟨(R Z2713 u120 120),(R (R Z6845 u28 28) u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4284 u90 90)⟩,⟨⟨(R (R Z593 u68 68) u80 80),Z5263,(R (R Z593 u68 68) u80 80),(R (R Z593 u68 68) u80 80)⟩,⟨(R Z1844 u44 44),(R Z5958 u68 68),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7149,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4797 u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5420 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u46 Z2141 46),Z6248,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3521,(R Z7466 u80 80),Z3521,Z3521⟩,Z4954⟩,⟨⟨(R u121 Z1277 121),(R Z5559 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2458 46),(R Z6552 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3854,(R Z5052 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5570 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2486 108),Z6582,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3862⟩,⟨⟨(R u71 Z326 71),(R (R Z5140 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1653 u80 80),(R Z5716 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2732,(R Z6851 u68 68),Z2732,Z2732⟩,Z4344⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5273 u117 117),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1871,(R (R Z5972 u68 68) u80 80),Z1871,Z1871⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7170,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4812 u127 127)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z5427 u93 93) u117 117),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u108 Z2177 108),Z6272,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3547,(R Z7512 u28 28),Z3547,Z3547⟩,Z4960⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1384,Z5603,Z1384,Z1384⟩,⟨(R (R Z2581 u54 54) u58 58),Z6666,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z4018⟩,⟨⟨(R u65 Z421 65),(R (R Z5170 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1713,(R (R Z5749 u117 117) u127 127),Z1713,Z1713⟩,⟨(R (R Z2874 u117 117) u120 120),Z6901,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4624⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5319 u90 90),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1951,(R Z6010 u68 68),Z1951,Z1951⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7249 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4867 u127 127)⟩,⟨⟨Z1076,(R Z5463 u127 127),Z1076,Z1076⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6350,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3596,(R Z7740 u28 28),Z3596,Z3596⟩,Z4980⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5097 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1461,(R Z5637 u127 127),Z1461,Z1461⟩,⟨Z2612,(R (R Z6754 u28 28) u68 68),Z2612,Z2612⟩,(R Z4120 u127 127)⟩,⟨⟨Z477,(R (R (R Z5192 u20 20) u84 84) u127 127),Z477,Z477⟩,⟨Z1754,(R Z5784 u117 117),Z1754,Z1754⟩,⟨(R u121 Z2951 121),(R Z7043 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4741⟩,⟨⟨Z774,(R Z5356 u90 90),Z774,Z774⟩,⟨(R u71 Z2023 71),Z6118,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,Z7290,Z3335,Z3335⟩,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨Z1127,(R Z5502 u127 127),Z1127,Z1127⟩,⟨Z2334,Z6428,Z2334,Z2334⟩,⟨Z3656,(R Z7800 u99 99),Z3656,Z3656⟩,Z5002⟩⟩,⟨⟨⟨Z287,(R (R Z5117 u20 20) u84 84),Z287,Z287⟩,⟨(R (R Z1600 u79 79) u93 93),Z5691,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u56 Z2667 56),(R (R Z6790 u68 68) u80 80),(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩,⟨⟨(R Z540 u79 79),(R Z5228 u93 93),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1818,(R (R Z5849 u117 117) u127 127),Z1818,Z1818⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7076 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4762 u20 20) u84 84)⟩,⟨⟨Z859,(R Z5395 u90 90),Z859,Z859⟩,⟨(R Z2105 u43 43),Z6198,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3437,(R (R Z7437 u80 80) u99 99),Z3437,Z3437⟩,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨Z1222,(R Z5535 u93 93),Z1222,Z1222⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6512,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3801,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5063 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1364 u28 28),(R (R Z5577 u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2509 57),(R Z6602 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3875⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5146 u20 20) u84 84),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1657 u80 80),(R Z5728 u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6861 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4392 u93 93)⟩,⟨⟨Z653,(R Z5288 u117 117),Z653,Z653⟩,⟨Z1899,(R Z5986 u68 68),Z1899,Z1899⟩,⟨Z3119,(R (R Z7195 u80 80) u99 99),Z3119,Z3119⟩,(R Z4820 u93 93)⟩,⟨⟨(R Z966 u84 84),(R Z5439 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6300 u80 80),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3566,(R Z7594 u28 28),Z3566,Z3566⟩,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1390,Z5609,Z1390,Z1390⟩,⟨Z2587,Z6702,Z2587,Z2587⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1724,(R Z5764 u117 117),Z1724,Z1724⟩,⟨(R u56 Z2885 56),(R Z6922 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4648 u127 127)⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R (R Z5330 u90 90) u93 93),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1962,(R Z6026 u68 68),Z1962,Z1962⟩,⟨(R u126 Z3303 126),(R Z7255 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4888 u127 127)⟩,⟨⟨Z1088,(R Z5469 u117 117),Z1088,Z1088⟩,⟨(R u108 Z2283 108),Z6370,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3616,(R Z7746 u28 28),Z3616,Z3616⟩,Z4985⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R (R (R Z5103 u20 20) u84 84) u93 93),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5655,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2623,(R Z6761 u68 68),Z2623,Z2623⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z487 u90 90),(R Z5201 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1758,Z5818,Z1758,Z1758⟩,⟨(R u121 Z2955 121),Z7050,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4749⟩,⟨⟨(R u1 Z814 1),(R Z5365 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u56 Z2047 56),Z6138,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3351,(R Z7298 u80 80),Z3351,Z3351⟩,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u71 Z1163 71),(R Z5511 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2344 u110 110),Z6442,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3703,Z7817,Z3703,Z3703⟩,(R Z5008 u117 117)⟩⟩,⟨⟨⟨Z291,(R (R Z5125 u20 20) u84 84),Z291,Z291⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5696,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2674,(R Z6813 u68 68),Z2674,Z2674⟩,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨Z551,(R (R Z5234 u93 93) u127 127),Z551,Z551⟩,⟨Z1824,(R Z5856 u127 127),Z1824,Z1824⟩,⟨(R u57 Z3022 57),Z7092,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4767 u20 20) u84 84) u127 127)⟩,⟨⟨Z884,(R Z5401 u90 90),Z884,Z884⟩,⟨(R u121 Z2119 121),Z6212,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3491,(R (R Z7450 u28 28) u80 80),Z3491,Z3491⟩,(R Z4944 u90 90)⟩,⟨⟨(R (R Z1234 u84 84) u120 120),(R (R Z5541 u93 93) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2428 107),Z6532,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3823,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5068 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1372,(R (R Z5586 u93 93) u127 127),Z1372,Z1372⟩,⟨(R u121 Z2535 121),(R Z6632 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3883⟩,⟨⟨Z387,(R (R Z5151 u20 20) u84 84),Z387,Z387⟩,⟨(R u1 Z1668 1),Z5736,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2818 126),(R Z6875 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4524⟩,⟨⟨(R u46 Z659 46),(R Z5297 u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1920 u117 117),(R Z5994 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3199 126),Z7210,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4831⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5447,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6314 u80 80),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3572,(R Z7646 u28 28),Z3572,Z3572⟩,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1426,(R Z5613 u117 117),Z1426,Z1426⟩,⟨Z2596,(R Z6731 u68 68),Z2596,Z2596⟩,(R Z4068 u93 93)⟩,⟨⟨Z452,(R (R (R Z5179 u20 20) u84 84) u117 117),Z452,Z452⟩,⟨Z1735,(R Z5770 u117 117),Z1735,Z1735⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z6937 u80 80),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,(R Z4716 u117 117)⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R Z1974 u110 110),Z6068,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3318,Z7269,Z3318,Z3318⟩,(R (R Z4900 u117 117) u127 127)⟩,⟨⟨Z1114,Z5482,Z1114,Z1114⟩,⟨(R u108 Z2294 108),Z6398,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3633,(R (R Z7753 u28 28) u99 99),Z3633,Z3633⟩,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1553,Z5661,Z1553,Z1553⟩,⟨Z2646,(R (R Z6779 u68 68) u80 80),Z2646,Z2646⟩,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R Z491 u90 90),Z5211,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1762,(R Z5828 u117 117),Z1762,Z1762⟩,⟨(R u121 Z2959 121),(R Z7058 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4753 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5371 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2071,Z6164,Z2071,Z2071⟩,⟨Z3357,Z7367,Z3357,Z3357⟩,(R (R (R Z4920 u20 20) u84 84) u127 127)⟩,⟨⟨(R u71 Z1171 71),(R Z5521 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6456 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3760,Z7848,Z3760,Z3760⟩,Z5014⟩⟩,⟨⟨⟨Z295,(R (R Z5130 u20 20) u84 84),Z295,Z295⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5701 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2683 56),(R (R Z6840 u28 28) u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z4248⟩,⟨⟨(R u108 Z576 108),Z5252,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1831,(R Z5868 u127 127),Z1831,Z1831⟩,⟨(R u121 Z3048 121),(R Z7132 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4789 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5411 u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z6232,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3505,(R (R Z7461 u80 80) u99 99),Z3505,Z3505⟩,(R (R Z4951 u90 90) u127 127)⟩,⟨⟨(R u57 Z1245 57),(R (R Z5547 u93 93) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z6544 u28 28) u99 99),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3830,(R Z5047 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1377,Z5596,Z1377,Z1377⟩,⟨(R u121 Z2548 121),(R Z6646 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z3986 u90 90)⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1695 65),(R Z5742 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2830 56),(R Z6886 u80 80),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z4570⟩,⟨⟨Z683,(R Z5308 u117 117),Z683,Z683⟩,⟨Z1924,(R (R Z6002 u68 68) u99 99),Z1924,Z1924⟩,⟨(R u126 Z3204 126),Z7222,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4860⟩,⟨⟨(R Z1072 u117 117),Z5454,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6338 u80 80),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3589,(R Z7695 u28 28),Z3589,Z3589⟩,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5091 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5632,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2607,(R Z6743 u68 68),Z2607,Z2607⟩,Z4092⟩,⟨⟨Z462,(R (R Z5185 u20 20) u84 84),Z462,Z462⟩,⟨Z1744,Z5777,Z1744,Z1744⟩,⟨(R u57 Z2946 57),Z6990,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4735 u90 90)⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z5346 u90 90),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R u71 Z2012 71),Z6102,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3325,(R Z7276 u99 99),Z3325,Z3325⟩,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z1123,Z5492,Z1123,Z1123⟩,⟨(R u46 Z2302 46),Z6416,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3645,(R Z7769 u99 99),Z3645,Z3645⟩,Z4995⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R (R Z5113 u20 20) u84 84) u93 93),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1560,Z5670,Z1560,Z1560⟩,⟨Z2661,(R (R Z6785 u68 68) u80 80),Z2661,Z2661⟩,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R Z5218 u117 117),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),(R Z5842 u127 127),(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R u121 Z2963 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4757 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5376 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2080 u120 120),Z6184,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3378,(R (R Z7413 u28 28) u80 80),Z3378,Z3378⟩,Z4929⟩,⟨⟨Z1182,(R (R Z5528 u93 93) u117 117),Z1182,Z1182⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6500,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3778,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1639,Z5710,Z1639,Z1639⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6846 u28 28) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4294 u90 90)⟩,⟨⟨Z599,Z5266,Z599,Z599⟩,⟨(R u108 Z1855 108),(R Z5962 u68 68),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z3071,(R Z7153 u99 99),Z3071,Z3071⟩,(R (R Z4798 u90 90) u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5421 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u46 Z2154 46),Z6252,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3524,(R (R Z7469 u80 80) u99 99),Z3524,Z3524⟩,Z4955⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R (R Z5562 u93 93) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2463,(R Z6558 u28 28),Z2463,Z2463⟩,Z3858,(R (R Z5053 u117 117) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22678 ok22678)
