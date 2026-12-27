import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 936857586492899398) (lf 57349)) (node (lf 26940786663433) (lf 1035927976698888232) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 8043699256020504772672) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 666609713886167052) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 1008900880973791243) (lf 1155211) (lf 1155211)) (node (lf 3691405347) (lf 8412535047308448284716) (lf 3691405347) (lf 3691405347)) (node (lf 9003002017000365523092) (lf 9371981933915436531796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544365527102) (lf 999880487445118996) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161240211) (lf 954873081225707592) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 15301640244) (lf 1581121) (lf 1581121)) (node (lf 123710025195679) (lf 91267317563430) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 108857557303318) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 8412535036313332006936) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 9371864823832450269238) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219142) (lf 90162369658888) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178833) (lf 7674701308757696561188) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335429) (lf 83571943833624) (lf 936856480538820676) (lf 1335429)) (node (lf 26941055131661) (lf 1026926274868150312) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 9371954901322555981888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958565) (lf 6272586616372495335436) (lf 958565) (lf 958565))) (node (node (lf 139275) (lf 125353386082356) (lf 139275) (lf 139275)) (node (lf 11437512780695877238806) (lf 8043645201829859950636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 16441851912) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105537) (lf 891794094777827348) (lf 2105537) (lf 2105537))) (node (node (lf 84022336846697872777953286) (lf 1026937272333533268) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624713411) (lf 1144024264971190324) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 1103512763743715396) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162411) (lf 747687700647411744) (lf 3162411) (lf 3162411))) (node (node (lf 2885984291) (lf 9150485864056349065240) (lf 2885984291) (lf 2885984291)) (node (lf 14027399367) (lf 116561118134336) (lf 14027399367) (lf 14027399367)) (node (lf 16711999689) (lf 90165859352584) (lf 16711999689) (lf 16711999689)) (node (lf 3490139) (lf 909828290939273254) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 94567060045864) (lf 4630585349) (lf 4630585349)) (node (lf 103365704188044) (lf 1035944469373550632) (lf 103365704188044) (lf 103365704188044)) (node (lf 8265082710607389065360) (lf 9371954905720602493000) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114783975) (lf 7010510422517748121612) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433739) (lf 12886007872) (lf 1433739) (lf 1433739)) (node (lf 136902151184567) (lf 8043735273822407524396) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410684874907) (lf 1103472078591655956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 936830092259754004) (lf 3227913) (lf 3227913))) (node (node (lf 10330573015638421454868) (lf 1117018060974129252) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 55531042021381) (lf 1035947767908483124) (lf 55531042021381) (lf 55531042021381)) (node (lf 140752589668560) (lf 891789696731021320) (lf 140752589668560) (lf 140752589668560)) (node (lf 3506485) (lf 104465953177632) (lf 3506485) (lf 3506485))) (node (node (lf 55528357437477) (lf 9371972893730832941080) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 119860458373196) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 5905973256) (lf 7315693613) (lf 7315693613)) (node (lf 3539301) (lf 909820588183650346) (lf 3539301) (lf 3539301)))) (node (node (node (lf 188423) (lf 126450682626055) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 11543150636) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 9150593979034708475980) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007725) (lf 7305793435686459179020) (lf 1007725) (lf 1007725))) (node (node (lf 5435957257) (lf 15301959780) (lf 5435957257) (lf 5435957257)) (node (lf 11732417495893667069982) (lf 9371981911925203976236) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305045) (lf 16442392608) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 101166210138134) (lf 3178773) (lf 3178773))) (node (node (lf 10403094669) (lf 7379472332187444281368) (lf 10403094669) (lf 10403094669)) (node (lf 7822338331541218279556) (lf 126456051843126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930162520133) (lf 84664140349448) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342661) (lf 114355115524128) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 100059182432296) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 125359358771296) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718439) (lf 107758045659144) (lf 17114718439) (lf 17114718439)) (node (lf 3539315) (lf 1071965570347876400) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548869) (lf 3408255) (lf 114361558040656) (lf 548869)) (node (lf 1333091880732508168) (lf 13690830888) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14966989007) (lf 9150503900445091135552) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 7305577262904345001996) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 1116987274648551468) (lf 1155085) (lf 1155085)) (node (lf 100067571941522) (lf 109962706092076) (lf 100067571941522) (lf 100067571941522)) (node (lf 135254830104774) (lf 9371954915616207143002) (lf 135254830104774) (lf 135254830104774)) (node (lf 1153061708850118878) (lf 936830091722489876) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 46732801155093) (lf 1008916274136809483) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926222913568) (lf 900825483422728244) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862815) (lf 134703328297008) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195173) (lf 130849266401302) (lf 3195173) (lf 3195173))) (node (node (lf 6375596055) (lf 116558433779736) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 9150539923744552026166) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007335) (lf 107756703186952) (lf 15504007335) (lf 15504007335)) (node (lf 3342673) (lf 891802892078989348) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597575) (lf 864774700399067160) (lf 8191291226307494019142) (lf 1597575)) (node (lf 11068262641749675245580) (lf 954873077803057192) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396644407632368042000) (lf 8043699260418551283784) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007269) (lf 7453178237092054122508) (lf 2007269) (lf 2007269))) (node (node (lf 253963) (lf 139647037456436) (lf 253963) (lf 253963)) (node (lf 105015777091751) (lf 9150449846254446313516) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210304249880) (lf 134701314785288) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195139) (lf 7674701299961603538964) (lf 3195139) (lf 3195139))) (node (node (lf 10256632915856606773254) (lf 1117009264881107028) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161600707) (lf 1026932871938015284) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 1103512763877933126) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391789) (lf 909817289648668704) (lf 3391789) (lf 3391789))) (node (node (lf 11208532131) (lf 8412634115505134338072) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 126456722931776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040009) (lf 855775192826560520) (lf 2040009) (lf 2040009)) (node (lf 3342687) (lf 1071957877524906022) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483200005) (lf 100059182333963) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 1026940568519524392) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 9372062992111659581512) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 828755799320117260) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695879) (lf 13690830855) (lf 1695879) (lf 1695879)) (node (lf 136352328261814) (lf 9150539918246993887276) (lf 136352328261814) (lf 136352328261814)) (node (lf 990912328639266970) (lf 1103496267847827476) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178765) (lf 891797393312530454) (lf 3178765) (lf 3178765))) (node (node (lf 1253524) (lf 774702701744554008) (lf 1253524) (lf 1253524)) (node (lf 117111747289283) (lf 1144037459110920244) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806339) (lf 693635708220506120) (lf 6778806339) (lf 6778806339)) (node (lf 3424567) (lf 12348751904) (lf 3424567) (lf 3424567))) (node (node (lf 55528894275589) (lf 819749693805658152) (lf 55528894275589) (lf 55528894275589)) (node (lf 59928820162629) (lf 139651667968076) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291503) (lf 108863999754248) (lf 69826438291503) (lf 69826438291503)) (node (lf 3457383) (lf 108863999754288) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 94567060111404) (lf 1630343) (lf 1630343)) (node (lf 35737416605737) (lf 954857684640104492) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972254741) (lf 9371981929517390020684) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105589) (lf 8191264172823892541452) (lf 2105589) (lf 2105589))) (node (node (lf 14026940557) (lf 16643981319) (lf 14026940557) (lf 14026940557)) (node (lf 106115691372703) (lf 918834384642424884) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810645) (lf 101166076616740) (lf 1810645) (lf 1810645)) (node (lf 3211543) (lf 108856349163542) (lf 3211543) (lf 3211543))) (node (node (lf 12684796045) (lf 8264916047727113371672) (lf 12684796045) (lf 12684796045)) (node (lf 8412670172896167501956) (lf 8043645207327418089526) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134604253569890156580) (lf 3221405704) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260743) (lf 7231871364596804927524) (lf 3260743) (lf 3260743))) (node (node (lf 88858040197222780681601030) (lf 116553870114856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990906280989769868) (lf 126459138850916) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1958097) (lf 108857557303304) (lf 1958097) (lf 1958097)) (node (lf 3424633) (lf 882809992917844030) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548875) (lf 3539327) (lf 882809986475393086) (lf 548875)) (node (lf 1342097980676988938) (lf 15301640232) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 16040714443) (lf 9150539929242110165056) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 8191020978444014092300) (lf 2023635) (lf 2023635))) (node (node (lf 9887797121270329483274) (lf 425995) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11363716796102272647188) (lf 123156845821996) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16510599366) (lf 9371972933313251541088) (lf 16510599366) (lf 16510599366)) (node (lf 17249067257) (lf 738671708655091732) (lf 17249067257) (lf 17249067257))) (node (node (lf 10268876947) (lf 1144024265575612488) (lf 10268876947) (lf 10268876947)) (node (lf 140750441922748) (lf 1026926274868150324) (lf 140750441922748) (lf 140750441922748)) (node (lf 140202699612367) (lf 16442392624) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227943) (lf 828753601236353050) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 126454038577176) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 8412724203990356328502) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 122052099178504) (lf 15503777959) (lf 15503777959)) (node (lf 3473749) (lf 1071946878650351652) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335443) (lf 981868290710913048) (lf 999913472794493008) (lf 1335443)) (node (lf 103915460059301) (lf 954875276826345512) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206735) (lf 8412670170690432434248) (lf 15101206735) (lf 15101206735)) (node (lf 8121147495) (lf 747674506507845644) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 12214951990) (lf 647215) (lf 647215)) (node (lf 135802505322663) (lf 8265042159511796252716) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961242) (lf 134703462531080) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 882786896731209748) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 1026940568519524363) (lf 48929945346069) (lf 48929945346069)) (node (lf 1613893) (lf 981901273039798324) (lf 1613893) (lf 1613893)) (node (lf 12986944728738332016672) (lf 666609712007053320) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178801) (lf 101166210138144) (lf 3178801) (lf 3178801))) (node (node (lf 11476983971) (lf 8412670144302153367576) (lf 11476983971) (lf 11476983971)) (node (lf 13893214411) (lf 116561655005256) (lf 13893214411) (lf 13893214411)) (node (lf 16040681643) (lf 936839987327189000) (lf 16040681643) (lf 16040681643)) (node (lf 3490145) (lf 7305793449980110340134) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 1138728) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 1035951066443415592) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 9150539935839179931724) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161204) (lf 8781415867995595816972) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7600842271574581133446) (lf 14227767307) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136352328261784) (lf 8486484153190006341676) (lf 136352328261784) (lf 136352328261784)) (node (lf 6241869901) (lf 134703328296982) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 108856349032470) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 918817891967893528) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 1144050653250650164) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789635) (lf 81367081844744) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 104459510726688) (lf 3309887) (lf 3309887))) (node (node (lf 125905692565667) (lf 918828887084204072) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939109294114947084) (lf 126458065109076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538181550126) (lf 130854232637448) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3244399) (lf 130854232637488) (lf 3244399) (lf 3244399)))) (node (node (node (lf 79791760533807327459983364) (lf 11543863340) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 91880723694654925561987088) (lf 1035922479140732972) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974708232082422267924) (lf 8486484175180238897236) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007229) (lf 8781650055176219508748) (lf 2007229) (lf 2007229))) (node (node (lf 1812111379) (lf 17046757502) (lf 1812111379) (lf 1812111379)) (node (lf 140200551833775) (lf 1116992771199516724) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701915) (lf 1103496268921569316) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 12348751894) (lf 3326231) (lf 3326231))) (node (node (lf 120958896783508) (lf 9371720692151699734552) (lf 120958896783508) (lf 120958896783508)) (node (lf 12027628456416746422278) (lf 8265042165009354391606) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789605) (lf 114354578178056) (lf 15369789605) (lf 15369789605)) (node (lf 3457353) (lf 101166076002340) (lf 3457353) (lf 3457353))) (node (node (lf 127005875298467) (lf 126450682724392) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 139653412798566) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 130849266401288) (lf 1007735) (lf 1007735)) (node (lf 3539321) (lf 104465953390654) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726475) (lf 7674737355146901635140) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 918839882200645672) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 9150566950839874437184) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 909804095509020684) (lf 1728691) (lf 1728691))) (node (node (lf 11610988677) (lf 112159246352436) (lf 11610988677) (lf 11610988677)) (node (lf 34638307581975) (lf 139649520484396) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 9371981942711529554020) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105593) (lf 7674593213570546450452) (lf 2105593) (lf 2105593))) (node (node (lf 14295441557) (lf 1026932874555457612) (lf 14295441557) (lf 14295441557)) (node (lf 5033730115) (lf 981894675969933364) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161129118) (lf 1103490773510832196) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3408169) (lf 101165404913690) (lf 3408169) (lf 3408169))) (node (node (lf 10625756950164884619280) (lf 8412580072309605793816) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12101460473106039095304) (lf 9371972910223507357750) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16711999717) (lf 101166075904008) (lf 16711999717) (lf 16711999717)) (node (lf 3277145) (lf 91265371078694) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1089541) (lf 1026904284635267083) (lf 1089541) (lf 1089541)) (node (lf 103365704237220) (lf 1117004865827602472) (lf 103365704237220) (lf 103365704237220)) (node (lf 14027432081) (lf 9150566955237920948296) (lf 14027432081) (lf 14027432081)) (node (lf 7986798647) (lf 6125057699778824273932) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 1008906381149601846) (lf 1302673) (lf 1302673)) (node (lf 1107986675685277862) (lf 8265060173910305767468) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733373595) (lf 134706147213320) (lf 121510733373595) (lf 121510733373595)) (node (lf 3547567) (lf 891794095985967124) (lf 3547567) (lf 3547567))) (node (node (lf 18143619751945) (lf 1035951068658057312) (lf 18143619751945) (lf 18143619751945)) (node (lf 55530505183301) (lf 1117009263874179124) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214564942032) (lf 747674506507681800) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375413) (lf 891806189405683744) (lf 3375413) (lf 3375413))) (node (node (lf 15235113123) (lf 8412724187497681911832) (lf 15235113123) (lf 15235113123)) (node (lf 14698537163) (lf 126457259802696) (lf 14698537163) (lf 14698537163)) (node (lf 15973564586) (lf 882798990016725000) (lf 15973564586) (lf 15973564586)) (node (lf 3391845) (lf 909818390100131878) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 116557292929064) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 1117018059967332392) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 8486484170782192386124) (lf 14698569923) (lf 14698569923)) (node (lf 17249018041) (lf 891813890684928012) (lf 17249018041) (lf 17249018041))) (node (node (lf 3288473613) (lf 15033491552) (lf 3288473613) (lf 3288473613)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 16442392598) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 90163174998038) (lf 3244303) (lf 3244303))) (node (node (lf 14698143899) (lf 1116976278524985368) (lf 14698143899) (lf 14698143899)) (node (lf 117111747289221) (lf 116560447045686) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 909808493555515400) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 107758045659168) (lf 3440961) (lf 3440961))) (node (node (lf 1026915284114751620) (lf 1026915279751708712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301387) (lf 125358956118106) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958063) (lf 104459510726664) (lf 1958063) (lf 1958063)) (node (lf 3482023) (lf 891820483057057840) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106507) (lf 954857684640038923) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 7379517379178834346028) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 9150593983432754987092) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438225983) (lf 101165002047508) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403094675) (lf 954868683179196480) (lf 10403094675) (lf 10403094675)) (node (lf 1144019871287656606) (lf 13690830900) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12913288357932668928030) (lf 1103489671985922086) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195163) (lf 104459510726678) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 1008889885857579032) (lf 1302559) (lf 1302559)) (node (lf 13490512067) (lf 7822338321638029361206) (lf 13490512067) (lf 13490512067)) (node (lf 61029808365639) (lf 84664543035400) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293515) (lf 90165859450916) (lf 3293515) (lf 3293515))) (node (node (lf 1035927981531652230) (lf 918834384642424872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 8265042170506912530496) (lf 5302214727) (lf 5302214727)) (node (lf 1007715) (lf 666609712812425228) (lf 1007715) (lf 1007715)) (node (lf 3391869) (lf 936856486981271620) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 108863999901766) (lf 90117)) (node (lf 26940786647049) (lf 1144014369366392872) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 8265060184905422045248) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 828743704692031500) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 1008900883859898412) (lf 1269899) (lf 1269899)) (node (lf 3691405331) (lf 8486322023603420708908) (lf 3691405331) (lf 3691405331)) (node (lf 1098999269653250196) (lf 9372062998708729348180) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310388959) (lf 7674539170375017906196) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 945853788618653843) (lf 954873077803057163) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 35738356162593) (lf 15435874356) (lf 35738356162593) (lf 35738356162593)) (node (lf 17114603743) (lf 134701315194918) (lf 17114603743) (lf 17114603743)) (node (lf 3244321) (lf 999907975236206614) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 105563317338136) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 8265096208204882935862) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219110) (lf 91262015504392) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211601) (lf 7305793448880598712356) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597573) (lf 819738704125280280) (lf 999906875724726340) (lf 1597573)) (node (lf 24741897609229) (lf 1035933474257109032) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396576851988690042896) (lf 9371972915721065496640) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958549) (lf 828747003226963980) (lf 958549) (lf 958549))) (node (node (lf 139271) (lf 125351036878859) (lf 139271) (lf 139271)) (node (lf 11437512784544503480342) (lf 8265006130714777223212) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287234073) (lf 134700509380616) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248821441) (lf 936830091722620948) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256524826167014998022) (lf 1026937269984591883) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14161584323) (lf 954875276826345524) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 1103492972668338246) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 90163174998048) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 9371846792941266337816) (lf 2886000675) (lf 2886000675)) (node (lf 14027399365) (lf 119859653066816) (lf 14027399365) (lf 14027399365)) (node (lf 2040037) (lf 1071946878649925640) (lf 2040037) (lf 2040037)) (node (lf 3244383) (lf 936849888703545382) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1409392645) (lf 9060122664) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 1117009263874179112) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 9150611991234194735176) (lf 1728595) (lf 1728595)) (node (lf 2089207) (lf 7305658327697637818380) (lf 2089207) (lf 2089207))) (node (node (lf 1695883) (lf 12885426187) (lf 1695883) (lf 1695883)) (node (lf 136901614297241) (lf 8265096202707324796972) (lf 136901614297241) (lf 136901614297241)) (node (lf 999920078253867210) (lf 1103473178103300116) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260681) (lf 8191291198819703324692) (lf 3260681) (lf 3260681))) (node (node (lf 10330573015638421454856) (lf 1144039658134208523) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 97926090784102505085681668) (lf 1026943867054456884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589652176) (lf 76971719622664) (lf 140752589652176) (lf 140752589652176)) (node (lf 3522869) (lf 107764488110112) (lf 3522869) (lf 3522869))) (node (node (lf 55528894308389) (lf 9371981900930087698456) (lf 55528894308389) (lf 55528894308389)) (node (lf 59928820162635) (lf 123158993305676) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315497005) (lf 130849266073608) (lf 7315497005) (lf 7315497005)) (node (lf 3359079) (lf 93464394334250) (lf 3359079) (lf 3359079)))) (node (node (node (lf 319495) (lf 126452897726504) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 864785690750517292) (lf 16040583343) (lf 16040583343)) (node (lf 51132995624981) (lf 9371954907919625748556) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007709) (lf 882782498684698636) (lf 1007709) (lf 1007709))) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (node (lf 96114251527134608588390430) (lf 9372062976718496792620) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305037) (lf 1103473179177041956) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 891803990382395414) (lf 3195157) (lf 3195157))) (node (node (lf 12684845205) (lf 7527046284777389129752) (lf 12684845205) (lf 12684845205)) (node (lf 8412634141899923931268) (lf 136351656640566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930162274341) (lf 2147663880) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162439) (lf 130849266401312) (lf 3162439) (lf 3162439))) (node (node (lf 56628003282983) (lf 426024) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724033677) (lf 126458870415456) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 1071964470836232200) (lf 16040911023) (lf 16040911023)) (node (lf 3252619) (lf 111056580591664) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286727) (lf 3441023) (lf 122058139484248) (lf 286727)) (node (lf 1333091880732491784) (lf 14227767336) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040730831) (lf 9371864829330008408128) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 7453151215494289850380) (lf 2007251) (lf 2007251))) (node (node (lf 9887652990688889487364) (lf 1144008871808172043) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 29140480991253) (lf 112161729380396) (lf 29140480991253) (lf 29140480991253)) (node (lf 14899888326) (lf 9150621008329054142554) (lf 14899888326) (lf 14899888326)) (node (lf 1153061708850118846) (lf 81369766297620) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 46732801122309) (lf 1026930675263766600) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691421881) (lf 918839882200645684) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967070927) (lf 134703462531120) (lf 14967070927) (lf 14967070927)) (node (lf 3227941) (lf 738675003700281370) (lf 3227941) (lf 3227941))) (node (node (lf 6375858207) (lf 119856968712216) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 9371900852629469298742) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 108856349032456) (lf 16040911047) (lf 16040911047)) (node (lf 3375445) (lf 936838888352776228) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204363) (lf 900803497418096664) (lf 999907975236354118) (lf 1204363)) (node (lf 11068532859376786292772) (lf 1026930672914726952) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085573325) (lf 8265060189303468556360) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007253) (lf 693631314334793740) (lf 2007253) (lf 2007253))) (node (node (lf 385035) (lf 139647305891892) (lf 385035) (lf 385035)) (node (lf 135802505339063) (lf 7527172396562072010796) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 16442064904) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 7305793440084505690132) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 1144030862645379156) (lf 1253401) (lf 1253401)) (node (lf 15235342531) (lf 1035940071326974004) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600517712) (lf 134703731114058) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440941) (lf 90165859352608) (lf 3440941) (lf 3440941))) (node (node (lf 11476967587) (lf 8486421091800106762264) (lf 11476967587) (lf 11476967587)) (node (lf 12175202411205714526218) (lf 136352327729216) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136354878750920) (lf 882796790993436680) (lf 136354878750920) (lf 136354878750920)) (node (lf 3375457) (lf 7231979452087373643814) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630683653) (lf 100064886702120) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 1035947767908483112) (lf 7449485359) (lf 7449485359)) (node (lf 1745107) (lf 8043735291414593568844) (lf 1745107) (lf 1745107)) (node (lf 2023607) (lf 7010528436916257636364) (lf 2023607) (lf 2023607))) (node (node (lf 1433759) (lf 13691314252) (lf 1433759) (lf 1433759)) (node (lf 1116998273120780440) (lf 9371900847131911159852) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1810525) (lf 134700107235348) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 90162369658902) (lf 3195149) (lf 3195149))) (node (node (lf 12349284500) (lf 83566373699608) (lf 12349284500) (lf 12349284500)) (node (lf 125907840311491) (lf 1117018059967332404) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024067) (lf 81366008102920) (lf 6913024067) (lf 6913024067)) (node (lf 3473719) (lf 122058139484192) (lf 3473719) (lf 3473719))) (node (node (lf 88253503491431971867082756) (lf 11543085096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 119860995244116) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648386740300070958) (lf 114361557975048) (lf 1648386740300070958) (lf 1648386740300070958)) (node (lf 3506535) (lf 111063023042608) (lf 3506535) (lf 3506535)))) (node (node (node (lf 40134926016521) (lf 94561490010123) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055115281) (lf 981879282806980652) (lf 26941055115281) (lf 26941055115281)) (node (lf 51132995510293) (lf 9372062994310682837068) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105565) (lf 8781559983183671934988) (lf 2105565) (lf 2105565))) (node (node (lf 13959831692) (lf 16644104312) (lf 13959831692) (lf 13959831692)) (node (lf 140200686117047) (lf 954863182198259764) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810637) (lf 1103489671851704356) (lf 1810637) (lf 1810637)) (node (lf 3227927) (lf 5905973270) (lf 3227927) (lf 3227927))) (node (node (lf 14832279693) (lf 8412490000317058220056) (lf 14832279693) (lf 14832279693)) (node (lf 1630279) (lf 8412580088802280210486) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 12348211208) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293511) (lf 7305658340891777351716) (lf 3293511) (lf 3293511))) (node (node (lf 88859811084653856798556166) (lf 119852807651368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990904631520952460) (lf 136354743648356) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248936145) (lf 111056580591624) (lf 17248936145) (lf 17248936145)) (node (lf 3449251) (lf 891817192172601406) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 83571943604235) (lf 891817185730150462) (lf 286739)) (node (lf 1342097980609806346) (lf 15435874344) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14966972615) (lf 9371900858127027437632) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 8781316788803793485836) (lf 2023603) (lf 2023603))) (node (node (lf 11611021453) (lf 1138740) (lf 11611021453) (lf 11611021453)) (node (lf 1387172460461588500) (lf 125355869110316) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 135254830104774) (lf 9150621011627589025888) (lf 135254830104774) (lf 135254830104774)) (node (lf 2105599) (lf 828753600833699860) (lf 2105599) (lf 2105599))) (node (node (lf 117108257235091) (lf 1144024264971190283) (lf 117108257235091) (lf 117108257235091)) (node (lf 140750441906360) (lf 1035933474257109044) (lf 140750441906360) (lf 140750441906360)) (node (lf 140202699612319) (lf 134704134553680) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260711) (lf 7453250302382673575962) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293657) (lf 136349643374616) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166948361) (lf 9150593966940080570422) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143297191) (lf 130849265942536) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 828755801064947750) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 1008889888475185176) (lf 1071971067906162768) (lf 1597587)) (node (lf 95119232770189) (lf 981896874993221672) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432137) (lf 9150539933640156676168) (lf 14027432137) (lf 14027432137)) (node (lf 8121147447) (lf 765688905285763084) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 900819990092513334) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 855785096552530086) (lf 9150485875051465343020) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 104576584825608357357895706) (lf 134703730999304) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 8781532965983954173972) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 1144034160575987723) (lf 18143619768329) (lf 18143619768329)) (node (lf 46734143692867) (lf 1008922871206674484) (lf 46734143692867) (lf 46734143692867)) (node (lf 12986944727638820388896) (lf 76967290437640) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211569) (lf 891803990382395424) (lf 3211569) (lf 3211569))) (node (node (lf 12013854883) (lf 9150539907251877609496) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 119860189937736) (lf 13758980291) (lf 13758980291)) (node (lf 15235375275) (lf 91265370996744) (lf 15235375275) (lf 15235375275)) (node (lf 3514795) (lf 882796792335859750) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 105562176487464) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 1117015860944044072) (lf 4228243495) (lf 4228243495)) (node (lf 1794259) (lf 9371900864724097204300) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583256) (lf 891789696731316236) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187857) (lf 14228217940) (lf 1187857) (lf 1187857)) (node (lf 12953559213) (lf 9150566939844758159404) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 134703462531094) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 114354578259990) (lf 3326221) (lf 3326221))) (node (node (lf 1270031589404983306) (lf 981868287690604568) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 125908377215173) (lf 105565330604086) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 101165002031112) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 999903577189629984) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 954857684640038952) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939107644646129676) (lf 136353669906516) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958119) (lf 882809985133166600) (lf 1958119) (lf 1958119)) (node (lf 3285391) (lf 891817184522125360) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605864921497911300) (lf 900814492534374444) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215841098488869093392) (lf 1116987273641361452) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726246480931749908) (lf 9150566961834990714964) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1810621) (lf 81366008119316) (lf 1810621) (lf 1810621))) (node (node (lf 5570207763) (lf 17046683659) (lf 5570207763) (lf 5570207763)) (node (lf 140200551833759) (lf 1144014369366392884) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701903) (lf 134701180977188) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408153) (lf 122058139484182) (lf 3408153) (lf 3408153))) (node (node (lf 120958896783500) (lf 10200973336) (lf 120958896783500) (lf 120958896783500)) (node (lf 98531217785703672605851654) (lf 8412616117599299239990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 5905760264) (lf 15369543845) (lf 15369543845)) (node (lf 3490121) (lf 882795691481890852) (lf 3490121) (lf 3490121))) (node (node (lf 819750800901554310) (lf 136347495333928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 139654620758136) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 1071978764487606280) (lf 974947) (lf 974947)) (node (lf 3187075) (lf 999903583229689918) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 136348502523915) (lf 891820484265033796) (lf 1106053)) (node (lf 783720904639398026) (lf 954868679756480552) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750412361) (lf 8412724209487914467392) (lf 53331750412361) (lf 53331750412361)) (node (lf 1108019663920054450) (lf 76971719704588) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 13758472325) (lf 116557292929076) (lf 13758472325) (lf 13758472325)) (node (lf 11437260579116744491030) (lf 7379562415175108132908) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426865737) (lf 16442679304) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018081) (lf 747678907909849108) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108257235077) (lf 981901276059746388) (lf 117108257235077) (lf 117108257235077)) (node (lf 5033746499) (lf 1008916274136809524) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 1103492972534120516) (lf 1843297) (lf 1843297)) (node (lf 3424553) (lf 909828290133966874) (lf 3424553) (lf 3424553))) (node (node (lf 87046201075363972919787536) (lf 7527172385566955733016) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12101460473106039078920) (lf 9371981917422762115126) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15504023753) (lf 882795691481792520) (lf 15504023753) (lf 15504023753)) (node (lf 3359067) (lf 855785095410728998) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 1035911486239457304) (lf 872488965) (lf 872488965)) (node (lf 95119165653132) (lf 1144026463994478632) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101206729) (lf 9371927884122838220872) (lf 15101206729) (lf 15101206729)) (node (lf 17114800375) (lf 738667310608580620) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433745) (lf 1026920779659116598) (lf 1433745) (lf 1433745)) (node (lf 1107989974287311014) (lf 8412634126500250615852) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610245066955) (lf 1103463281961631756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 8191246162823429537812) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233365) (lf 1117015861950873696) (lf 48930482233365) (lf 48930482233365)) (node (lf 55531042054213) (lf 1144030862041055284) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709958095056) (lf 76969035268104) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391797) (lf 12348424224) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 8486511163792654336024) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 136352864600136) (lf 14698504387) (lf 14698504387)) (node (lf 15168258218) (lf 12348424200) (lf 15168258218) (lf 15168258218)) (node (lf 3424613) (lf 936839987864404006) (lf 3424613) (lf 3424613)))) (node (node (node (lf 882795696851353733) (lf 119855827861544) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12819226795) (lf 1144039658134208552) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 9150566957436944203852) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315284664) (lf 101164465717260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5435957261) (lf 15033524320) (lf 5435957261) (lf 5435957261)) (node (lf 69823350956087) (lf 9371954890327439704108) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853205) (lf 1103472078994309146) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 101166075904022) (lf 3260687) (lf 3260687))) (node (node (lf 14698111123) (lf 774702702281457688) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311429) (lf 119858981978166) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859779) (lf 936830091722391560) (lf 1859779) (lf 1859779)) (node (lf 3522881) (lf 909835981346619424) (lf 3522881) (lf 3522881))) (node (node (lf 125355399856260) (lf 1035922479140667432) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082829) (lf 126458467762266) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 999903577189629960) (lf 17114718439) (lf 17114718439)) (node (lf 3359091) (lf 107758045659184) (lf 3359091) (lf 3359091)))) (node (node (node (lf 221195) (lf 954857688331354156) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 7527091331768779194412) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 9371954912317672259668) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14093884496544902529118) (lf 891794094777614356) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013707411) (lf 1026926274868150283) (lf 12013707411) (lf 12013707411)) (node (lf 1144019871287591070) (lf 14227767348) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101321435) (lf 1103490771497566246) (lf 15101321435) (lf 15101321435)) (node (lf 3244315) (lf 891820483057057814) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 1026904284635496472) (lf 2214846491) (lf 2214846491)) (node (lf 15503794375) (lf 8412634131997808754742) (lf 15503794375) (lf 15503794375)) (node (lf 61029808365607) (lf 101165404733448) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342667) (lf 855785095276511268) (lf 3342667) (lf 3342667))) (node (node (lf 8486322024707295297670) (lf 954863182198259752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 8412616123096857378880) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 6051198665889813790732) (lf 1007699) (lf 1007699)) (node (lf 3416479) (lf 107764488273988) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 1071965575314260038) (lf 155653)) (node (lf 1333091880732508196) (lf 12885426216) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14027448523) (lf 8412634137495366893632) (lf 14027448523) (lf 14027448523)) (node (lf 111830139851395718072385586) (lf 7010429357724455305228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1400971) (lf 1026915279751708683) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 9371765739143089799212) (lf 12282388643) (lf 12282388643)) (node (lf 14967005383) (lf 8412724223781565628506) (lf 14967005383) (lf 14967005383)) (node (lf 140204310388927) (lf 101165002129428) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1220629) (lf 981894678989979720) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 16643981364) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321375) (lf 91267720216614) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 111056580591638) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 109961363914776) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 8412670160794827784246) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400238163494748198) (lf 3221487624) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244369) (lf 882795692824231972) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204359) (lf 10200743947) (lf 1071964470836396100) (lf 1204359)) (node (lf 26941055082509) (lf 1116998268757737512) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502292496) (lf 9372062987713613070400) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958517) (lf 7010456379322219577356) (lf 958517) (lf 958517))) (node (node (lf 385041) (lf 126452897726516) (lf 385041) (lf 385041)) (node (lf 105015777091763) (lf 8412580083304722071596) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769369) (lf 16441933832) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162371) (lf 891813891221798932) (lf 3162371) (lf 3162371))) (node (node (lf 10256632912558071889926) (lf 1035944471588290644) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 15235326147) (lf 981896874993221684) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 1103496271203270726) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 101166075904032) (lf 3309867) (lf 3309867))) (node (node (lf 3422871587) (lf 7822338305145354944536) (lf 3422871587) (lf 3422871587)) (node (lf 114362699792580) (lf 123158187999296) (lf 114362699792580) (lf 114362699792580)) (node (lf 1876169) (lf 91262686642184) (lf 1876169) (lf 1876169)) (node (lf 3277151) (lf 101166210547750) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483134469) (lf 3489988619) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 1144030862041055272) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 9371972920119112007752) (lf 6107603027) (lf 6107603027)) (node (lf 17114783927) (lf 7453232280287582666764) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302663) (lf 13422878792) (lf 1302663) (lf 1302663)) (node (lf 136902151184537) (lf 8412670155297269645356) (lf 136902151184537) (lf 136902151184537)) (node (lf 999920078253867162) (lf 134700106907668) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293449) (lf 8781587009179482718228) (lf 3293449) (lf 3293449))) (node (node (lf 10330573015638421438472) (lf 1117019160485757030) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 117111478853827) (lf 1035951066443415604) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 1071933684510195720) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 108863999754272) (lf 3359031) (lf 3359031))) (node (node (lf 55528088969221) (lf 9372062965723380514840) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535388921869) (lf 125358016593996) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 104465953177608) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 891806190613872682) (lf 3408231) (lf 3408231)))) (node (node (node (lf 581639) (lf 136348502523944) (lf 581639) (lf 581639)) (node (lf 35737416622125) (lf 900814488306352172) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 9150611993433217990732) (lf 46734814781461) (lf 46734814781461)) (node (lf 893021) (lf 7453376395475658784780) (lf 893021) (lf 893021))) (node (node (lf 5436088337) (lf 15435874315) (lf 5436088337) (lf 5436088337)) (node (lf 11732696719070564040734) (lf 12214255668) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843421) (lf 134701180649508) (lf 1843421) (lf 1843421)) (node (lf 3227925) (lf 91265370996758) (lf 3227925) (lf 3227925))) (node (node (lf 12684845197) (lf 7822194189957278826520) (lf 12684845197) (lf 12684845197)) (node (lf 8412670170696942895236) (lf 139650191573046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604257418382426180) (lf 90162369576968) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211591) (lf 747687701318516772) (lf 3211591) (lf 3211591))) (node (node (lf 56628540153895) (lf 105557411659816) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301325) (lf 136354475212896) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718415) (lf 909835981346619400) (lf 17114718415) (lf 17114718415)) (node (lf 3375481) (lf 122052099637296) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 3473791) (lf 130854232637528) (lf 155659)) (node (lf 1400875) (lf 14630469672) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 8265096213702441074752) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 7674512144379207122956) (lf 2007219) (lf 2007219))) (node (node (lf 9887797105876965343236) (lf 1144008872681259052) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1387172460461703204) (lf 116559775957036) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16510599378) (lf 9372063002007264231514) (lf 16510599378) (lf 16510599378)) (node (lf 1153061708849987774) (lf 999880487445200916) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10182981044251920580612) (lf 1035937874518523976) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1153027620231151800) (lf 954868679756480564) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114587355) (lf 134703730999344) (lf 17114587355) (lf 17114587355)) (node (lf 3162407) (lf 765696601867157530) (lf 3162407) (lf 3162407))) (node (node (lf 12819095707) (lf 123155503644696) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 8265123229802647207990) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 114354578259976) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 8191291207615796346916) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 918817895927611416) (lf 1071965570348023878) (lf 1335435)) (node (lf 11068532857727317475340) (lf 1117002666804314152) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448525) (lf 9150503904843137646664) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 8191048000041778364428) (lf 2023543) (lf 2023543))) (node (node (lf 647179) (lf 12214919222) (lf 647179) (lf 647179)) (node (lf 135802102669479) (lf 7822320301741961707564) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 16443179016) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 7453367392674450538516) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 1144030862041055243) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161633475) (lf 1117004865827602484) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600517664) (lf 134704133767248) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457325) (lf 999889283538255904) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 9150503878454858579992) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 139650862661696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878283) (lf 891803990382395400) (lf 16040878283) (lf 16040878283)) (node (lf 3408225) (lf 7305766428382346068006) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 1105960) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 1117012562409111592) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 8265096220299510841420) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 7453250294686092181516) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 13690830859) (lf 1695903) (lf 1695903)) (node (lf 136351858475160) (lf 8265123224305089069100) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510321755) (lf 134701180551190) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 3221487638) (lf 3244301) (lf 3244301))) (node (node (lf 1507481) (lf 10200875032) (lf 1507481) (lf 1507481)) (node (lf 125908377182403) (lf 1144039658134208564) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024035) (lf 738671705165299720) (lf 6913024035) (lf 6913024035)) (node (lf 3522871) (lf 909831583300042784) (lf 3522871) (lf 3522871))) (node (node (lf 88255274378863047984037892) (lf 864785690750451752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947140) (lf 123159530176596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1648378493358686254) (lf 12348751880) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3539303) (lf 12348751920) (lf 3539303) (lf 3539303)))) (node (node (node (lf 40134926082057) (lf 819749699509993516) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416605713) (lf 1008900880973856812) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632900) (lf 8265123246295321624660) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105533) (lf 999876089399148556) (lf 2105533) (lf 2105533))) (node (node (lf 1204243) (lf 16643981323) (lf 1204243) (lf 1204243)) (node (lf 140200686117039) (lf 1026920777309929524) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826911) (lf 1103490771363348516) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 107764488110102) (lf 3277079) (lf 3277079))) (node (node (lf 103364428988556) (lf 8486276976612030644248) (lf 103364428988556) (lf 103364428988556)) (node (lf 56629748359235) (lf 9371810780636921724982) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134604257418382180388) (lf 107756703105032) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3342663) (lf 747687704002871332) (lf 3342663) (lf 3342663))) (node (node (lf 88859811120685952419553286) (lf 123151745187880) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 990906280989720716) (lf 139653278580836) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2105553) (lf 114355115524104) (lf 2105553) (lf 2105553)) (node (lf 3473785) (lf 909831590682116158) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548883) (lf 9060024331) (lf 936853182003937342) (lf 548883)) (node (lf 11745468587) (lf 16643981352) (lf 11745468587) (lf 11745468587)) (node (lf 16040714439) (lf 8265123235300205346880) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 765688905285681164) (lf 1859795) (lf 1859795))) (node (node (lf 13758505101) (lf 105557411659787) (lf 13758505101) (lf 13758505101)) (node (lf 1499191) (lf 126455380754476) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 9371981940512506298464) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067233) (lf 7231871355800711905300) (lf 17249067233) (lf 17249067233))) (node (node (lf 14295408787) (lf 981896874993221639) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 918844280247222324) (lf 1597507) (lf 1597507)) (node (lf 17114587343) (lf 16443179096) (lf 17114587343) (lf 17114587343)) (node (lf 3309863) (lf 7674611231267590848538) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293649) (lf 139648178307096) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933703852041) (lf 9371954895824997842998) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870067985174806694) (lf 747687700647411720) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 101166210220070) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597603) (lf 1026904284635267079) (lf 1597603) (lf 1597603)) (node (lf 103915460059277) (lf 1008918473160097832) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206733) (lf 9371900862525073948744) (lf 15101206733) (lf 15101206733)) (node (lf 8523800679) (lf 891789696731185164) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 954863185621057590) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 9371846803936382615596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584816600607743361050) (lf 134704133701640) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3449251) (lf 7453376399873705295892) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233367) (lf 1026943869403299936) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042021443) (lf 1026937269984591924) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212113) (lf 76967961526280) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244337) (lf 936839987327189024) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 9371900836136794882072) (lf 15235080355) (lf 15235080355)) (node (lf 14698520779) (lf 123158724870216) (lf 14698520779) (lf 14698520779)) (node (lf 15973761226) (lf 999890383049900040) (lf 15973761226) (lf 15973761226)) (node (lf 3539297) (lf 7674737338654227218470) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074183301) (lf 109960223064104) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 1144037459110920232) (lf 7449468967) (lf 7449468967)) (node (lf 1728707) (lf 8265123241897275113548) (lf 1728707) (lf 1728707)) (node (lf 206716307144792) (lf 76971719917580) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1140957193) (lf 14630469643) (lf 1140957193) (lf 1140957193)) (node (lf 1581245) (lf 8412724198492798189612) (lf 1581245) (lf 1581245)) (node (lf 6510321741) (lf 134703730999318) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 5905842198) (lf 3162383) (lf 3162383))) (node (node (lf 10404368998033136959498) (lf 1008889885857480728) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111478853765) (lf 109963377180726) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892579) (lf 882786895388639240) (lf 1892579) (lf 1892579)) (node (lf 3375425) (lf 891820483057057824) (lf 3375425) (lf 3375425))) (node (node (lf 94569074278532) (lf 981879282806915112) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344827939109294114897932) (lf 139652204838996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2089199) (lf 891817184522125320) (lf 2089199) (lf 2089199)) (node (lf 3309935) (lf 936853181466918960) (lf 3309935) (lf 3309935)))) (node (node (node (lf 79791760605869320014209030) (lf 900814488306286603) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11215908654132681342992) (lf 1144008871808237612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400518164) (lf 9371927890719907987540) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753864720572) (lf 738671705165316116) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1812127763) (lf 17046790270) (lf 1812127763) (lf 1812127763)) (node (lf 864796144030826654) (lf 12885426228) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701855) (lf 134701314867238) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490073) (lf 891817184522125334) (lf 3490073) (lf 3490073))) (node (node (lf 990895282450497676) (lf 900803493190074392) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12027736546106405347334) (lf 9150485880549023481910) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1099004218327990436) (lf 122052099096584) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162443) (lf 891802890870849572) (lf 3162443) (lf 3162443))) (node (node (lf 1035923583015338118) (lf 139646432870440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 7527172407557188288576) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 666609712141336588) (lf 974931) (lf 974931)) (node (lf 3219847) (lf 891820490707484740) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 83571943735320) (lf 8191246189211708604484) (lf 1138821)) (node (lf 1417261) (lf 981890277923356712) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 8486511185782886891584) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 693631310576697356) (lf 2007157) (lf 2007157))) (node (node (lf 13758734477) (lf 119855827861556) (lf 13758734477) (lf 13758734477)) (node (lf 11437512784544503578662) (lf 7527136367765052981292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48933972287513) (lf 134703328747588) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249018049) (lf 7231889370199221420052) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295408773) (lf 981901273039798283) (lf 14295408773) (lf 14295408773)) (node (lf 5570617411) (lf 1035937872303685684) (lf 5570617411) (lf 5570617411)) (node (lf 53332690051161) (lf 1103496271069052996) (lf 53332690051161) (lf 53332690051161)) (node (lf 3457321) (lf 101165405241370) (lf 3457321) (lf 3457321))) (node (node (lf 1335331) (lf 8265042148516679974936) (lf 1335331) (lf 1335331)) (node (lf 114912455614661) (lf 109964048269376) (lf 114912455614661) (lf 114912455614661)) (node (lf 2040039) (lf 891802890870751240) (lf 2040039) (lf 2040039)) (node (lf 3391835) (lf 882806693175001126) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 1116976279532273688) (lf 1409359877) (lf 1409359877)) (node (lf 103365704237196) (lf 981901273039798312) (lf 103365704237196) (lf 103365704237196)) (node (lf 14027399313) (lf 8412724213885960978504) (lf 14027399313) (lf 14027399313)) (node (lf 2040055) (lf 747674507178983436) (lf 2040055) (lf 2040055))) (node (node (lf 1695889) (lf 1035927978913873974) (lf 1695889) (lf 1695889)) (node (lf 1107989974220161190) (lf 9150503889449974857772) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245066907) (lf 134699570364428) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 8781541973183208931348) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 1144037459715145824) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530236715013) (lf 1008926169741606964) (lf 55530236715013) (lf 55530236715013)) (node (lf 140752589668572) (lf 101164465094664) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424565) (lf 108856349163552) (lf 3424565) (lf 3424565))) (node (node (lf 55528894275619) (lf 9150593950447406153752) (lf 55528894275619) (lf 55528894275619)) (node (lf 8043708269824413548682) (lf 139651399532616) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857051963562) (lf 107756703318024) (lf 130857051963562) (lf 130857051963562)) (node (lf 3457381) (lf 999890383050309670) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1105927) (lf 123154362794024) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 1144050653250650152) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 9371927886321861476428) (lf 1744981) (lf 1744981)) (node (lf 1040507) (lf 7305766414088694906892) (lf 1040507) (lf 1040507))) (node (node (lf 2214731785) (lf 15301640199) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956079) (lf 9150611975841031946284) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832853197) (lf 1103492969715548186) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 90165859352598) (lf 3293455) (lf 3293455))) (node (node (lf 120407194820755) (lf 94568200896536) (lf 120407194820755) (lf 120407194820755)) (node (lf 125908377182341) (lf 123157516910646) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859747) (lf 81369766199304) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 936857579513495584) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284114751620) (lf 1116987273641295912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 136354072559706) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718415) (lf 891820483057057800) (lf 17114718415) (lf 17114718415)) (node (lf 3391859) (lf 936857579513495600) (lf 3391859) (lf 3391859)))) (node (node (node (lf 352267) (lf 981879282806915079) (lf 352267) (lf 352267)) (node (lf 3557187619) (lf 7822239236948668891180) (lf 3557187619) (lf 3557187619)) (node (lf 1098999269653364884) (lf 9150611997831264501844) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14093884496544902529086) (lf 936830091722407956) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161191059) (lf 918844280247222279) (lf 14161191059) (lf 14161191059)) (node (lf 9371810785588483047582) (lf 14630469684) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025195727) (lf 1103492970520854566) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 107758045659158) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 1143997876691959832) (lf 2214846487) (lf 2214846487)) (node (lf 15503777987) (lf 8486421108292781178934) (lf 15503777987) (lf 15503777987)) (node (lf 65428391780423) (lf 84668301131784) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391821) (lf 101166076330020) (lf 3391821) (lf 3391821))) (node (node (lf 26940786663461) (lf 981884780365135912) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 9150485886046581620800) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 6124985642184786214924) (lf 1007667) (lf 1007667)) (node (lf 3441021) (lf 999906881764573252) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 111063023157322) (lf 286725)) (node (lf 1333088032240467976) (lf 13422362664) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14027448519) (lf 8486421113790339317824) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 7231790286609372577804) (lf 2023669) (lf 2023669))) (node (node (lf 1663115) (lf 1026915282369413164) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 105564659515436) (lf 12282388627) (lf 12282388627)) (node (lf 16577716423) (lf 9150593986731289870426) (lf 16577716423) (lf 16577716423)) (node (lf 140203773386943) (lf 891794094777696276) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46732801122323) (lf 1008916276754251848) (lf 46732801122323) (lf 46732801122323)) (node (lf 175926223028256) (lf 17046683700) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862863) (lf 1103492970789290026) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326241) (lf 114355115524118) (lf 3326241) (lf 3326241))) (node (node (lf 4228112407) (lf 112160387203096) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 8486457137089800208438) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007367) (lf 12348293128) (lf 15504007367) (lf 15504007367)) (node (lf 3260753) (lf 7674737337554715590692) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335431) (lf 10201686040) (lf 936857580050448454) (lf 1335431)) (node (lf 59926672416805) (lf 918844280247222312) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502259728) (lf 7822338331533634011208) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040053) (lf 7305604284502109274124) (lf 2040053) (lf 2040053))) (node (node (lf 647185) (lf 136348502523956) (lf 647185) (lf 647185)) (node (lf 101717107957927) (lf 8486367059599694495788) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426767385) (lf 134701180551176) (lf 66526426767385) (lf 66526426767385)) (node (lf 3187075) (lf 101165002588180) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856673923078) (lf 1035944471856726100) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 13624729795) (lf 1008918473160097844) (lf 13624729795) (lf 13624729795)) (node (lf 53332555800609) (lf 134703462678598) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326251) (lf 891802890870751264) (lf 3326251) (lf 3326251))) (node (node (lf 6644097059) (lf 8265060162915189489688) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 125357211287616) (lf 1663051) (lf 1663051)) (node (lf 16711983305) (lf 101166210138120) (lf 16711983305) (lf 16711983305)) (node (lf 3318163) (lf 999900283486847014) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 100064618266664) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 1008926169741606952) (lf 3288719399) (lf 3288719399)) (node (lf 5704933443) (lf 9371981927318366765128) (lf 5704933443) (lf 5704933443)) (node (lf 2023655) (lf 8191102043237306908684) (lf 2023655) (lf 2023655))) (node (node (lf 1433735) (lf 13422362635) (lf 1433735) (lf 1433735)) (node (lf 105565532897432) (lf 8486457131592242069548) (lf 105565532897432) (lf 105565532897432)) (node (lf 999920078253801626) (lf 1103489670777962516) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326217) (lf 999880487445659668) (lf 3326217) (lf 3326217))) (node (node (lf 12349284500) (lf 1144050653854679160) (lf 12349284500) (lf 12349284500)) (node (lf 125907571876035) (lf 1117015860944044084) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 81365337014280) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 111063023042592) (lf 3408183) (lf 3408183))) (node (node (lf 55528894341157) (lf 94561490010152) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 136353133035596) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 107764488110088) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424615) (lf 107764488110128) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1368199) (lf 139646432772107) (lf 1368199) (lf 1368199)) (node (lf 35737416622121) (lf 918828887084269612) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133264076821) (lf 9371972922318135263308) (lf 51133264076821) (lf 51133264076821)) (node (lf 1711434936395595868) (lf 8191246158425383026700) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5436219409) (lf 15436177510) (lf 5436219409) (lf 5436219409)) (node (lf 106115691372719) (lf 900819985864507444) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832804045) (lf 134702523777060) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 12348424214) (lf 3162391) (lf 3162391))) (node (node (lf 14832328845) (lf 8043555118842196099096) (lf 14832328845) (lf 14832328845)) (node (lf 8412670172895966150788) (lf 7822284278442500816950) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134604257418382426148) (lf 91262015422472) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227975) (lf 828753601907441700) (lf 3227975) (lf 3227975))) (node (node (lf 56628540203047) (lf 112155286732840) (lf 56628540203047) (lf 56628540203047)) (node (lf 990906280989769924) (lf 139653010145376) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2105583) (lf 936857579513495560) (lf 2105583) (lf 2105583)) (node (lf 3408249) (lf 130849266401328) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286731) (lf 3506559) (lf 7305793463174249873470) (lf 286731)) (node (lf 10994466657705893576714) (lf 15033172008) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972619) (lf 8486457142587358347328) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 666609716570521612) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 100064618266676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387172460461703188) (lf 119858310889516) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16510501062) (lf 9150612004428334268512) (lf 16510501062) (lf 16510501062)) (node (lf 1153061708313116862) (lf 7674584206371291693076) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10182981059645284720658) (lf 1117002667811340360) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1153027620231151800) (lf 981890277923356724) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14967070879) (lf 134704133701680) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 909811792090497050) (lf 3211559) (lf 3211559))) (node (node (lf 14966579355) (lf 125354526933016) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852101) (lf 9150566945342316298294) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 5905842184) (lf 16577781959) (lf 16577781959)) (node (lf 3424597) (lf 999889283538681892) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 954846692946640920) (lf 999910174259609674) (lf 1597579)) (node (lf 11068532859376786243596) (lf 1144024264971190312) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448521) (lf 8043735289215570313288) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 8781343810401557757964) (lf 8523817079) (lf 8523817079))) (node (node (lf 647199) (lf 12214255627) (lf 647199) (lf 647199)) (node (lf 105015642841255) (lf 8043681230626878980140) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961290) (lf 134703328296968) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293443) (lf 7674728321559367811092) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 1026940570868416602) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 1144026463994478644) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600452128) (lf 134706147213400) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522861) (lf 91262686642208) (lf 3522861) (lf 3522861))) (node (node (lf 15235063971) (lf 9371864807339775852568) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 112163608428616) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040878251) (lf 909818389160312840) (lf 16040878251) (lf 16040878251)) (node (lf 3440993) (lf 855775194571587622) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 327691) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 1026943867054456872) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 8412670172889455689804) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 765688908372852748) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695919) (lf 14228185172) (lf 1695919) (lf 1695919)) (node (lf 1116998273120780440) (lf 8412697176895033917484) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6241869909) (lf 16442064918) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 12348293142) (lf 3260685) (lf 3260685))) (node (node (lf 12349284500) (lf 900803493189976088) (lf 12349284500) (lf 12349284500)) (node (lf 117111747322053) (lf 1144040757645852724) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876195) (lf 747678904554258440) (lf 1876195) (lf 1876195)) (node (lf 3244351) (lf 936853181466918944) (lf 3244351) (lf 3244351))) (node (node (lf 88255274414891845003001860) (lf 900814488306286632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827885064449117683724) (lf 125358553464916) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1648386740299874350) (lf 122058139484168) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3162479) (lf 122058139484208) (lf 3162479) (lf 3162479)))) (node (node (node (lf 79790579942186610048679940) (lf 11543085067) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416572945) (lf 1026915279751774252) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632852) (lf 8412697198885266473044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007261) (lf 1071933684510818316) (lf 2007261) (lf 2007261))) (node (node (lf 1543675923) (lf 16644137080) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117023) (lf 1035927976698888244) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690034767) (lf 1103492970386636836) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293463) (lf 108863999754262) (lf 3293463) (lf 3293463))) (node (node (lf 120956615032972) (lf 9150359763266782461976) (lf 120956615032972) (lf 120956615032972)) (node (lf 56630151028807) (lf 7527172402059630149686) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789637) (lf 108856348950536) (lf 15369789637) (lf 15369789637)) (node (lf 3408201) (lf 765702102512386084) (lf 3408201) (lf 3408201))) (node (node (lf 88859811120685952352403462) (lf 125351036878888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 136354877866086) (lf 1695823) (lf 1695823)) (node (lf 17181819088) (lf 122052099637256) (lf 17181819088) (lf 17181819088)) (node (lf 3506553) (lf 936853188446388286) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548899) (lf 112159246352395) (lf 8191291221909447508030) (lf 548899)) (node (lf 11611234467) (lf 17046683688) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 8486484164185122619456) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 891789696731103244) (lf 1859763) (lf 1859763))) (node (node (lf 112711552868493) (lf 109960223064116) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 136350985551916) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 9372063005305799114848) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249067201) (lf 7305658332095684329492) (lf 17249067201) (lf 17249067201))) (node (node (lf 10268876933) (lf 981896874993221643) (lf 10268876933) (lf 10268876933)) (node (lf 4765294659) (lf 954873077803057204) (lf 4765294659) (lf 4765294659)) (node (lf 17114587295) (lf 1103492972131467326) (lf 17114587295) (lf 17114587295)) (node (lf 3326247) (lf 8191120065332397817882) (lf 3326247) (lf 3326247))) (node (node (lf 10625612834976808763408) (lf 8265006119719660945432) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12101460473106039095364) (lf 8486529194683838267446) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1892581) (lf 90163174998024) (lf 1892581) (lf 1892581)) (node (lf 3178841) (lf 891803990382477350) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7158066364012550996100) (lf 1026904286984699928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 1026932871938015272) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556881) (lf 8265123239698251857992) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800631) (lf 1071933684510359564) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 981884783385329718) (lf 1187975) (lf 1187975)) (node (lf 1107989974287311026) (lf 7822338316140471222316) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 104576584825607806998102042) (lf 16442392584) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3514795) (lf 7674737328758622568468) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 1026943867054456843) (lf 48929945346057) (lf 48929945346057)) (node (lf 46734412161093) (lf 1035944469373550644) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490641) (lf 738667307118723080) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 91265370996768) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 8412697165899917639704) (lf 12013887651) (lf 12013887651)) (node (lf 13893198019) (lf 125357748158536) (lf 13893198019) (lf 13893198019)) (node (lf 15973761194) (lf 1071947978161569800) (lf 15973761194) (lf 15973761194)) (node (lf 3375461) (lf 891803991590617126) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 112159246352424) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 1035953265466703912) (lf 7449600047) (lf 7449600047)) (node (lf 1728659) (lf 8412697194487219961932) (lf 1728659) (lf 1728659)) (node (lf 16712130745) (lf 882806691430170636) (lf 16712130745) (lf 16712130745))) (node (node (lf 2214731789) (lf 14630871130) (lf 2214731789) (lf 2214731789)) (node (lf 1548461) (lf 8486511174787770613804) (lf 1548461) (lf 1548461)) (node (lf 6241820749) (lf 134704133701654) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 122052099178518) (lf 3211535) (lf 3211535))) (node (node (lf 10671579283) (lf 1026904284635398168) (lf 10671579283) (lf 10671579283)) (node (lf 125908377247941) (lf 112162400469046) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 891794094777597960) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 936856480001851424) (lf 3408193) (lf 3408193))) (node (node (lf 125355869642914) (lf 1008900880973791272) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082885) (lf 123159932829786) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958095) (lf 936853181466918920) (lf 1958095) (lf 1958095)) (node (lf 3342703) (lf 104459510726704) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1138699) (lf 918828891312324652) (lf 1138699) (lf 1138699)) (node (lf 11215908654132681310224) (lf 100067101294636) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 117112149942421) (lf 8412724220483030745172) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 747678904554274836) (lf 2089087) (lf 2089087))) (node (node (lf 5570224147) (lf 900825487650652224) (lf 5570224147) (lf 5570224147)) (node (lf 1144019871287656622) (lf 13422362676) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12913153249393756454942) (lf 134702523793446) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162395) (lf 936853181466918934) (lf 3162395) (lf 3162395))) (node (node (lf 120958896734348) (lf 954846689523826712) (lf 120958896734348) (lf 120958896734348)) (node (lf 12027736546106338197510) (lf 9371846809433940754486) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 130849265860616) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 936838887815643172) (lf 3195211) (lf 3195211))) (node (node (lf 1035927981061849222) (lf 12214255656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 7822320312737077985344) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 5682263784414951669772) (lf 974899) (lf 974899)) (node (lf 3375485) (lf 909834889216999492) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204357) (lf 774702707851493400) (lf 909834882774548548) (lf 1204357)) (node (lf 26941055131685) (lf 1008911876090232872) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 9150593972437638709312) (lf 53331750363153) (lf 53331750363153)) (node (lf 991349) (lf 6125012663782550487052) (lf 991349) (lf 991349))) (node (node (lf 7527046280383705464964) (lf 123154362794036) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578646) (lf 7822284272944942678060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865689) (lf 134700106678280) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105569) (lf 882786895388868628) (lf 2105569) (lf 2105569))) (node (node (lf 954846693886673028) (lf 1008922873824018516) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13356277955) (lf 1117002666804314164) (lf 13356277955) (lf 13356277955)) (node (lf 53332690051105) (lf 134703328460868) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522857) (lf 7453340374375221149722) (lf 3522857) (lf 3522857))) (node (node (lf 2617548835) (lf 8412616101106624823320) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 112163071557696) (lf 13490512069) (lf 13490512069)) (node (lf 1892553) (lf 936838887815544840) (lf 1892553) (lf 1892553)) (node (lf 3440987) (lf 891813892429758502) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 1143997877296545816) (lf 2483101701) (lf 2483101701)) (node (lf 846771849111306380) (lf 1026937269984591912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206673) (lf 9150593976835685220424) (lf 15101206673) (lf 15101206673)) (node (lf 16712130743) (lf 828753600296828940) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 1116992772206690358) (lf 1302667) (lf 1302667)) (node (lf 106115288719513) (lf 9371864818334892130348) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245001371) (lf 134700106694676) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 7674755343157132083220) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233353) (lf 1035953267681312868) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042086981) (lf 1026940568519524404) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942032) (lf 882782497342062600) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473717) (lf 5905973280) (lf 3473717) (lf 3473717))) (node (node (lf 29140078370853) (lf 9371954879332323426328) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 116561923440716) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 108856349163528) (lf 7315693645) (lf 7315693645)) (node (lf 3506533) (lf 1071947978161979430) (lf 3506533) (lf 3506533)))) (node (node (node (lf 73735) (lf 125353386082344) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 819749693805723692) (lf 12819226791) (lf 12819226791)) (node (lf 48933972369429) (lf 8412724216084984234060) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007707) (lf 7453340366678639755276) (lf 1007707) (lf 1007707))) (node (node (lf 3288473609) (lf 15301640203) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956063) (lf 9371972904725949218860) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810651) (lf 134703328296992) (lf 1810651) (lf 1810651)) (node (lf 3326223) (lf 91262686642198) (lf 3326223) (lf 3326223))) (node (node (lf 981871590588432522) (lf 7084324427007554584600) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670172896167502018) (lf 125356540198966) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 999880487445102600) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 108857557303328) (lf 3195205) (lf 3195205))) (node (node (lf 125355869642884) (lf 1144008871808172072) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793849485) (lf 139652607492186) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718383) (lf 936856480001851400) (lf 17114718383) (lf 17114718383)) (node (lf 3506547) (lf 108857557303344) (lf 3506547) (lf 3506547)))) (node (node (node (lf 614411) (lf 981879286095626284) (lf 614411) (lf 614411)) (node (lf 3557187603) (lf 8043600165833586163756) (lf 3557187603) (lf 3557187603)) (node (lf 1098995421161226388) (lf 9371972926716181774420) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544902398014) (lf 81369766215700) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013756563) (lf 954873077803057159) (lf 12013756563) (lf 12013756563)) (node (lf 1144019320927797406) (lf 15033172020) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862875) (lf 1103496269055787046) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 936857579513495574) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 100065759117336) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 9150503894947532996662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 999883785980035080) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 1071957877390688292) (lf 3490125) (lf 3490125))) (node (node (lf 22542605918217) (lf 1026920777309929512) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 7822338327135587500096) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 6272559594774731063308) (lf 811091) (lf 811091)) (node (lf 3473789) (lf 1071964475802632260) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p32428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x435a8cec2d3047105be2f3867482db05bc339816ca3370924071830304e146660fe8272a32f14648cac45309911a3e2ea86930d1d1d463d387508ef71d4c3bd513980f20364112804501151c5600c91390e29464e077812d024146460e19050a31f16a4164518d835209848c5c0670b1a07d23d2c1a903b51b6e1bd848e816702cc36d87d30f4a13da8c4c6db0165461e0788152a30b01f4355516d8ec61af236ac0b322da1b5289fd13f0335440e88180b2a30704fc0cc47658eca1dde3fa8776a303017c05986d50fe61af4039800703bd45fe068808102e545f63c08426a2f70e442105179a23a066a8bac18500f645d28bbc29921cd45d607a917385321aaa047c03b011d1b7605986dd0f4e1f542e8517180be0e2c1b9516f8126090236cc6d9016545b63f987810845436e86d80b2a2d710e4068516981d2090236cc6d9223601ca36fc6df0165048e02f81330245459e36a80b2a2cb087413941df83be07aa3eec7fb0fba1812368c6d10e29458e02f81ff007e01ba8b0d11b0e69457e09980dd0402091c873515d860609da8adc525084d442604e823ea1cf017c88487a70e2a07a4009800721cd442602f86c50dde4422881d10303d9456602f8133024d455e37586faa1db006405990ed0d511c963d38724a2ab075c0ed9153835608f23b6c7530ed945460288233229f06ac0ea46d78dae02ca836c0b3084241b436a514da23a065a87bc1a921ed45060999140a297017c06a808b00e2452688d86cca263187c898514784d20c228a2c05500a205da854d0a90e35450e0828148a283017c06e817d032e048489fc6eb0e0544f63c487530da51b463d386d0a2771fa43ac51398f4e1aba89bc651226b199c3f387fb0ff144ce39f871d8fb21c7235bc6b70f2544c63178650a25f20243cec7fb0f3944b6276848c8fd31fac3f4512b8dba02ca894c43b0a85194e30f862f0ca6111426787e708de1e363fd878ca24f1894096828ea24b063417f4805900e201485f46e38dc61fd435f512385860bda890c05102e51c8e10780b321da1c8a390c7f30e41447e0c880d08e231f8c388511d8e06446e3f186c0a1af018c10090d6a233018409151178266065a355c0610d554456312828d217a194286bc03d00dd1b2e3fa86caa197435c13950558c0a199c82a87da8cff432c33f51138c3e432c85f46bb8d76201485551118ace437630290dd0f6d44363fa8722a207440c38850fd80c64432386c17b0166023436a87f30d911ace06c822504e51ac63b680b30d661b7a353c70d0e2a1a9c35886bd0ed643f2887c6d9016543f687e80728ecf1f8c3b3510d834607aa885c31b06ed442603780050241441e043840501a1441688280b2a203440405946eb8fc61baa882c6eb22071f8c36c51018db6163c09046ab81661b6435586eb025143fe05986dd04ea1cde3588736a1fb00241b946e78fe61b9a87dc061007e037409990f980de435605990d50d7943de12f8067055207ca37ec7d30df943d61ce8362a1c7438c38650f383060482878c7f30e191be63fa86f88ec71fcc3b150ef81661b64355876706e143b63fa86d6a1d71bfc0cc50dba1b61b72874c0b30db21aac3758122a1cf048403790e58dce438e3f986bca1c31c0486fc7f50dc5437640387daa1b707a486cc6b10e29077e38a80b30d621b720ebc1d70042077a86bc0b30e6243563f986d4a1a7019c12f81a903e5434631790bb0cf9433e01190cd806a0752865c8050d761fde3fb866682bf020c0af50c986d6123a821c62f20850be6209853885ef0be406582f6a18f1a4c2ed868a8e9b18ac1a784e708f51ae635c874ca18b18ac32d50c3836606d430d509585aa13ac84a46b78d6e1fba85dc8050d7642ea860c09507d942fe31790aaa17b1f9c39dc7fb0e751ad63f486b50eb20c1285dc7e50c9d42e631f86270d3a0b0432d50b7a0f200da85ac6370cfd42ce0c98306a1631d543a2c8070e8942be295878d0ff61eb2856c62b089613a408c847ca157197433f473d8e7a0c1c854c6b50eb1429e40288070e7142962748674a147137433a50a184f6079414e509f887217ba3c7c7eb0f1d427631d868a8deb1adc37a509b8f161e6e403879aa1331ad43a4829ea12f1fac39e5095812a05ca82cc60920b1424e16a8674a123096c10d508f89ba0ed41f3508d8a56422e3f487eb0f5d422631b82db053908c60d58231043541ae193906aa10f09cc38687f30e61421634b908385a619d2840c0690c8e0dfa376c7690b1f1f4c376458786fe161c2c7861aa0ff030c0648036a0fb18842b6907b8cce1eec3f587fca0f306b40d7861a8917191c2458069081a0dfa83bc41701a141d627183e8a0e7183c30a848ca0e3138c1f6506f8c4e18ec32d506d8fe61e02835c087081a0ef2248c4910c22122a834c5370a6a19d2832c08706424192833c40700d20e7418f837ea0cb0f5c20283bca0c7199c18287f90ff61d5a830c60b20bf13ac82ec2d70ce9416e305905985aa415e2758674a0ab201c3fb50538362086a828c61f0ca2159c827c7e70f731fec3dc504d8cbe13442e1822b0cce1cb43ec87fea097182c824c4e30ce9411e2c99036a08b133425850438ca219f4820c7e5207f201c402503d8c3e128432a503b8c3e18cc3295039889e114401b5037836209640fd503583ca0812327c61f0c9d) (ReplayFast.packedGroup 6 0x13b433d526d84f60b6c14f526b889611f2934c3570ae9499e1da9210a4cb1a7c33a52638f3e1fa432852618c960ada92fc54f0b69497626e83b50985496e325848ca4b3112c92bc4e908f512ce27884b2a4ab1e4c3f7864ea4a711143cf878f08dd4946317864ea49f096c17d524d8fce193a925c6a10ce91ebe3d687af0f1a1fa423785f50c9d49260c98532a48f0cc42b25245823a1202921c4190a55490624b846f020a05da91fc453098948f621a853ea45b133c916443f8bbe1774068843f0a7d48ee2ef80d0a27744ec1835239823211f291bc6670be2193a91ac50d0d1948ce2ea868aa46344d4327522f881210fc068522d888a12d2892c25b224948ae031876b0ece4364887800f03d548a603f83fd0f65489e00f81d4a2ff13ac84a82d522fd489626e84c8a2db01540ed47ff86e645b403946ed80c21ffc3768128a447010c03080d701161fcc37386c8a44318a40ed521f8aaa16d290ec4e502ed486e020838706e648668b68070a42f39947ef83931fb139961c3838d1fb51506735857f1cc9142e2858453098514ee2a0866b0a75478604591e103314856181817f05c1484e0c382990241484622984d909f6130a8d0c55d2341483e281853886530cac194861aa41b138c1f3520b880e0dfa904c11f240f13a40b95205889611ea871c19f22c6438c0f45203873e0dfa900c3f50f6547fe01d8391079601c48fed149011947ee1ca80710d8e1e2421351f98bca1a228fbc5d50b7147d626687dea3e7094488751f1819e11028f7c6970d1547b60c882f4a3d7139c33a5077832241da8f4c5550b751d36225874ca3cf175c06851e585ae08fa8f1c199011a47863658700a3bf0c941b2507784c641da8eec54f0b75476e37286cc82a703d40a951d9879602328ebc03503b54756146873b0eae0c128e9c5290331474688c91cf8b1e1ab28e6c4070881472e0b58169237108de11b8674a393168c0eb5171a2e21af28e3c2950591471601a8362a3831ecc36f86bd0eda47028e1c6c30e0a06628e0c07300120dc28dfc469021943ae3d990eaa2af44648ab8154a37b1e9c2e751afa35e0bd28ddc02703a946e62f68674a36f0a5417a41dda0f207728dad11b00e546ce18f837ea3631abc39c51af84c61a228d6c6430d1146ae0c180f5223146a618f839f06c9469e343826305f9469683d856aa34715cc1b2519386020b228bdc6eb024545d618082f4a2e31b9c0914605853a1ae4302516781d20f8c04f515f863e0d928aec6eb2231456e333875b060d0c9619283230c3541be348906ea29b1a5432185030d11452e03786bd0dce4462889c7450e71442e3bf87fca207111419b846ca1f71c4c2c78128a1e704cc87942bb8c960af2159c2b30c260aea868c03b0115077e03181dea16b018c881467f8cba19fa386c0d70e19161e03485868d4f0194353504582fa43ea245c48b0919410e070917a900f0fd48ad480384924572400c25322e91ffe1fd910a8ff7197488947f980f2452a3fac65d20851fce0be9192824705f409147eb82fa457a3f1c3f322e1023e03c808e8fb301540ea47d78cba43423eac65d216901ce02f807280df017c037407180be01c203ac05f00e912de32f84b68967197c25944af8cbe12ba2b4c6210ad115ae310856a82a701ec0a941e980c607a2107c07d041d055603d815486e701941b9408b80f2022a1d5c07f07550dc6032837086ef01941bb437580ca0dd20f7c06303dd07ae03181ea83db018c0f6412980c204a2092c0610249049e03081268243018409043a980fe0ea2046c0790119024603c809085231894148428f8c4a0a3a149c625052511c6311847088eb188c23a44738c4611ca237c62308dd0a36312828c842701f410943ad80fe0eb2328c61f0ca119ee32e867a896b197c25a44b18cbe12c23e9c65f2089195630f865488db188c236467d8cba19f2340c65d0d01084603e82108adb18842b645658c4215922b3c6210acd1f1e3f587c68e931fac3a4471b8fd61c6a3ddc7eb0f751f3e3fd87f88efb1fec3be47298ff61ca2385c7e30e151b963f186e48f671fcc8b346a58fe61a923bac7f30f9d1d763f987748eb71d743ad47438eba1d0a397c75d0e5d1c7e3ae871e8f631ecc3d847a18f661e823c9c7b30f251dfe3d9877e8ee71ecc3b947c98fb21f223b8c7d90ee11ef63ec87bc8d5f201c35747c3900e1f0a3a9c7530fad1ea63a987a88f131d4c3c447618ea61d823d3c7a70fa91e663e987988e0b1f4c38246a98fea1aa23afc7f50ebd1c263fa87088ccf200c33347fd9002199a3fcc7f90ccd1f863ff86668fbf1ff433346058fc218123edc7df0c091abe3ed860480331abc00c46ad8d5a0062354c6a900311a96352801885c3037402f914c830b061412782e0a30f017c0bd80df0272080401e914ca1e703d403090f2a1af05ec8c350c58c7a4312848c085212108c60428230877b021c1de409f8102027a823c067208d07ce03381f283f7019c0fd41f780ce07da0fac06703e907e603381f88437021410d5053810a414a23ec62b08f90dfe034837e8aeb18a42ba44838c56120a23fc62b08fd11ee315847a890318ac240465b8c4e196a81bc067206d1bde071817b0272435c35e87f30dee461a8a6d14d00dd461e03d9186a343156c01b46c18d821f8c39a82768e5b1f64396519f81be)) (q (ReplayFast.packedGroup 6 0x16a4220863d20b6123a9cdc81d2736208a9d8d2c3275f0324062806925ee1a4428c863d275b114c24753ab9de204cc7a453a99b0e3a166e681351ad5354e73c8e851aa604b46b54e859b0e39e67428133027239e2742ce85025e3b3a87dd0fb03dd4e9e6b8812d1ab54e96012801b023d36466ba8d91025a357a6edcd750532376a952c85d0326214a3d5d2a50f554e8e16d87d527430c149cfc75b10214a9e16b92a691ef241c415819311ed4e7609981391cf94e6e0f2883aa733137c33a539780d23bbc6e481331e894e5610081ff1ee14e4e42a939191660794486538f80d237241008fc8a71b006c01381daa717168c0ed538980ce0bac15953878d861da41c58371001201c29c2d0e5024d4e0e123922aa703091c0ef46a78d4e07aa9bfc0ff01f605c29bec317070a0dc29bdc19f04aa07aa8dad1b50f0941fe83f837ea6f310541bf53778b224b6a9bac69323f14dce1ee937186420ef29b7c6450d1512f625e815e8ef30eac2e687a70ef14db6030818922554dae22a832f0c354da625f906aa6cf061c09443af89ba0ebc2855157830603d40969156a64f4c9c2e65365832644ec32a53638b5a186a90ec2d702e6487407c815ea5ff1a5497f53618052006c34f8543225210d41b148a1a6c2217c0df88a0a6c3071c0e08842a6bf019c0fa802d01a14d763f387b90ac94d6e2ed86410d114d662e183cca6af112c9a8c64b0c354a362df9350a1071a8c841479586761e5423885ff0c0615ac99b828e8f2b1e443ca87bd0e864a32148c60105214c7e2fa85f7263d4d56272853ea6a7114c261929109254d4619c8564a69f17dc328534d8bfe11942b552938a9e477494985b4a6970ed41f553498a8e16fc2b283cd0eff1dfc3df5341899a13c4257532b85ae027411e51e98b820704134822ea00b0b6c18348f5810e02148f448e79ffe37441c3900491c31f0438f820491a71cec14848b18fbe425c146486d90da23bc30f88b110e24cac97c88db265a234c3f387cf0cba4c2447a48d389a6133446988d7a632235a436c871116221b400e802d2682167447385a311c2076442881c103ca3d9a863c641218d4d1e1e28ff8a68b07042b65343863643b29a0c0c1005a07ca992c4e326491f6e3ed933f8f2611b299ec6970ce94cc627482d526614cbe27583e89233170c48c52078102020c90352098b8a19f2436d20911de4cbc99a886ca66318ac9254887810e02144434883851e21ee3a187f10c9d21b6436863305aa4be4998888310f6134c24b864f0fce1e34040808302e605b426f8105264621fa443c5bf23ba221a99dc081003a021401681db047d4ce62b393378f7a1cfa99ac2d326154cce13d828ea65f482447788b105aa4be446d932d26621f9c99788d2a663020404184e902ea046416652f985aa4be2997c78d05aa4cac30f84d3092e1f3c04080830cbe17ec46b846f09be04140ba532d8c66194236dc6470db54cae04380850b824774470532989c249aa993c7a722554c960438081086a0fa248cc087010a170448c5209858a0b549045323888a11ba98cc0870106136c98c5321820a05b298fc46f263b0a3c98dc7430f294826040802b003a020c904816ca633113426453178102021411f5315807601ba989c69925ed4c4616292f6a61f1f843de8564a61b007401681daa6074c0c328530b8102021411e4919a3ba2462984c087010a47da982c6332609426684c880aa60f4c0c14f52e98e864ba2982c29f0c9e4c0e35c87f0a6031334222846f0f261fbc81d52ff8a0614f297ec4f109614bee043808323294be6040808309ca05ca97bc63d0cb54bd61698312a5e74a0423652f18baa17ba977c61f0c9e1f9c976c7b90f9e17e42b352eb8c7a1a7432d52e98fe21942973c259036207d2972d0e502414b8e029809e945328fc518833914514b86225847b091a123c2099202a5bf06dc0dc861aa5bb01f4122912aa5b706a40fa52d985ae4a221d6c3f906360ddc3b283ac8d4b018c0cf86a4a4070c7c90152d787fa0c6c2bf8376a5ab01fc1fd87b29a6b03640718d34a5a704dc09344f98a4213e2968c6350cf94b3e0d5821a900b20143f252cda09e1942965c61f226a40ea90cd21906e14b2670781371be94b1e34d863d258b0b1c32d52c380d21242151c4150d110a6e14d85f705454b0601d83c501194afe02a811e82a7060c0a952bd8f621ff295dcf991f7e037c1fe90e8a37f012c8df52b9810a096c06852b78dca0432371c39308d21b8c03852b581fe057c28682f6a56703bc07a8df68dc71b8c08652b181fe057a874c06121d14abe02c857303b5083e02c8036834309140d0821f041d4a462069290a20b05f48828126a55b0634955c25b05e91ebe26987af0a554aa684b8758a54f13ac04e8176a54b40fc33d52a383ca3e6a950c5470acd4a7e3e187b6a223151c888480f8f62203a94ec4e50a794a6e34e8674a533138433a529789c211ea94ac44d08f54a4e12e8230a517189c9455291864e0dfa947c09d04814a3614883698c0215aa1afc35f00460da2945c6990ce94a26074809ea50f014c1ee832106c14a1613d874305194a0e21a8542a5031e4c3fe527f89e21334296527d89b6113423e527b8fce494293cc78d0f7215942ff846ca4ef135c19f83d2a4eb113424052738c96124a938c44b08fd44a634f9128a4df) (ReplayFast.packedGroup 6 0x37626bac0c9018a019c02e85191b6a35d46f982550afe211c6bf807b03064c9a36ec6dd07060e2c1c48de090a70c6c1d44847818a00940af4819857a186424946dd8052006c1c093bb06ca15cc2cb862906c20e2c1c4841b083e181406480c500ce4c446b98db31b9a368436e93ad0a32192c26e86751032376414c8853108d206606380c527711b760338db31ae619dc86d868727c6249440c89450dba19540be87ef0f62475286dc0671b66067c6b9805d1bb2061c14c82531b8207f440a90daa7770e2c1c493111b9a4ef49dd46dd80ce36cc02e8df127c6095436e53bf86160b229dec64327854eee3158605019203149d685190c9649f426d82cb0ce94ee618582fc85970b5408c82caa763222445381c712814ebe3f393918e760a329c5c1c70b8215b29a2c6a12125476e04691db02194a9642f8dc8a3ab134c29647ff802e001c3ff4ff58b824d1245dc11f1aa5223e9de885890bf0e2c1c88ff48f6b1af43b183708c0b181442f87b51056168c45d47b5911e42e442f87b50b4e168445d939b279522ee8ea88bb0f6a006c01381db279e07fc9eb51d58c0a4f72760c10908e9223e760885f0f6a0b1c4474ec190be22ec30287b51d824f1400d8027279e07fc9c593d69d8318fc012801b103a4a9476a812f1d8122ee302885f0f6a18f445d8d8f0b5223da45dc025003622ec40e88432786047c42c81091ab922ee85c80671b66006c01388bb27b1181642f87b50c0a18f403480670036009c9c8838b24363edc8ea881ca7230e040348029003637a41c18de10b464f42988c0691bde0e2c815521b80d20e2c78081331ebd3b069e68e8a911f4ebc805485f8f6a1814961863d27864ebc161888f10b2168c42f93dd00d200a400d838106760d946f0838b2035223e03480670036009c760888f07163edc8eac5a303fe076c7c4488f80ce006c0138db30b46076c6d0859d111d3b062d180670036009c0ed8ec11eda16a444b81c312153da6269846c8f6b4eec3da869d262218f485c93c927a64ee23dac7b50c7e3da42d493c69ed318fc06380c500ce0b0c32d82b30d220bea3dac5a90f69241e13d91d48f6b1ed430280690036009c2d181db120e0e241ca8d9d127307f46df49079166079444fc59d12191ed6302806900ce1ed444f89391ed216a448385291e653dae2d183649ed316a41f980e10c4611743da806911664efc31e848f08a6110c2d1889700ce00a400d802703b6242c1b293e103863da46d8c317243524e630287b500ce006c01385a90b46225c0ed890b0386365244fc5a9113d24d603480671b5a22867b582031f2d227e30287b527a624023dac06900ce0e241ca8dac8c0b01a403393b1258618f43da82c311424eec9c885a3113e24d43028db11f6a0e342d493c31201181631e93ad0d22167422185e9213a0b649e1850d116a249444d8921123618e42a3862504f6197c30249358c7a22e6034848e913f18f4034848f0c7a4eb49dd93910b46167449a88b9113e24e249ac63d275a4eec2d4859d2722168c24a88b3121a227e28684430036009c0ed85a90c461174033802900360d949f08495113e24d40e1833b1ed14f8631c88971216241413d81c30a8e197c8d8828ca77718f442e93bb27bb16a442a53bb892a4f0c42c53919d824e442ce93bb092a4f0c49253918aee07949dd8495278622d2760c59d0b524e4245dc5990b4e4e42447c88f038622ec0f2893e911f223c0f288a491434ec43da82c302564b0c76085a911414f6e0fe81ff1b814f5699b828c9143019c00d80270b46076c9ea8db31f763db42f4803f11423e647df820301be092c9ef806ea7ab006c013863d0b46076c2ce93dd27aa07fc9ed53d5a7aa36829eec069108e218c0f390330bd24f8c9ee93e11fbd4f8e0348df10afe37a29f0c01b004e076c03480df27ba3e24450916327bf458413953dd90aa00a400d83870afe40949e8d3c306c940ce06280691e0e409c14c857f202a469c81953c7a7a24f0c9df47b58f6a4f1a9e8c83310564f0c24a882ea78f4f449e993c6a75b03240628069275a14629e8c81d27a24f6e0338db30036009c2d193d99b82076c0fe8da0a7a320749e881ff27ab080400d80270b46076c7bc53d18b464f2a3dac5a31d824ec4163863d0036009c0ed93d127aa4f5c3da8d8f254a214e0fe8dc08f6b019c0ff885d10a6210c95285311daa1eb43da812f0e761d6c147830704f20b6415e53d79dba36840998f2aa7ab4f4c2d493bea7a718f49e153d1803600949e793cd1ced4f3e0338db31dca04cc79b4ec18c7a4ec4033802500360b1476093c91b663b942d193cb025e3a6c9e6d3c3023d4f2e410881d00ce006c01381db106e070c7b653c9804a006c9e1811f1cee4f1e419882f092a4f162d4882a9cef019c9e28d67027a39da9e2c067026e04c46a74ec18c7a4ec416082c51d824ee49e1c0692783112c24753b9a77216849df8833105e125441553bfa77e127424c8906a77f247c2518900a7734e6c9dc93bb09324ef649281e511694eee45c81e512714ee642e849910b135de0348d6f1aca35dc6b493b78afe4ed60fe88629d834ec47608d7305820b140348025003618f4247844b023e35742ce939b276704b46c74ec1a7620b041628069004a006c9d98f070c7a123c225811f1d8204bc2ce939aa7671a7406480b700d2))) (q (q (ReplayFast.packedGroup 6 0x3a5c42d8ea0834f069c1c380f707020b2c4218e950da1216e100885c90870e1c1c58eaf108622f4747484380ce3a643d7c1ff10b90b2e1c081a7070e0e341c58ec72652019c27d82cb1cfa3a647578e7f1d1e211c7448e8301ba4e7407a917122c50b2e014801b1d620a5e1b083e3108e05b20d3cd5f059618146ae8389070a069c6ad82971aa90b2e07b8d5f02920b2a386c68705fd0b2e6ae8389070a356c6aa81a7052e20cc253893a852f0e0402e8029003613ec99490651cfe0d846a58d591a9a0efc1f1884700fe0fe4698870d1a91069e0338d4f048e35420d2c1a7034a1aba07bc51b01ee0b2c14b8d5c8e1f1da43b3858f221e003488c42978a360a5a165c51b0c0a03240628069094212544948491277a146493e829781ee181416582970942125473d8929128a4f0c453864b117e219414981e50e7e1c7410342978f5e1c3c20f80f7070237b430280c9016e11049d2862b09ce0a5a3d7c0f71b991c3e09582cb01ee368420f8ded00ce36cc302801b004e17a40ed93e30b2e216a386c0450e190ea630a860f091d0b2e06480b7070203dc1658441083e181438793a50c56139c8dc920506620d5c16b83a927611c3e07b841f0c0a046438784a1092a24a2387c0671b6637040fe8df28753128432a839b0ee61fba165c41f0c0a22246f64297a3720b5416840f790863f1420f8381004e3a741c3838d01ee1ebc32a87e70fde1fc43dc873b0f621d6c298852b0cca132c26a84cd052e06ec74f8293113a4a5444d42978c0a032405b80670afa206c22085e91d460a5c6798f6d1dba0a4c8dc87eb052a0b2c44d429781ba019c02e803f052e3ecc7df8ee5279e0f5c125817d00de3ee491486bc852f073c77e8f0907ae10042bf8f0526f60c6c1d487770e1d073e0cf8247007e037409987eb00de0a5c35e86bf051e43c438481cf03d63ab62a385649d47019c7cc8fdb1fce3bac7bc83d7080209547f1807f2089206e06e80671e0e3eec8188f8b026605f401f819f00de0b8435e830121e2206c1828d0184a645da40dc0671f763c1c12387eb03d60a5481940f79d3a0e341c38843083e181403380271a02251407b8d0510363a7e2b9916c9a0b40842f490249a03019c013859722da206e432857d8afa07fc1018f988afb3db42bcc2011ef103de20085c50c0a206c1c683870702032405b80670afe15e42be8fbb1f6611041eb8f991f72092c45380f7279e20f207bc0671f32037c7728d011a0a01740958f3702fa441495d827b01ee46c41474e9d90861814444841f0c0a01a403390271f6e17a48168fdf04aa0804432806900ce3edc7ef820101be3c0406380c50caa1fb43f787710f620e5c2988041026605f43f59177052a0b848ba90129cf7128424a8929124b191c9e14889894212542518929023220f242dc94510761ebc08c892490af1cec1494843883e0e0430280c9016e01a442b8eb7088217a475e884309421254494885989ce49aa421c0691d6e3a8406f88430376216c42c867307ca38241208225111121660348ea100ce3a5c100885890b700fc03380691d2e09541df8e7b1d6e017432a87ef0f6214c4099817d22c61af435f92290d963ad404683db1c11216643286550fda1fbc3b887b1072e14ac19884d3099a216493a885a9087019c0348e971d42080473d88650caa1f9c3f7873b0f6214c43f58297051a210a42bc41f07020e1c1c68e950da23abc74e88571d3e4e347474e9f9d46019c74c81ff007e3b0c73e86051d3e0c0443286550fde1ec4298939d02fa0b8274fc0671d32091c06f819f03fe39f40628e89273a05f43f5916322ee0a5435e8ea921e2469c0f5857f1d89215e0338e990c0a0d5c2b98e8f03fe219442b865509aa423274ec38d07020e1c74a86d11d5e019c74c86051cfe3a3c0ff8df29d2b00a400d862b0c520d9466346d1819202dc22085e921b6019c74a8eb30afe095420083bf0da2403475646d180ce3a5474f820101be3acc12a83bf018e009c1ec83db2372381c16b821b1d3a088487e86d1011d436e1eb83e121b646e290dcdf9234705f46fa50db85ae031c013821b0b71403618d87789f8b3f1425193aa9ddb3bb40998f429f8b107c1c08605019202dc0348067029a20f425090031de23e948048f49070e05f422080dd1ff617a41eb900d1f9a401c200857f04020c6c9c183769d0f0e1c7fc4e7f8052006c8d14df390ca1ebc42c4ddb80d2019c9c78f9e917b15cc9c6441f917a0e5490d841e9b6b18a433a4daf826639fa6bfc0691da204bc7434d7d89ba211a6bac62f0cf51b761da85b4883f22f41c883950dba106c20f83810c0a01a4014801b20363d7c6be83651aea0d8a6bec0691e0205f40338fb7004e157c2b98f8903fe00fc8b1819f0d7a1afc37387090246049c0e6800d053208748229013049a42447e24d75a7860d5c32385aa917b1b7403488bd0a52362a45ec6dd00d237a23bdc09d07d91ac635883768dbb107c20e841b07120e2c36e86a10bce1a4c6ba8d7d117a12ac033805d1b6a359c6db8da5097e092c6d7807f06360ea43bd86df02fa360a45ec453095622f425f8df11afe37aa45ec0c7018a01a46f984930afe192c32382fd1bb622f26bfc31b25ae1d941d44d7d883e106c1c4838b0dba19ac35086930bce35d491f80c5018e019c6b98db3275a35f4325880105fa) (ReplayFast.packedGroup 6 0x33b422083bf1082011409c80dd007a031c062806900ce017411b8db71a6a3b8c7218f971ade065c366830106061bac7d691b70fe534d60348de51bb608040ff89351ca63ba469a938d043a0b4c2d191c72445379609c80dd007a031c062806900ba01bc35e86bf0d8a1b9c36587371ade385c72987f31006091c13b829522ea39726e1cd6f22f61b3269ac0691b863dd211bc841109a19cc338866d046e24d669a8069126a36960ff8f7499db21040228da50e0636dc88d813900d2019c6768ee31abf03bc8ae4ced827203748b18ced086a139434f8d5e99db01a400d8027244233b26dbc841008a04e406e803d0e06446c03787010d9601a46db808b043a370c69a893522c63dd26e1c01b237536de03480671c86467c7294da58a362104022813901ba0662420c069008a37244208de8883f149420f4da380fa068c3544d93808635be06b808c90830e046c9845d0052006c03484691bba0d8424a8d6f026203bc2758da300d235040828d8b02ee035c4204da3870200a400d836100ce01a46d68d6f250e0f8c6f28de700fe0fc46df824701ce43a40be8d8a9b2701a46b78131020a0524417892989d249aa48fc91f094224a229bc0290036138429b484180d235bc0be80ef00ce36b406380c500ba066438186eb0fe6484c14a88411ba908de00d8027046e07526c4c04301ae476a6bbc6150901356614c87ea9aa3191c2494d4589ee1ea437844258dbe1e242124d3f833e07a235bc6b70ca934ee03486150c1e124a69bc7430525216e30c861309250116022876f89da4b0a358c651217a0a3a0e5c0df0402091c3d990e90d7a001403741a78716402207bc395200101161c081a710b601140e5838b070e0e3407b86b1204614d481040f790b61a7c2a1885b008a072c3b7838d070e031c062806701ee3d647fd8efd1f66399406e813302fa1fac100824722ee0a54808884186160bd23ecc1a303bd03de0d3885b008a072c1c6876f00ce009c07b8eeb1dca3a7c1008edd05ae05a470d8225108103de0d3804503960e3407b8067004e1f647cc8f3f1d3e0374099817d05963de23ecc1a7008a072c1c680f700ce009c06f87d91e6e4f3c74f817d1eda00fc10191c300dd1f6602281cb0402091c6a887d8917f17040e3829310c74cdc2b647d9871a0e04014801b06c617a42cb857310c620541b7857f1ec641147c8476f87020e1c1c69265049b352468f41cb834e216c022869f070201a40e5824d07260e543ec9018849b01a41c0902707221f6480d41cf849a43f20e5c04500d222fc7808f5f026603740338fb701ee072c80d8041039e01bc1009216839f01a47808f5f02fa04cc06e91c2839701a445f8f01034e01147af813301ba019c7db8419004e0cc474f83971f121dbc01f81ff033e458c3dc873b0d7e1c247ef87eb039e4ccc11381ca917f22fc0a693971bb6207245fc0450726216c0d388bf0a6a0e04014801b086a34dc69d8d3f26c20d842cb85a30592192c9704d3f818e031403480671eaa3bec7d887eb05320a5417a900e9a7701a40338d3b1eaa3bec7d88d190fd60a648dc830b201d34ee6a493449a6f17a40348067004e342c90b8f971dd23cf47f091b91d3e4d8409b80dd02fa09547ba85a303fe438c8bb8295277e3f4a69ac201126922fe34f838100d240ac1c98395203a40a445f853c808b216c0d3838100d2011469b8de91bce0e3c69a8ddc9a6f0e0469b8ded070634d46f04d398d3e150a69bc38107120e146ef8d358d3e1f624a2c80522611f662a186b18052006c23c853789c60d82022c85b258601a40338537008a37246d38dcd029a4ea428192f7107e20f4317913109361f94417903f124a19ec2bf883a808b216c0d392c301ee354435883810a6e14d403480450fb235646af8d41070a34fa3ecc06900ce00a400d80271a920d8c6af8d411a7217a474f85971a7635149db8d36808b1ac41c0806900ce0174014801b004e01e40228dad1ace360c1c285e9026a05f406b8dab1b4a36dc1b18e9f049610042d18d95220a089414a919321fd0116358838100d200a400d80270fb20d8c2af89451b16035c74f8d9d1b7e067c02281fd044a091c0e682730e121cca4a2c381003600a41b18361004e3a7c2f485970b4635dc69a8945094e046441d4d3580f201741b7857f1b26370c6d1817d01ae091c0fe822521951f6603485e91a6a1f646ee857f1bc51f6603483850fb236fa69ac0690bd234d46de83851b7d34d6044807900d201741238d350fb237746b68d891bc604d40be840121d21c3c00a83768fb3022469a8069004e0e140238d6f1b1604d40be91e1043a08943ec8d9c8d6314dc29a806900ce01746f48cb71ae636cc6c7817d1abe350c03c80d71be6378418b85e91b824f8c6f8824708021ac26f9c38100ce36cc014801b004e0d8c74f85e90b2e36846e093e32769357e00d92d90ce9356e38881ea9ab301a465b8cb1070a32ba6abc1fd2701355622592969aa310d442d4d4fa5d24cca6a4c029003618ac3148364917f00a400d83e108f20d82444c4cf264521767aa838b1ead216e07b88d88f5f1ebc7c5484389ce4812368c5f7051d0a5e3f3873b2665069e0d380691aae0a5c75b83951d710b2e8e19162852f01a40d38d571d760e041658eb907263aac014801b265213ec14b42cb81ee069c0348d5700ce)) (q (ReplayFast.packedGroup 6 0x18bc9184ec3a26a1952579c62f0c662bca75ec2c91a293aee24a8497163d3ae632392de8ef30ff43bc4eb789ca487275ac4a526c93ace06b91e09a73038469c484781ae211a758c0e1270d3abe229925a9d570ce49a44ea381ba460a27cc3f509f13a860c892b48ddb06243764e9f89ba4d2a74ec62b26ad3a6606d91d8896713342594dc381b647fa403c0e5100d200e07188028ff300ec3fc47f58c3e1fd20d9c1b31b8533b60c78cec8ef713ac3bd4e978d424bd274ac2db0fa9023e06a808e9d1f15fc4724df18d2e37c225ec18f09793a0e34d92f6910f170c4434e7f8d264d6a73ec2c525d539ee348909c9cf3096482946a78afe1a9a499c65d0cbe24ca732c1c70459390e08282929c3706a40f94e1789f614e26f9c1c1108937c6175936e9bd707042e092a09bcb1ee438c4de38062007c0ed4ddb8c8647ba6e1c2a703ed36de0d481f69b4b0ca49054da380220dc26bfc619057135f687280709ae304e401e92148fff087c8cd46a78ffe1a9a6b7c41703221a1c28c4d6d8c8635ae229850d0911355e34a868c9a9339e46b58e79026a361a6a1c64b0571289e19f833b144d12f608084bc9a730e5429484269a6b067c12981e89a6715cc0d581d8938b27140368a5c9a53136422684c49a47186c1928d0b8ab200da42ec62f10b9341635085ee99f7162c9bc44c1820213040af48a1914208046d24ced881e12fc28c4cd38ab60ecc2da48bd89ca0b5c93248598ece0dc2419c5bf0ac9207e318854726ba194240ec27b20a908de2df9050834b151c32887e70f721f74330856480bb20cc0348497107a12442768604808b019c02e8237008a06941c68ee51dd6080408281491daa04e440e41a5820a0e046b98389070a35c46b681a51a6635a442c92c31ae6328408290690292358c45e813b1aca089416b881e927713ac0bb491f899e1114236485da17619ea423c04323c5206e0cf8d56902f04149944813a1b207aa3d7d2bd0a651aa6305860709251a9615582a50c3515f60be8cd28a6f07542ba436f89d60faa199c6930d11093614a92ac834b352440b405d870215f411b836f07160e341c3805d204214dc69c405d8afa01141b7812f046e0e1c01e838d01de0414033805d0292204c3b7824d2652140c27d882f107e20c431184450cba133c236878b0f3612bc25883f90636060c88c86e90de21be4354876d06ee18d40d290d71e6d09361c08237071a0e1c1268045020a408c1998817046e011401e838d00ce3ef4736902f1fca01e418d919f0d7a1a9445e8f8e8afb1dbc2be836f008a04bc0828605123d17463b786048afb01141b7812f046e0e2c1c3838d01de019c2be8e651f6634148cf8247080215fc35e86e70eea107c90989450ba115f611b836f071a0e0406480b70f5e1104022812f020a0f8493580671cfe15f40a4881c8f5f01141b7823707160e1c1c68105070201a4810849109da211c73f87af0caa1fbc3f887b10eb6206a423c06909220324062893a8f5f019c7dd8e7f0f5d206e0338fbb1f1607fc40d853086df08dc022810506de0e241c288471bbe217442cc3810192031403480290036124442c8361127749f49de851890bb08dc1b783850712211c6ef8045026204141c0885d127600a400d93291ed524ee082891f829220f242ec36f008a04c4082849b265205244174847808a0dbc423823690b301a4248885909da181448f8495093624ea423c131020a0e040348149092213b467684fb10ba352440b8847264133b64198605094220f242ec385020a019c9388dab105e126c41e859d107615fc2f48de286df01140778237020a0e0442e8d8f029205f467683f306de0fe46f6883b223237ac49286e9066620bc3658de1066e012c4168d6f07b6350a676c85d008a04140a488131b1e05f40338db301de37041238cd381c643a249ac6930ce921769d980449083184430c82bc902f032405b801b07c6110496c869f0a6e19d23f9c17d0e1303bc88c44ff8302066220fc18922310cce014801b07ae419493e8360846f01a411b8f3d008a08dc42080691da203bc0828d7f00ce3ccc8cf86bd0d7e1c2486f86cb01be00f41c0805d021a117420f8f5d09fe3d5419b8333011a368c71a8f3922a23c9c352807f102e0f6c7ad44ff80d200a400d8361077e0f8c0468e34883f019c0348f3304020e0406380290036009c20c839110ba39fc1b28f270abe067c0e6821d043e086c79c4237908201a411b841f02fa3bfc1ca8f00883f2104022813900d2019c20f8fb51dfe3f7407784fe883f2104022813901ba00f41c0806900ce0e4420f81990e06446c372806f126a334c8cf8ee30fe63ec2669c0691fb23ba43f9ce7f01de1174086441f8a36107a27fd171233d0c2e26e83e8846f210402283810192031c06280b700d2019c11b817d02f605fc0c08eef1dc63b2477a8f030fe6211c18582fb09fe059422083bf1a691fce11b817d00d20604781817b1d92334c834806919a60e0406480b7088235f48dc4237908201141c080c9016e33b422082370fe633ec68584eb2371342e082866f02ed33ee06480b70702110409c806900ba0f6c1f291b919a6348c03f85e91a1634a41fe81ca8fe7032405b838108822104034804500ce33ec3f98e4307ca46e23f9c06900ce3b8c07780c9016e11041df803d1b8508de1c080c9016e) (q (ReplayFast.packedGroup 6 0x513604d893aa05b09ec81652bb838e4aea9dbc1c3276d50b6036942d1fe94aee95d8a74a09b06fc134904ca89713a49028331271530ee20e8c3a9a6f134c0848d36a8930cc42b547ab8f5614b2a23c4d3272d511674a90a7a14e4872395c1c70e5608b2a21c2c30cb5510639787c0a87f134c2668b30929707044a5543d8b8a39eaa1dd0b325520a3aa1cc1e50b0550de1a793eea86b1e3c3e95433a6720a32a18c331240950be19d8b14a85b1efc3b9839aa8570cfc48f8fe30ad950a6246848f08261462a13c4a31865509606684409bb709746ed54238326259aa10c45521c53b1630f8ec4a50b064c9428666a83f115430d541d866e107424a90afa15e247a3c7c79f0f1e247aa0dc1bf04d23ddaa0cc05302e91ebe20e87aea82f137c94550cd80b243341b048d391a62022a0ac2692745504e275928aa82313542698b22a81f135477e540d883213b4295540b82a205c2988c49f26215026276868ca80f09ec14f4c6d83260c2262acc5518d949563199255123d501619b891ea807423432747d3888a1f4aa00c021006a0d82636cc6d09aa13346254c6d989a134463652318bea4a02870d0e10e860a342fe85f724614bf622292fca7ff17f4146534fa69e0a329fed3fd13650d6e275809b06b54ff624c849d187d4fee5c9849516e94fe66a489b29d7709ec319829c990f134c2678c8697072e0c6064b4f8c622d3a5a3c26906092c6e58d8b1f168e125459c4b1b96363aec2508b1696372c6c24d8b32970712845fb4b719706126c5b849b3937a268424a89b2905701144154f63899e3d8a9fbcef11f4a37347e68f491ab23fc29fac62f0c6618c45cd4537806a008c2a88536a46f12844ba5017894e2c6a7a9c40f0822498a7a7cf4f202e14a47a94f4f8a4614847a750e18fe248da086c10d21c206629acc6291269442e8859358a7e710749ac53f1894a128485689a28f5f128c3d753ef89d2046424153ed84f20a329d0d3a10cf94fae0df828ca7d340ac16d93a09f7b054425a472b9f7a1caa9f3c1bf24394c8e32f93229a47190469152638d22498a9f2d13127c741443f3860127214f562fb93d48ffb16fc3fe53e18cba18bc2df9136a7b33ee432a53d785b21ad29e8c10524d54f3699b92a098af13542668c56a797071c0e189d6a793425c14853c5971e306416d8c8c8ab319242ac861aa77f071c0e189dca77b139c04d835907d93b0e30f8ec2a7771a849aa53b9a772133426a8c5ca773318c2688c88982b10742954c019802300c2688c149803133426a8c00990b317c2688c84a76f071c4ea53b58c3e48c29d9c05706c5293e0df8a4e8a4f4ce4149451d85b64ecc293851d060e4e7c3ea53b385b640ec84587e50a3e40fc3ea53b189b6113402c805509014ebe16d8944a3df18948f753ab85b6418a9d4c26920c54e9663a84d118a54e5e56084cd15854e3e31287ce8d6b1ad4328538da11a49429c3c2db120d4e0e2e087cea67f4cfc3df5381838e070c4e650c189d643029bdc4cf09ae315a9b2c4cf09ae2c929b0c1c720f911be084846ea6b7125419d846ca6af133c26b8c5ca6971eec3ac534980b20d92991c44525014c7e19f9278a63b10cc3bd4b3d899e134c59e4c55899e135c2698c54a623042476452f5813a408a91ec4e324794bce9ea92a09163189445852e1837e28fa95ed31d08e94aee0e189dea56b135c3f0529b8a8e18c482846af84f618e43574b45892e2d1294bc1c313a5469e32e862f234d1ebe0c987aea50b1d6c8a352818c464bca93dc1c72307460c81d52638c761a22929c6310ca1491620c85c50bdd44de30f9136a483125c8d35223838e487613d828c9a6f34dc3335215838e0a4a8f0c035004647828ffc7df0f7620ca8f7d2850ccd478619783210a6d476e2ba85a506c1476602288b29ff310747fc51c7892e3b2698f8ec8a38749e493d51bb880a10442f751b783864a82755c41d1d5546c62df881e9d8f3b1c23951a78c4a48c28cfd28108e9466e83d8566a30709ec9d7517b84c617ba8b8c6470c35458e147827b16bd44d67dc864ea20b021c81c847b08fa0c8408a8036a1ff43f461e84a7137143f625084a5133d438e321861aa1bf139c1ac9244a1b70b4c79b50bd8c3e18845a550bb8d223b4284ec0451221426e022890ea1170b6c781505584b6414e0c682faa0670274817c2d720533b94814502d82120a3a811c49720461952815c63705b619f2814c629013a0b5c2758f54a04713ac3f3878d2481407634b8688a01b191c2ca4fe38f261efa7f0c6410b293c06780880a9d93193c3f3873b0f1a3b227eed3af0ca93bf632e8efc9fa71f9c32a46d18f9e1f7c3f390970da219427e2c49524a63ed27dfc63d09113ef684b82929f771ce41464fb990ae1f9a7dac44526813eb622293410c5e498a7cbc4570c353dae31d93749ec71114916909b08d93d6e22b92729eb349e43f34f5789e225127aad1b907d93cf601181da8a7f1a7c29f4f398c0e19d279bc62725353cce02a82409e4f422c32a4805900a193a784c05907d93c161a883ec852f0a5c81d4f03a27640ea780c7e922613bfe30f862316710d6e1ad83ec9dfb1f3c3f391309df701848824897808a225a77ac495092e310a774c63d0c353b962b982409dc711d498d8292920301144804ed18c761a32764c46f1d8f180c1474ec58cba) (ReplayFast.packedGroup 6 0xc7c309848e9f2f192c7cb4edb8b76176410d49479562125c5564505928e15bc2b98505250e0c841ee92e3017602e4a5682c903f20bec76d54ada5c602dc029808129573a74a4dc2852935520603380c72901459e0299166a93b2acc56c8495159150a63259429091e03341bf4edb9db6401c4e54bfd88a65252282c5730ade251c040862924be16ec2f385e90bae1764901821b004e527427580950cea03440b481b7004e4b9c5fe85050a7d2ff65fe8490a9532b642788ad2a9433c0454b4bfd810241dc2878bfd0592051c76d900727ee275c4a484a3139d527610d803525ce014c9718361017213a417d867502ca05a427490ad08964ca416884c90a323b6c6e7900713ae275427889dea00f401ca5046f78dee16daa4dc287006d523e2048440a8eb0b6c5025435808a2152a13c26103e94ff633d863517dd072e03181ca9a9335245a453fb8bea11b29fcc64f1fba1fbc59087b118294fb6317864f0fca1fbc81f87b11d2a25fc5ab8b5d16aa064c26a841d0a6526ce9fe89b3284e31e2882c15b0991407e0b081489fef134c26a8bbe9f9f19545f94f4b8caa1fbc3d88bc909aa14ac779c41d1779251e04e89470a9e497c2db82171fed373e7798fa71f9e373c7f98d591e95401e10181fd1b4d3fde9438053118a398e2749104992705640b8494785ae18a404884df02dd02462d28090927b28544a684a5141d055e0ab811102d924ae4958947092e24f260fc64b08ae0a1c30d40918b46024260ccc930cf5024631482d7012213a40b74c1189d240e401b811508f92dc624a8bba8597126c24b8bb481fb315460c8c1e8123175c2e986f70b62085c10a85c505ae153c314821d0bce17a40fa867509ca03f412081bb0ae60b2c0488b8318822c6c6088b710c961fd489882d90fce0ad439d93ec98233fdc6088bc6987713b478040918596171418a93f91fee217472d8fcd200e03641e383fb06320242165c5c505920b2c80584ed1e022f1c5f28bd328ee2eea18ace6320423f6c80f80d9078a0fc4048831506364de480d42cba7f631041658bc9187631729fdc27917fa402a9fcd48f17cd402e92d849108aa0dfa5fecd6f05750b2e7319021203e0f145e440fd89ca132c2f4808501260264119816b0aea476c1989203005203441659347029e12442e284ed293a03f478093f8859705e49a38bfd18823f347538fa51e92402c7be8dcd201204e4071852505952ff62768c4117f94d1e0a482d0992740ac5ae84f116b51a0634092d1191613c46494ff797a62f1c19b8bba99132bec57c833715ed31ee5e98be517ba13c4a1a4c5d98920cdc6414c3b97923f74a3a83371641304672b93471fed2ff65fe8655189232346418c6b283a325a5fec7e70fde1e343d88bfd123e30d46298c1518f52ff66448c5d187614aa5fcc09d265d03f607e949a97134fec5c44b718fea0b6c5b8849716b12e0e5c18bfd1822125460f4b839706126c24b8bf8988331046248c83092a325a620cbd50936125c62040fd8d9252a44048bd30f1a03f2a54d02b16c51b263649250a94f1e34a44cbdf123e2f5260ccc192911526ea4d8c19294b2e8492887e70f1a247c5d154a39fe23f341818f48a9433e549ca8dbaa93f0b6c5b1549d9ade0aca60ccc1909e2307aa4dcc5529352dd65c78b7f17122dd4a0e8b92a9373c04a448c1ea9331d2440546c9a8e61f9c3c68b59123e2d6a07ec91f17b903ee07d80fd0c3502461d586c90121231602288c4a92f057c0b6549589be130aa49c2c30569524613d8b5ca91f2ef45e4947717a9523690e8b64a14f429c815548583ca422237bc2d70472165c2b981d1037652142a785bb0822021c1d382d70c5217640fa85a30b4a179c2f492910cea1dec11e84df09d2059c0b58093077a00a4019832d01a21bdc17b819124e51bde37b948b8c96123aa44cc0918323044a0e8bfc9a933f7464b46f78a9e18a414482c90c36051c31693f70dee3524a4389b2a8c313c46398c3928ee316a37bcb1b0dee5182a3bc41d28ed521e32887e70e7648745ae8b5b16ca3eb45ac4bad974a2e8c5d08fad1759521616b8629290713949325481818a0bec159547f812605caa3ec45b098951ee3289131169d51867ca8b0313c607945725357a8c23c049ab46f79b9a3d247d28f1d0dee3a9aa3cd133051951de19b84952041234e469867c9e033c046ba54759fba2ceaa39c2db0fad420e2729082a74b024c11e5357a6ae4e92a38c01b005201a41b383a48a4f071c293546fa15a25c2a36c977094e2c5aa35c28b08e521ce0228872a8d30b441594f25817602e417e4edb9b323b6c7b38f711ef6356479254678b3e2caaa32c2db060930b619f8c2ca7ab04149ea54638a0639fa94bc1c7252d483e34d850325391a5634a920e9fcf13949454f919fce39bc1128f90a88351041175461a8c2133c2688c50a8c331cc26b8c5aa8bf13b429f4c2d867630b221fc3391fe910de34a84e5087e1a22215c43708560342a2ec6a106214f5604481769a174f542b345578c8e186c2ab8d0aa8b31704a2c54538c42514a402c62f1009516e2698a3ca7cb18bc2e081c727c9516631081c70fbe51263dd909705260a34082860128921202a2bc331090551563948756a25f134c27892fd225e1f52a29c1c721c11d767f1891e8d931d7436454518d261a2aa27c69326dd))))) (q (q (q (ReplayFast.packedGroup 6 0x322c05b857523b6008402b817727f319b46e1cdc30bd217640ac816c971f4d4463c854f191602dc9fc866d171e51d42e285e90bb22174276923f010e51f40ea802702b12d4e57a918316a551f600d8158a8eb370c0d585b6971f19b463c80870a9e476c010801b1b8617142f485d910ba13b491f815982b22e3a9fcc54f191602dc314816f0b6e4fe48a7946180aa05daa12ca61243a29da9fccc8b016e15d48ed805702ed4d4606785d70a9e16dc96791db0042086a913cb071532285c0df948ca32f526c74c4fab82b651f274cc45326a13a2e8cb84c69cb7453c2db4def8caa529c3f34c73862a31ca6e1c5ef0b6e110405d821a817302e4a124c8b89d6137c335831509d213ac26f866b18e70aac63c8ed498b7396c1128fcc971f03ac0684a4d9872322c5268c7318b62e3c19b81e51f552e26134820a82af18a416a94830d420b5431490a502ad234e0238e9882af1a8416a862902ae19d218acf5118f20aae2eb91bb24bd055e27584df1d161a8416a80b70c52489c74b823d0622153c0ab82cd05560a94174861b062a175c6b785e901d64b0c95c43159a0a497c2028b9282af0b5411e81d10d420c4412d82d91d2e074c99a821d09d6137c26581bb0c5204ac15f912505fe05b406280b9019a055c0c88105088200dc14485970ae634142e285b1062a310458d84910fea0ca45c4862d04f6234a18ac5c5062a4fe45f28c5d28c239b46e18deea7f34fd43fa864f22061f9a9fbc18d02bd489e27584df1d1640c491392bf022e4f168a78d72a44f3a2c81884df0d420b5405b816d02be063418850318062489a6e1cdc320613a2e35082d50c523a2c33a53ad864200da9cac321268f46ec1de526da72a0ef28c3c3210ae93b568c3925e9d1702dc16a824109be13ac7458ed5230f153c76d9009804200d48ed4ed5816e0b5412084df09d6497c745d1e10a9e35cc8ed83bd004236be067821a9abb30fc7458daf1ab935ce2a785b70b76175c63cd1e10779318624b898898bb31746354c3f987e35cc09c8ed4987f04b40978d8e8d4b31e46308337187d0d862f48542816f02dc350862905aa429405b86a105aa1a948a884df09ca13ac5a78053250e0d8418f831124be35bc2484b4f8a9e15d2352c0b70d420b5431486a502d619d2352c0b70d420b54314900922a2137c2758b4f1d2e0c442b881490d4a0b32881c78d17aa2f7c5de910317912d3e02881d50aa62d3a8a8c6a105aa36d2804c0b70d420b54314905b0cea137c8a886150b6e47747d7c5d717270cb41de4b4fa2a201440ea80351f5e16ea0a7c4d51fba2d3c9fc40b7816e49640a74b7589d24a5207ec0fd18aa4f1416d8b9309e22dd239ec73d0519053e05b9187029e1a7c27285970a864024011805124160ea42ba526189da14f277fc6251dfd402621a92889e3b4eb49614ea79a86498412f81f4900306a432582f705923bc48048ff120063c746e68fcd1f4a0fcc06f88009367104c1bf414f829e137c8c380b70b2e18a42a785751ea2454475385b7188217142f3867502ca05a491f84ed02923c044d94ea780a20ed404f80bb25b60c8c26f91510b6e179c33a816502d24d1c753512f859626ca7ebc63724d93f3e0c88519019e0bea29bc2bb1831053e29b9187016e165c314854f0aea01447a883a71f5e13ac0a74681a2621fc43ad87e70f3a30643408b4713ee283c506912f14151f4e5488a8f1f5a2a32340c2db0cf22d6c5ac87d316b9053e02881bb03aa45442db85c50bce19d40b28169029e0b643408bad17551a067e787f50d022024408873b0f3a1d6c7eb828d0c062f749a08be49faf29cc5a389f29f9f31047e787f10eb60c1450b82691531053e2e281a9035a0aec1648ea7029e31044d98c1917053ebe04f80bd07793d462a7925f0b7606ac76d4537a30e02dc29b4ef99f5e3f5c6ec8f510fd63be2820c3bb24bd30663179131208230628c3c54f230d4e562078490a2274874889926ca60f05642625187816e15d411986f69d4f3a9c78e8dcd1f9a3e947a494a3230d320e6418fdd15fd320e42e8fdd09e22bf2529c62902de497a51cc045056a2152516c62f260e4942512ca5309e2293250eca1f09e2287205bc597016d2566324949b0c351ebe5a88ee319051416077817d21d102de282821d22ce02dc2b7c69f07a713942a140b78ae615bc282821d0662022405b83a7250e0c841ee92e301764e5416481f9056a285c32e90ad07a6256452989f3144a28b451c86250b8613543d743d3a2621f9c3be83d2a72b0874a5643d39412283c2e184d507a54136a3a89f6816f02dc274862924be05bc0b48928816f02dc8ee5007a93e2eaa05bc0b7059215cc97382b5142a0b2497382f705964fda364c6c92949323676d925e856b401c6cc93951ecd02de15a808100a6141410e835725c602dc2b7834d295530966358c2516a229746468625209952c62269494856b1414a5882b4a96706fc10254b1843a39e48ee54af85962dc65e98b7117c90b2e1658bcd09422ec27b4c6550fce1e3442e8f6928532f3448f8bd69ed313c47b48bca856b0ad402985050ade0874191809f0696497c2dd9379249e407e0c88490864702ec05c82fa856b014c19184eb06960204325901f05a25204a4d82b4a03f0aec80f8619232a50a2191c62900a60d84191864b06490c8e02983610646) (ReplayFast.packedGroup 6 0xe6e0df8269120e465c5b143618462322c0a783150a9e0d842ba853f2762396a1b0c23106ba0d340ab814f0c52231464583152632153c1b0839b0a7e497c1e7862f0c9e1fc43ad89e304d251948cb8ae48a7f17a442e43cf8c5e193c3f8875b118a0e6c3f387e5207e1df498c83a7120206fc64383cf05b6465c4fb43cf8b8642fc18284ed044a14fc20c83ce920318bc89a810524f90e6e57a862f0c9e1f9c39d8a05037e0a34a528b5286c32a1c46293190d3e272c54483610736465c364439b8c5e193c3f8875b0fda1dc43eb83050b8a080c2f7841907350d86317864f0fce1cec98c919728490c562a7869f12be15d49ca836124bd08c62a7814f016e08c42ba8315086a41c218ac14f19160c544af4231829e322c05b8331100210d483a83a7076a240454b8b0517a62f7450a84cf1ec606fc1188ee2920310d434f85ef10bb1714a2f885c9003053c34f8c8b18e60c5634f815989f614f20a7c597029e322c05b854f184a15d4569814f02ae056484e854f184a15d48188c8b0c5224043369293062a021c8f09291089a4ec401b8481229e41e40b185b70bd22002480c54f120230960ac814f06620d5c6128bf31b5e2f245f38dc3074e52c42768f4a9b8719543f3877d0b86135477983cc9b5f2b8c55f8adb13be2ad432a841d0fda1dc41cd806d28dd30960ab814f02b20d5c6b993b9041a31e46d78c2515c536be30f86550fd22a643ef85c3179131e632f8bde98b70d34227848082b3165c0ac4c0198022f5c2688bc29803133426a8bc09473174c2db4537804e019c0ea8a3882b3053c64580b70a9e300429b909b0a9e053c0ab80b70c52316c2ba90311ea2257c04391e1252211341dc93b1006e453c83c85b70bd217640ac880098b714dc0ab8bab18f2497c7a885e917ca316c54b4c7b97562f9462d94a9294131e619883a7152e2f9432e8bbb160a2f1c20e86250b8613548854c5b977628545828bc7083a506a54eca9d0cda4e5229bc54f029e322c05b853718030d5c9348ad387da17a42db914f0896437a29bc54f029e322c29b8575252a257e7a88d7318f206ac6d749018aea053c645862912bd14de0a7854f15a624048ee925f191a4b9c2e281b710ba1f5c27682d9296214da480c157016e322c0a788c512022b4c600866d272a0ee4226808706ba0d342a78157016e18a42b98c5b0b6e17142f485d910ba13b40ac84c498b7021c2d88c7b190e316c57f81bf141d321e57c81bf1411316e30f8c5a98f742b48cb82d105ee4fb47bf86791ef5316e2e1940e9803055c05b8c8b029e24042b98c0102ee04641688c5a980305dc08c82d11ef92a7654e8d7295a70cc405b81571916053c48092510fce1fa430f865d15a60e9c92f85c510ba13b4a588c010fbe170c5cf4ad38efa2e7c5d28b9d09aa4fca54ecc79019e033410d803102be05ca480c54f0c5224042ba8a9d0cda4a5418a4a9d82de16dc8a78a25823a05da4afc6750bce16dc8a78905823a120a480d2510fda1dc4198890106ba0d344af88730a9e477492f80850b8a24143eb495fa4a21fb43b8833112020d741a688730a9e021c482895f15212416364949b1209257e75a90ad12b9241674e86c892032a7454d89cd154610741cd806d215a257a340c66d02ed088e08b805a829f053c1118bf28463054499042238a9e322c05b86291b861a04111857307da17a48dc85b704622402111cdc30a9e15d4645814f0b2e055c05b8629074e0ed41eb89050cda28942f785b102da04141118ac915b22b4c5598c871f8928961da854f0aea0cc40a88c7a920b0ed40b785b725ce05cc676893b01f24fdc51282c9052a2a5c4828ef8944b0ad45128dce9b87165c2a7814f191602dc6e181051a9206ec7a88055278a453c1dc85b70b8a17a42ec8e4f247e13b49fe88090e760a4c5824d498a9e352476a4dc39916153c0a780b71b863d440bb866d055631cca3a85e90bb205b4727c0872136056271dcfe91ffa19e47ff4dc39916153c0a7909b016e3b545c78087004205dc33682ab1b8631ca6a4c57500ae2e3a482cf910cf224125d6c08727592e3e8c391da94ef465c913422394ee3f0c72a82231ef129de53b821f044a393a53bce3b04423dba482cf8f1cda08947f246c985b629da1adc15f01f224ea0a7cc8b016e053c1ad8681a4be17a41f4435b829e19543f3878d0a9e322c05b83b506b61a04364948906620fb42ba85e9120216da364c3b50f1a08c42f483ed06625222340c35b0cda165c948814f076a055c64580b70d9224142e285e910ba0fb42768680920b153c2f785b707ae15d4480d14f00aa05b23e9c4d30a651b261ad85972522053c1da8157191602dc67682310b8a17a41f6868186621b247b4844324e508c633683b50a9e17bc2db83d70aea40c411880cb02bd0d6e2cb814f076a055c32a87e70a9e322c05b862902de46e42db83ed06b60cc4a5386550fce1e341da833112024b9c94883b302e6021c1d3815119da2eb43e9868129363d6c9fb82ba92032404022891f1209053e0a78035004647840ea8ed4829f322c314814f24be05bc9498ed4829f19543f3873b0b2e153c64580b70c524d4463c8b8f28fa06eca46866d28ea17a42ec8bc9244e528ca528d49029e13b491f54a584f23a62a51d09d010e0562a46c16f02ee16dc02a914ea8fb427463c80870a9e)) (q (ReplayFast.packedGroup 6 0x1ca644c575106d24ae361807091f313542df93b491e336444788e8d02663a02478c12f02723b5a45ac4d3238d20a631e88d911e223ac2528497191220a432188b4905323e48568828916b236447888eb094a125c32592c309da24ac9d788b5215a208a495c92b215a20fa478c8f10c7a23aa478c76f11e135ae26a87ce8a631fc43ad87ef0f6206542988d4981ce0c22478cc891182192c321862d0c9e1f9481f88ad1d2a23c2694c3a70b69325e8d88836991b13a48494c8b89ce11ea644c0c90c860314961851905aa181c26f924a990f190c0348d6a990740aca4c908898f7019c30b860f057131ce6d3857f1b9131ae2ea925e98bb0af430c848e989319b41204715833e1c5469a4c2587e63ac23f9c12d0fe50dbe04e836e983313a491c4b8f8d364a72400c69110010e6e26c839a96e3137c7d54b538cba31e2569c62521792a7631f869b28852076312881c94ef04c48ae41a58c42069252ec06122011c3e030870e94a70e4402080708e271c4c361806f000e07aa526c1331d620e2c2c78123002a001490c4a1d8c424e0a4e2c623233d257e31092ec927b139497f485d89a21f7a40cc4e125fd200631d868904c63b423d7d13b0ca117762ee923a8a0f141c9ba46f785de0bb406846a589e21f522f3c5b71cf2165229bc081010e0faa264c48f136612321a5d49b1f2d0cb6308861302050aae04a83e8816f137c05b414f899e4c8a05bd4950992142c0c780d0812323140a780b705ae200412081d10122481c0e980fd89d240e423d40918b2e053c16b80b7205203f40a782d7016e0244120815782ee05cc07c92be8123055c07e814f016e137c27289a10cd624f404880330bde4afc05c949681fb02dc0a7902f01f908c6143815e81fb18a405b814f05ae0aac12081d3047a06ac0428231213619d407e85e7143903f61558629029e0b5c33a80b7047a0854a41824103564b9c11881570a6e024494888190bda15cc196834b01fa31ac64b8c4918ba3fe21a5d2730c323a9a07ec2f701f90cb66768172855702dc0a782d7048206ec11e92e70462055c33584cb09be139449e853705560244019832d25224e542f780b9249e057c28c816d020a0d2c93980fd859203f21a5cc4118ba1eba07ec0fd1c7629347f984f10d4908c642e89c5029e07440e984eb05ae055c05b854f0dee08c4042834b118a00dc08892a690bb053c05b82d702ae2174120823d25ce02142b981d103a606ec3148215290619d42f3925f118a2874165895e943b4104229803702b604449bf810292bf4a4440c895f1a86192c15986191f9e124a4afc6550fce3154881862f074e0bdca43817319da322471d4819859205cc325905319da206242ec95f02ae137c0a789c50a6e132c26f84e510ba4a441d3862f02ae137c27281bb0cd6053c2a786f7012224f42f7832108aa0edc05c8519249e49cc71d9487191127160a780b713430b5c120495f89ca0b2c0ab84cb09be139405b814f05ae090442e895f059215440dd84e509be18a43258455120209e464185c509ca137c3358537252246ec2f784930172146242ecc4110b9257e0ab814f127b137c33593470a6d2406325941e90bb440c7e94801829e0b5c05b8ee48f1f4f5c15d45378122497a245c1190a7a05b425e847c879f1e3c7da414f8b2e053a18ac4a51899053e0a7869f19164a0c18a43618bb217ba18ac14f0d3e322c0ab862906c2520c18a931924fa4a5429f805702c60d341688d290a8614042a78537182248bc10c85d90b6d0c566458315029d0d860a7869f191605641b0439b89f648fa1b0c14f0d3e31ca1aed36516621344591414f86ba053c64580b706c2426c1cd835707d60fb4241847b010e047430a903924d206ac2f485b687370d74645814f16e20d86165835724090d760a7835d18822fcc9f88be686bb053c645836106ba4a54a57435d86c2055c0a78c8b0c52153c1cd9319089a49f41a6835d02320b441e781630992131494884ed0916426c5d5919705ee527c7f58dc51e8204fc1c689a089170b442a78f010b8a16dc973848a879f0d841cd8c8b14a60d3422680b7079e05ca245c573056a24f21e7cced09150e6e2a78361191602dc8668d491daa402497d83b9171e006c9fc929102ea33b4248436186c2153c4af857486c3055c64583610cda18a42a78d7312be4b9c9ca8c7324be32342e285e918f649ac780847702324b7c168864b056a306450e4361991602dc31486750bce2a7492f42318c523d520a7c14f016e0d84118843506ae41c2118c36102ae08c484e814f191602dc18a853f05a20e6c1e78ae314ba31245a889c5037e15cc6cc439b889a4c6431494830a9e15d42408f512762453c0b183b9073616da29fc11924f90f3e1b08c8b029e0c5411886290a9e14fc2ba8f51276247841e7453f8c520d341ae83cfa63219543f3873b213a29da1b0c231029e02dc400843520e241d419883b51bde2fca118c14f191602dc1188361086a0d5c1f643618462053c31494830a9e322c05b8315263211341b083310aea12047a893b1229e07540b183b90b6e009c1cdcd290bb217a4075850101a10d8611881571916053c18a8361079e2a5c9d881d5035a3d448f08b052762426c98c854f0c522eac50a839b1d32527a1e7c54f0c5215d41a6835d152e2c145d5909b263228541cd9197293d) (q (ReplayFast.packedGroup 6 0x4b9c13987d1843e37fa399c0e100e51c9e10f91988b9f52546fe80e70fa21d9c3d3840100ca09d42bb92e725b637fc12f92dd1c0a0b7e0c38df484eb0e2c20083748343091403e81a1043e1c9c88687530e661b5c2e782df04e9528e70d8dfaa9430aa470147d980fa1f62a4fd2ad1bed525e1008d30a92b34c40efc0e704aa08041c586a6833b091c03181df219606740d1821d212237faa46cdf901d605fc83b8e04a2ef37d49649176a913080c6fd548786063812a3ec57f062e10041bb5475873e33eaa37c2d7012605da954cb4725524faaa2fd45f1bc20e2c810545f87060e1c6f6545d887614eaa21c5290a423cb2a1cc96b284b170c4d4541f8b8216fc55f541b8b7e258aa07c49f094a31daa05cba728130b6c5af53fd97520b6c5b046c9950e1b2454c4f49890a121c8614ecf9e92361c09b8ecea00f401c5f953f9a0762e6288bc5470b092b8e5718adb092e2b2a739c137027a04fc7394ac98a1e4c1a554c0dd222d2a8e1fa91fa953f2a7c5518497155125be564896ea60f137c98353f38d2644fa9f8c4eb07cd3afe9f88ebf078e38329f8c3cb0782382a8dac0e1236a3d529f6c50f20d51e9631487a4a7c70fcc2948389084d4f5e67981a519814f2e1fb91faa78b0c641e08f550f061ddc1d54f5587823d5275ec6271d7947ee07091fa995b189c1648cac89ff1c1427f513da27a108a903c053240d173e12885cea77343a438793b1802a0dc21f2c0e907ca523a9d6c2db16b94e7e28c80bf01a14e5616d8b5493cb27949c08a20a723170c11653838cba2ef28b8c44b22e14dfe2729128a3cb139c1ab85369dd7020404291e49d173bac74a40c386a6481205fc0c3017e021c0418e8aa6fb139434a534387f24d0a9b2d16d02d94d4606080bf10da0bd29a3c087010a16ea7dcc1c31f7244c2991d29124160fa298cc03500660a22934c4e905aa4d626bbc4e706ae35dc93452ef8cca461a976c085010e47722a9c55303a249a28a4c50d2359023e8a4808ea5d32ce419f8b2ca5bf1ee494ad3910c0215a2949c5bf1a15475e07080df1a1d450e31992e9243906968a181a4968727b45a181c114d9474e02c91d706c926de2c289b70535293e9e58a4f15a91dfe2df83d50efe15b27f5c601051926de35c87cc8f2f3fac03845398ec61e5a233c6070c16123a0d2c467034912c60e08a6888cf04f409d8ca4834b06943138992834b25cc0d2862b1311069624d898508ce12c422f8469034a167c8e944b18cde44a2233c1050cde18a4338862b1362117c233849b092e267c4dc9293138244c43f3879d0a7213b427d89b7281612c229cc66f0c0e19a43058489074214e28cbc5c1232d4a4e33792fea5130dac24441a58a8e18c432881a50fce0a2c3dc8568a1bb43742b2527987260e5468e525b848e07aa92ac547261d48ee0708a52a47319bc33481910a79489e31987ae9deb14549ba4c8f98fa3bd4647520d8936483290ccc3d1dea30c2906c4a118ed481e314862b22bd474e24b849f137522e6303860b1171473e32482bca38b15542db51c38c7250e2899d1332965467e2aa85e10b6d429631582d72149465e0e38d0aa2bb49e492642af8c36165486182ae9b3f367c1c68f86a10f00848e242af84be0abc0f949bda10e49aa4aac597137225542ce89bd22ba25e48c3c1c31a1545762cb89b911b216fc4d385550bc23fcc6e186931cfe431c1d88191213e4ae21a5c34b006d453e2f09262a27f190c28b868ca2770cdc26b85bf238544d620b840f243d447e2298b92a227060c0bd8d6284e33a141018270a217112ca4551038c56136c33a4d7589e235d2086c0ef02fa0432880c673047943365498a610386272a85fc44b24b542f624b9254a1334ca4270908780ae11ea51cc5551471036611280d9210d41c639a8272a0a70f6c0279288a08310d49064ff38ba6487a778c6710cde05c2353c4010d4d3bae9cf900493bb29644f981c713b92d2e0df81c116952a067758aed037e2a02775c1c30382297a742c03f1fe536be742813f02663bc26b4cd69027e04cc7754d69a08235a26b2cd65027e36ba820c1351b8135966d081351ac940c61008712a05f00bc1b1502985aa05ca804d2df04353ffe20784bf26e13ff696f909084e345841384ff98b12186a7f9c20300dd3fae361879909513f9601d80709f9f1a8c27085429f87007c7e14fc580fa01ec7104fc380660d8a7d5c17d227e0482369c7610da53e5e16b8fe69f231a6c2a14f8f81ca474a7bfc1b104b207ca00bc011002e077a7b7c40307ee14aa150c06100c60a827a0c2a11e8201848e74f69876a48927b1c26103f1342e7b185f31a153d8e9f186509eb7037c9ef80729eab0fc42114f4b8c424bbc2f985f123353d0614e82a1030e446277cc6430d12143456cc40f0779184e30c861309192b2677c8969092e25924b7cac915b212644b74ef9894a127c5614ef389ce0fb22ebd1bb0bae16d2772c439223d3b763e4880c9daf0eec2614ed588ae123a768c2d328b93ac602c8bac97fb14345fe4ea78c6e444a746c63721321f5236cc05f0db13a062c892029cdb06243844e5b87fe4df272ac3f326f9393e042825901a138ee1fc831b06e106e610d81b90b6937be29181811d451b8e01e86e29b9f06240944dc58a9e16da6e1c5d50b6d36be0998edc9b230b64a044d7381be) (ReplayFast.packedGroup 6 0x1c4e70281251c1203b46fa87131b9e1bc43b686eb04a637f40c480611b62462435594a529851c4e1298dfd052a0494276819d1bee04040188d5103ed094e70082531a611bb62bf9497002d094ea5d8df5031204947048db10402005c2bf8e1304a60cb603e807f1bfe16c470542539bea36c40c480ed299a43a200bd22b002e0dda0cec151065a049476a4129824a38246fa80ed004a00ac09080d303c603447068409080a38443768e0a824b37d495987131bfa38046d894bb04a604a42bb8d3104021f646ff8df5024a0a647028295033a24ac03d8301293d24aea5d819d04ee003c6ad87348e27164409442539a6237d438994cd04a51c4e094859129a637f2129c0a7015e04a42bb8df51b6203b488c858f0e26094a211ce05257237fa094c03302520dfca54803302520dfc1c08df50832078c86c8e111a624b2449580af030637dc1cf8e0714a61b1c3c48423077e4da475f492b806634c496481e31bea03b488c892b0b1e0fdc3618e1314a651d470350d983c637d40c483f51a6224ae019812906fe0e046fa8db101da4b2488c90e90b1e000c49541299bea36c407683ef082610342038e111c1638340c4807f03c643a4a668d30824b37d46d880ed024a0fbc209840d080e38447058e0d031201fc0f186aa824b34c470094bb006604a41bf85771b624b24092858f2062094a094c1290b1e1b0c69890d91bfa38041d08e0d25924f2ea5d8a531d02381a86ccd310252163c36186ef21b20e046d88e010402439400381e8825337d409492b382fa37e2092cdf501da4b2409241299bea03b409452139b6203b401886ab052a07da8c5c8031bf14626a658df89ff332ec3238ff89b635374121803103e653746d88e1304ae533a8c0c38b1a6136c6a6e82430062462a551c6850b5e186a3a7c521154502ce02f852107ea078c3d98781208636c41df906b095602ca171ccbb1e9238440da8e13036237fc128807d07ee078c1718e811c0e34c402f8df52592062486a8a5285c710342de42a98cee37e40be829501a6380413081331c060aa470294b906060b8c3a7858d22364b6ca6042e1826605f400282e0a1e70fdc12b910ea1cb08046b94e558f521db470390e51caa3822872c3810a52078c8728e1107ea060421083bf1afa41aa872ce070a5243946988e13008204fc9e550e5870214a40f18419082a01a42c592031a6203ac703813f14a61b0c36387050f1236c4043948d20ee521c0cd4db183c610647058ebf07e210826bec4ab09ed0dce020831708020e142bb83730eda1b1c70080df259201c2680c0dd027e01c2387d2e71bf910a6387837084a716446fe41219a6204846808e0d072a383a090ce0f1b6237f46808e0d02420fd470881911c0a37d46fc818f2566462470483f11c16078c294813524261bc43c48429077e4fb2090c1211a6105e612981ee824337e46808e0d03c636c46fe812100f6000c0068df7031a37d470281331afa484a090cdb11bfa52dc6808e0d03c604846d88dfd02f2534c8c041e381ca37e2090cd31024236c46fe825303ce078c70292c921ca43ca090c5772312382406681212406381a090d2c91a0238346d88dfd00c605e40208a5329a21af40f286e70f6600340908df4a31337d46808e0d1bf20fcc0728a4d1a6134d614c8d349a0334c46808e05031a37e46fa92b32312535e2c78122a313340470281911c224b246fa818d256637e406e94d929b63824a6b8df700f636c46fe806302f2537c8c454d788060fec70994d71c15537e6d894dda96e37f2a6dcd011c0a06346fb807b032238446fa92c91b6237f40bc83ff03963802a6cc3810746381c0208d7d083d535e1938cfa9a0337d49648d00a9ab17a47094d019b6237f468094d384023802680cdb11bfa05e468080df1c0143968728074a9a34b246d88dfd00c605e487c807b1bee06348bb8e04a977038c6fc52d3849609da8a5c0df1d0943ce0c68df921e637d26d8cdb11bea452c70992d3297637e2a67d4a11c09531e2c881f4a5a737d46d88179019634c49648df901ba383c969858f0d8601d4037838d007e38249bb8dfaa297531c6fc8d311bea04cc8a554cd826637e26d8cdb1259234c2a65c0e31c0153262008e129b6336c46fc54c78196462a8a5cd3102f206a46fd803f298a531c702818d1bf237d495980dd2295531e6fc81b11bfe34c40d494c51bf600fc06e806f0d8a1cdc3ff8e0086eb1bc43b68374a9770a547bf8dff04a201f406581f3035237ec0fc8d31208a1004a5d4db19a6236c4a62cdfb04063802a61c0111bfe0ddc2bb92e69b6334c406e80cb03524ddc96d8e090aee163470984011b624abc70350f3a1e637daa60ce851bf552fe7bf807d1bfd52f614a81f2a977164470454b9849238021d5c3f106320eaaa5bc2471c0147162f48e0ca1f70ca41bf49cf9c260fdc0738577048637d4030818703de37f412c8dff25ba1e9c2e641ef830e018414c89cf221e1aac388801303dd273e006800f21f5178e12f94951bf908ee10685e32389087e11d821f0406273aa5ac3030f661bfc5548df4a95f091410f8272a95b04cc6fa5175848a087c8ba8270a95706046fc54a9874238320f5c01303d5529e0bf82490f65529603e824f221d083e192820ea333019c65d8e8500de37ec01c81a9008200dc1928e06a21b380410180e70496)))) (q (q (ReplayFast.packedGroup 6 0x1a41f78e01001237f412394bb1a6208040948e05257228e2016c0c11c2238040048dfd048e52ec6988201025238140588e0900d200b483b40c19c0200246fe8247297634c410081291c0a02c4704806902420fd420183fb1c1a384c7058263220d02c60588df4816752ac70840b1a56638040048dfd048e52ec0588e1308021bb2058d1c506d638040048dfd048e34c410094bb0242077c0f1838b07e6384c0598dff010a09740688df52566205405840b3a43600246fe807d07e634c41c58e01048e0804a5d80b180be4702004ce01297634c4004824304c209647098dff016238341fb80b31c120e2c0ec8dfb0b9e03042bb85cc818334c470094bb001209646ff825f1c0a02c470680b31c120e2c0ec8dfb039e36da059c0b30162383400482611c26033c70094bb1a623a042c88e0725220ab470540b3801209847098e010162383412c8dff00fa097c7028243018252ec698838103b237ec059838107ee52ec69882530352019c69880170072010401b8e07068e076a059ce010012090c12c8dff0162383403e80b31c1209d40d040b39a62164405981fb1c2106867038d31001209847098381016238341fb805f062e37d442c824e8163002412c8dff04c2384c70094bb1a6206841c081d91bf6380c1d083a31c12383c70383730161087e398918a83b300fc10180730d8a1cdca5741a18012096413081a11c1216449059291065616f20d0c00904b237fc1308e1303b2100412f8e051c0252ec698805f043e06846fd42759a62080c6fd821f83524aba0eccd311c0e0e1c0ec800904b237fc70082751b6e087c6fd42759a62002412c8dff04be38140e7c1cf1bf1094e16f86d883b3002412c8a388013019c09080091c1a441c705825303b23822129c0091c1a019c090840701a200bc2c883a1241507660048e0d00ce04841d381d91c22102472785e90b7107660048e0d1c0217a470994ab04960c6c1fc807f297634c402f910f0ece0ddc12594bb1a62017c91486bd0aee4b6c6fd92c91d0900267008d3104a638241f982a90aee1634709824b04ea00241018dfb0b9e1732004d4bb1a620b8401c8009008200fc3f18e071bf61dac2b981a90e6e45940ec42759a621af43b182748553094c7048e011a62048496d8dfb007e080c17086c50e6e44340fa82a926bd094e1298591024210549af442b9c0a0cb614c8df485c701041c891b485c30e2c39942b1a59243e2156c3fd07224f12059c39f1c0e383c1c08d31295602ca138d0c303e9078e7048dfd048e01940f183ef292a384c20884171c16384403f831b230209c2154ce130822382c20b8e1123020c6c03f806503c60fbc0d88dff048a09c6a5590ee84a70b8ca6341fb882632ec7008f491bea4b249e586bd0dce07ea127c1e304be09641308e051bfe384c0c3807d21e507ee0fb81f5052a097c09381871c09073e700824f00fa52b48d180dd00ce017c00b81cf040637eca5a81a91bea0fbc0fd82a900e2094c703805904e10aa61f78067002e00e40208e0704e32eb47408e0b07f238220fdc30303f5094e1c98e0e83f71b0c3828aa8839f52b48d182951c0252ec00b94a11c0a0c0c4288e03055a0a9c6fa919905c24b920cec2012976446c9648074830b381c0208395040246d470586c70f12103494892031caa37e2094cdf5030e45da058c4011c1e092ca5d838d016237fc03e81291bfa525c35341299c1e0e3487b8e051bea4b240c393b88163092ca5d80b125ce525c6fe412587424a44905832b0b6902c61c686a70e1d029e18f9474805737e469880a700563802053c0a7005b005c016801d005e021c70583f91c12162c1d0907e805700ac0908067024a37f2053cdf91a62380401583ef024203440948dfd033a381405382a9245e0a546fc83031a6200ac05783ef024232ec28c81cf1bee45643778751030a37fc2d78e99054e380a053ce05060634c40158133014e02c470d8dfb0b1a09c481b87d0839f32ec0e7419d9bf234c4094819d1bf9073e6768e0b07f238242c98f4903e9067609086870056528417f412980560484092c7eb1ab20a543868e04805709841318dfd1ab2381200bc121197600ac01280331bea0494704819d1bee03fc080801707de10041ff83f907e6384c7088e0b1c1a12fc1de85ad0c361a0c6768df9085609841318dfd1c0238146ac8d30802f37d46d880ed002e384c1968df91c0234c4099857c802f38040928e0904a637f42bf81291c22073c0fd8df51b62525c9598016839f094c6fe81251c1237d46d882b123121624709857f03de381412d8e011bfe525c2f181cf1c1a1c5c3b692d728fa382c8328e068b13094c6fe8df51b6203b4131825d1c0a37fc0c3829923090ac61298dfd025238440ce8df71bea36c407684bf1c1601fc8c482b11c26098c702818722e50ac60ce8df70252384425f8e0b0956094c6fe81251c1215fc1d6425384a606746fb810101fe3fe2129c2531c0252ec6fa825f1c0a061c12c8dff00fa484a129c19d1bee0404019801f004a00ac0188cbb03e607d42c4895883f70094015812101a6078c06884091c1904a601882531bfa1c4c12f94bd04a637f4389825f1bea06240928e09033a37dc08080ff1b6203b40188cbb1b9e1bc43b681290d5601f403f80111bfe382c1bb857703f616cc158861a825300c4094857703e9) (ReplayFast.packedGroup 6 0xd8c18f848e8e6742c414e47318c6644da392c719040d1c5e0e186c08e271434387c45324b91c363e391c28ddb1e34312946b0fb91b8e312865d0f9e1fec8d387570a460c1a369c04706861b4c04646c18c4a1f8433387bd0e861b0236cc5c1038e1ee439d86c19fd6159a355c5450be648242db46a780ea18547b4414380c2017c0a1468d8c4a34da341c4d324811a0616192f68bc7461c50345cfa34216ea2e5c4d5182916f615f8d428b1b0fcc526458982fa066220dc4a1083613cc9c645398dee4fcc2ee45018b1a3d8a215c6312229108e211842b146d13e658a84b9867e2c5a215ca2908460cdc5154423944e28a220ac5d51be10fbe1ff852306e214e4254437da35e1a321bbd06b068e0e921b9cbb503262e721a3c40507790cb61d091cc865737bc88e8d0085bf03c437142b180fe4d0a156c7df0bf21592154c69921890a46169910284eb1754130c64328a1094e27887aa847f16ec11f841126e5093e2809306849b00d410d825d19a508ee0e1819d0525087e320863b0b55084e109821f1b0a07fc797421f840607f46c142139e4636041008f2083f751042b341f38322431a0f7c7b90e760a442b341eb8d3e41220f1c69f2531077e59f89eb14d637ac5a041d98bb2479a0e7c33f106506c62fc90508347112c935910b08f6046c089837d2936348a0d0c2d702e1067699b8568830b063c0af4183934a269c24b89ac8243509c2db40c1a8be0e446f440b39b5e3b3a058c0e3219502a616d8b4680eb0ed42dd402d90523c72015c2d50621005e3358680802706340b6400f81ca4802006c0531759002600680091c0203ac12594d4801b00347008d310402003c6fe400d801a002407580131c1637e400b8e091bea34c40158dfd005a1af437390f1087a4a442bb81eb0245004e6fa83fd07f6004a016cdf9005637f46fa8d31026600240758e01001a005c70480d300de00b40028e0720ce15dca6b9030805700ac00480bb294637d469881331c0200ac00480d30176048474286c50e6e01d46ff87ff22ea381203ac6c50e6e1af43ba8e010056003400b8e090012034c81b90470aee384c96988030602381479286770b95003e700800d1a62003ca44402b801a0a540158dfd1bea34c46fc87eb1c0100ae14a80af1bea00240698d31001e37ec6fc8e0102664e1474240179bea0fcc20083ff1c1a004e709802b1c21003e0d48009017607d49bb858d29923822006c00d001e37f400994a11a62434ca6240139bea34c4a668df5256600340078dfd002637d400480d31a62017c87c8005007e29746fd82950181004e0048017024201f403f807b1bfe382c6fb81b12122057c25c946e801f37d469894cd001e00240698e0100260c04360800f0012034c698806f2436000c03a4013801e00346fa8013256601d67008df5039634c2009cdf50012034c698807d00f602a46ff8df7049a439a007d4d31a610036700800d1a62003c1018201016237ec0d48dfc801f00240698d3100be37d47028187001e443c38886eb00ea37f414c80b300264d9a03ac00d1a6201d401f8dfb018306a400480bb03e501d66fa8e05030e34c402f800901a6003c158402d9a62010403a400f801a38146fa8009017601f4001800f1bfe00b46fd81ab016201d435e90f10166386c6fe40b3853207a2058c009017634c410081f31bf901d600480d31a624b24037402d801a37d47028d31040600b46fe8299109100b6a5f800d9c0a3804016800d052a37d46988df906064502016cdf5030e00240698d3100be1ecc37f8df5030e34c46fc8e0106062aa2004c0b11c1200b400484130165002609080b11c1201a40ce8e05257237fc004802d1bea060c6fb808304760342004c0c11c1a02c47048d311c0200246fe82012976383c964839500ea480c0c2419d85be00b60608e0d005a02c470480691c0200246fe82471a620804a5d8121034637fc0ce8e0700820e440d086d90d7a01fc00790f11c1607a420692b9085506760d18dff010a0304706802d016238240348e01001237f41238d312976017c090831f033a443c03f8e0b081a4ae40688e0504ba273c0588e0900fe382c2069202833b068c6ff8085018238340588e0900d23804090819d039e0dfc95c80d11c0a09744e741cf9a62017c70094bb001237f412380b11c12103470582010826384496a873104ee0c040d18dff0242073c70281d90cee493a0ecce01001237f412394bb1a62017c01680b11c121034705807f0dbe1ea40608e0d0826384427c8e0e839f38040048dfd048e52ec698805f016238242068e0b0402104c70892d5043d068e0168e01001237f41238d312976017c0d192dd0e4a084a0cecd311c0200246fe83810339068602083910e65030690d80c11c1601fc0588e09080e00b40348e01001237f41238d31040252ec09081cf0fb2068421141cf9c0200246fe824729760304705807f1a62017c01680b11c1208042bb90671c0e010415841a1805a38040048dfd048e34c410094bb065a42d2060c0b11c1204a42bb80091c020304702802d1bfa091ca5d81ef1be903060588e09080e01a409092b9074228e4948402d816238240608e0d005a068470983fd1c1604a61d09290818303047088e01001237f412394bb1a6208040948e050162382403483f707e2384c705808720ed068609080b11c12)) (q (ReplayFast.packedGroup 6 0x4b640b64029909a00a405982c300d20bf44a088a70c0a0a62034c29900520bf4034806724a61f9c3ce88690922442c32580c708a60ea427689210886186449782bd099e12bc1d383c91ade16d2434c29924a61f9c3dc8deb0a8e1e3401480690922442c06384530792236430288691136227425e81cf204e4c8404e889885330a64471485580ce080c0fe8db28c0b00a446280b3058601a42a381c30c0a43cc2b383310b7e0e9421988ca8c0b1ef43f6925311d50f269bf88c485fb169446242998b3e2312014c0451182006c01383c91166215444b802910e607540df8269053100a602283c911660bf44878897008a00a442a429980ce3b6448382991ec900a605986590cae230402280690052006c9e982d707524b0c24784ed0c0a140c8258911288a06ec0e191db1215217632f885c907716fc6c145618b4a51c21e4d18f01650bf679180b2829716fc2a391fe818f01a4a4540b385fa031c059814b029a20f441783c909c21d346aa8925018620b41988c9710750f26059814b029a3afc41742b38c66353a0a5c14b01660534410414b8166031c4608a5d020a3a940a5882911b201a4033883d00ba158427683c90c5e18cc318883f104620ec1598c7b0d0e40321e4c4d32806193c3f387e50fde1e343ce903f0f6235fc41f8c871062197c222891f276a0cc41e48d5910591586269862300d224342498d3b1046110c229863304f6460c81d883103761f9c32f90bd0f9e1f74198856119113a960828ea49aff019c4028e9505b235fa752c067029620f4961850309da20fc4a282d905b635fe159882294bb031c0598a5d029a20f252ed2c309da01a41d4845d116a2364281814d00d2019c012801b023e20fc7528e9314ba20ec2bf8f00921b01a40338d7f24e50bf6059814d1055031e063906f2901031e46080c7018a16a483782fd223e167448682db213924360228067121a4a8c42a511f8b52476288ec2031b652976034806714ba403288ac4e12251444e02b941884bb16d42dd825d20113b8e3328ee28a730bcc9f942618a721bdc1304b43892e29a2527ca4f168510a6206911e86eb0bd480e82fe824f0dd40934011a77200442144e2980f201fc71444bb8976103c5c9510da07212021a5c9010695116622d8459006d440e1fb842686eb10041ba510180a2076a6bcc65d17e535868898d7902fa358287bc55d042e16da87ac45b020543ce2a381c30ad143bea06925ca1cf18ac8f54f2f9e5e41ca870c49b092e2ac286ccb4b1429434e95d90d193ea43160e081c314e9430e229848ca16f05b40bb84df27ed42d601e80dd027201ba429c07d048a443a3b2c8530eca38ea0fdc5c104d207040fd4abd957a31942e18adc957b17042df8abca1630ed490f509989e237fa83fc63509e242aa399c733060d41ee98d8888a0eb197c57e5049874e3fca818c44b2061411e321831f02360dfa818c47b221640c485f46d18c3e1b42818c31f136540be9ca8bbca04f125c4445019a93600dc2ae8e9c9ab716fc6ad5001803a40ba6c8c7ad0eae064c6c890b28d6f1adc7324d919b2214b26a3c411077904ee739813b026a351a7fcd17b05f53f9613182fa9f8b091c073923b04024f7a17cc6730cda101c17c4f598b7e1c5a7a4c2150b713cbe4d983a89dfb3bf43814f238c9a0b22790d06b1726123a78ec0590ae646a277ec6eb23553bd606a931495cb0b6c57242b98c2e0ae2767cbbf092e2f0a18ac49f0629269e4d38c2b0932266a4d3c495093a269a75fc82927853aaea058bec854717548a4411b8a2a0a8a089c113023600da6f3c17b1bcd28a62df8a289d0b05f48ac4e6d81ca4f8a732c4d326b5395631591709c9f0b548b74e0589ca3812429c3f910a50eae1e083aa9c371a8c94e42918d420a4229ac69324650f9629a83e49c2703547f24e11826239b2707c6431de9383603c8fc49c17112c84c47db8c461f6a53bc0ef14ed02de22980b69c131a649624e078c4a4382245c4e50915381633681589c0716fca154e018b823992395c5c10e55376e1768dda9bff134ca0e4dfd85a60902649c4df192537ee28d94469bf3133c97e4559850a15626fbc4d51d5535166a287089beb075c0ed81ab220137c61ce91cc9bd3015485b4de781ae06626efc22121a1373e0c692b89aff18446bf40c18182517c1c68389070a377a060c0c11b9e0e4c1c78de69b9f40641ca8ddc8183030480d4db1a54a400212fc25f03f136be18f90f49b07135419f849722b9356e30f87df276a1eec2f9928c9ab314ac2578419074e4fc26a8cf590ca934de3a4829c9a630b647684d23a4d20242288c51126e932ee8aa824081d7024c0754c15a76a193c2fc935c95530b5c9454a5d8b8a3c02529cdeb2696451a526c2d7251d28ae35182d5062528a626b931e944f187c77e49cf893650124d6c547238524ae31085470b7e41ec94648518a8e4a320f1c62b03c5212634f923c8ae3126c89d40c18182409a186c2d30d420c320d7c1af0ae245b240ac35f06ca014c83a40d983fa0362401c0b707722b2406847ffa0d219d41f282408fd718843118c308fc71694048472380fa1c8a3ecd3190651196e31f82c30d32196a15bc63f058237c4175859d056e0acc14294268fa31a4434042b9856e0ae412f82708f573cc477081331b4d1dd62a381ce8ed7112c935847b00ae) (q (ReplayFast.packedGroup 6 0x1c7c81a401b8036443222cc01b08b10d2e00d834a90e7006c80c4869803637a2089c01b0225200e00d880290cb006c6e745cf8036173a0d1c01b0345155e00d855683b3006c0ec42618036098242ac01b220d003600d800c841f006c107484d80363ac241fc01b12b120f600d939e81fb006c07e46f780361bda2eec01b0bb902de00d80b6906f006c5d6483380363042418c01b293520be00d8e62905b006c95c482b803645fa414c01b20ed034600d80d0806f006c01b4823803640e2398c0290e6120862ad9420902b133c26b8c288fff096c29a414f829e137c321850d1cfe4d4a288c01b05aa137c34985d5261219d430386090a2214d480e85b50dee12fc778947f2052414c2f7468f8baa1a4c34786890c22183c32284c5255a370a21bc01b0c8a355c17984368fd74a042fa93b48f772ee42ed91488f4b2874544476f89ae0cfc41d85f30bea4cfc4194695945249322b0c49f0ac114260e1854704f61abc7dd414f97621424313814f0d261fac82f8029176e2ecc544859d099e17045dc87df0f7637ac5034663a66e37aa2f1c2cb177514b65db8bbb151217042f18af687b3006c99a85d50cc634148428439085a0f6437b852d0b6914262848c3118661a545569197162d158e2b18fdc8d2b19040a7466380364c242ea86930c0e182429a86891b86175c2f7819104b645aa320c01b05ae1a4c82f930b2656182430385d50a6a175c10a85ef1dca1a22302c2d7013a0dbc0ba83a71f79179e7f985aa8ba315542f34509829e2edc5d98bbb099e142454485c10c0a0b2c2e84605829e10d427186948ba3514c57b45099766133c2228509176a0b5c97a45098d2610d404e93550a123ada2d0c2d509d63cda0a7c14f0b4218ec31386930baa14d493180670b4e436c16990f71a0a1ffc1f2916d1bc642da2d0c5a1175d169e12d81b909b63ff22d0cbb1029e2edc19f85bf09ae18ec2ea82af0a6a498c0c8806704b60bd45d98bb9088a3ab43df879308e641bc1618af702122612033d1f700ce370a0a7c14f175d0abe00d8e7f218e06442ed86410d2615547f98a39226a41ac26d83bd25723f842f382af00461e9433891690bdd14b63078534829f2edc5dd8bb1067e16fc5d98bb10baa14b40a7456194523f4a296d14d0595136e3088b93097647e2187c815211d0a8e34982a2858330cc6168c4283ab006c22c8ed7006d052630d813b8036468208fc33f17ed019e2ad8ad880532bdc0148bbb0bfa019c39d828d023e06fc503411f8cbe2ecc26f93830d22189c013867480cf1f140148bbb27061a4432f8bb30be217e46b6850d22920dac8a785c50b022ee2014c65f17664e0c2fe85f102762ec408f844d130a00a45da84a51106193c08287e708fe1df4198850d00cd04ee32f8bb30cc617ec2f8866108ba00a41658e070c9e06ec3f3878d08da0cc45a78bb7067e514c5d78a89013a3a7a098c4d925fd047e32f8bb30a7e2ec2033c65f176611349c186630cc252c492e83a7175e0f34022c419005b1a4c97840298cbe2ecc26c92ff2705009e16b8a88804b0d24645401b805a01149ee802d008a04ec44f813b00ce052400d8029005a39f401293d3023e04c474182c1004e16842d3888f114a24fc08481c31a9a39d409b8e908277019c01681311d0615dc2d4813a80cf052400d8029005a39f401293d3023e019c73b8c3e829300b40148e7d0c0904ee0228029005a0b049c941318ba200b2064cdab0afe3772013c02d0ba200b400d80271f2e0752063c5bf10b9031635090a480bb13b470d402d918a04c40168c87026220a49e188eb0ede0174014813b026200b418782bf0996236406288b7123618cc24b94030832031a062c05d005204c418782bf11b2052408288cf115a125c980405d818a0c3c09888290276132c46c82cd107a4f0c26d882f10620174275882d019220fc278862f1f5a3b141e194028193105401440c5861e04c4414813b0052009400d812b059a4f0c08f84db0a5a031417586730cd60c4401440c5913a236406480c50ac222a2296c13110524f0c09d84cb11b214b446745618a3213c4478452d8212471c47544db89be04ea187c1311052009400d830f02564f0c45d430f826220a409d86730cd6236401493c3029a2084417883d092e13ac26f882d10620c3c16c84db104640ec3f387e50f1a1d1448f8ebb067e4e6c2cd883689b700a406480c52712146448644af83fa32a214ccf270a5904ee01482d5026222e499e802c826344a421d84e309c21582063c0290baa3412033c0671cee3a6a059c4db24e900a60598029018e04c46d088551b8104c609880c704022132098c029279e0a62059c0271056006c25781da805320ac14c80290166009c4348865027604c2434c299018e019c109c2131ad204fc09a8d6503fa359a432d16d0b4e0b42415c299018e00a4022886511ee21a46c78d5d279e20ac0ff8f2a90d3236414c8029278e129431e909a90cb219401480b31f2e0b42432c299018e230443982691ad2361476681371e7d213614c80c700ce213409b8f7903fe3e62426c0671db207fc76f482b805202cc01292bf27a60b4214cc299005218162d4882a895f169c14c43c9a1e21af487242fd844e456a14cc02905a202ca063c0c705322192098ce731ac604c46a542998b5250d2063c0b30c9a00a4168406982e2) (ReplayFast.packedGroup 6 0x17fc239401b9aee0d5c2a981d3003535ae24d86948c0b222448f81050c09047e19c811e9ad33bac8b780d094db29a42698a6c9acf2bec2698afe990b0b5c04e8c849acb25dc24b89789ac7070c90e4d5d8caa1fc43ad87ed0e3a09a48a381bf041604e49ec4c3d8b4a24f40484a63840230f2454d38113ca070453145178a2e22a23f5c5c309ae0cdc3f54d59829e30d26abc0e502191dbe24b876e9a9f039c8814d4d81aa377a0d8c5f10361163606e858c9a971a8c1e94d3b89ca3e4208dc643023531160a78c44992f01ec7144c8d899a3562642c4d32045036612380d8834718ac0d1423f847e16da156c6210559200e02f90f88e2b018c38a476b8c7a1daa158c0650561094e266825285bf114c40141b18cc206c209ec13d05bd2b0e07194a6801f06040074727848a1c9a357c6250d5d251e4a3949c855319341544947928e43842508ac298af315c6424325864a015c1b346c99d56170436449b58936129c4da4c8b86760ce45df405b8136016a2abd2fb0aad255625084a712a923ae4758bcb099a2f32302c3310c09068608c84e903413226444927f21ae37e2643cb2b09ae2cda63dc66d047131be0ad839a98871d0c9f3440b93da125c4f443758812102c1ba4c3f9382260416d8998987b091c7ad41038c2a185c0814c338a2e46b2618c6330c622e5a616d21d16bd2fc69fe8bf098534dec62784d118dd246e5e784d7178922e645c891b18bd3046640849719292d165a28b369283503c4a0437b8c8e0dec9e04bfba8222ccc26b8b26975b11542474b73972a125c5c54b1f892e3b1258ed35901212b4e2259448959303a411e4ab380d214f6326853c95372f8426a8bc48fd729743f54a798e721d148444a5d8bf611b22abc4530aad02c681d87f10eb651cc201908b28ca060405848838c6609ec084849f110528d69998fd7025a422a517c33718cd26e6253849b13610af639d93e6846308c415e49619bf64e5c2678acc8bcb37148ee85e50779177e04b83e8818713a4061445788ae2582178c2f10bbe513a460c1111181267e27286a32125266e314854f183d25d60c8851882434b9c09049618c9613224acc18d1fc9253e21c842d01a101a634f8068928326e424b89b0927f0d1441948f98c5e197447c492f8b7e35aa492c4d90ce9248621d937c9237135c63b491188a62b220dcc1b90b71243e26984d7146924369db89ea92174aec4fa490785a632ea47bc62b089a186a23dc9bd006d10be217843d01a1044e27388f708fa11ec1a4811291ef139c227882302260d6424148f18472440411e48eb899e134c5eb401f803e026485b48e3893e126c4ba48d98c5e13342789402919f135c98843639c160d8c6aa48cb83220342462c2bf145513f627e83b9098523060ad90f4917313542698c4e913b0ba4068481586f6442a3fdcb17099e2c62086c12d02191e961548bba82b313840ac473189f6430a1eac69f086a138c2a142a985524cc41ea46bb8d42178e274862b0ce90f561ea82cb05520f545aa85e324a21f9481f814f176e2ec45da86bb05b2201435284ed1766137c91f91250ede2ebc995889c8d773b4444e45e3829e31146208b212306070c51743d585521a841ea80690a7b0b3451543d5855223040a78bb707aa0b647688a8927ca2bda1eacbb10e62139416a9251100a1f9c276877d0f1a4eec4248419175e16fc19f84d707aa4f5423a4373877616d2154c14f05522d542f188c1173a14f45da90ad130a0dcc2528f028a7b13a4319869f26522bdc082853d04f60a3c27686bb0e71178e0a782a916aa23045db8bb10ff6178c5da903b09a61f9c3d28af7234e22d42df810511711e9601487a48ff71a7c27287fb0b7e4a0c5d747fb89ca1a7c29e854309da13ec21a88150ff523060a78bbc91770b5c04e84eb02e522e69538bae916f1a8c01548b38d460c4a398c2cb177a017602e89448c0b13ac30242a9a05e2e720a7c14f09d20aa439885a10c761daa2c3c621261d0aa6398814f116618ec31582a90896383c29a82a521c620842c383a89167053c39882a90896306416345a78d2617542d38534915b096c033489f8d26226a398c7310d26053c44dc62b19191cc63988bba912f1a4c852473191361cc4349814f133e25d444b8961113e16fc4cd82d721cd227e8c3894e912f25d48cb899e8f770b6432192348e63225c398814f176e2eec34990a5151219943498af7176a071c266929b0f762eca398c8970d26053c8528731176e17045444731913e053c34990a509d204ac45b88ad08961cc445948b7829e1a4c8528ad3005222dc33387cf0e861f9c81d8ab324462c7a45bc0292596310a44fc14f0d26429444f8693176e170454d8a7915662ac42ea936f05b23ad244fc14f0d264294274812b113e22b422588b3094a2ed2459c0291566516458f489f829e2b4c4598693214a13a40148643089622dc44f94591d862c7a45bc02915365164584489f8052227c55848b38d2600a45fd8b73187a191444f45a78b4e019a456cc4321fa30f2454c51501a1229e6b288a71e5604dc76548a79aca3602175c2eb26a21bda452c105254d227e3e78d90913b2d54544927b15ed226e856814e91330b5c88448979032053a245d29b163901a6274848b1832046493885430a7a014c1f184bd00d109867078260911f07046f582690f82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10fc89887e717f6197450e443f8972154c89887e70f7217040e0843f1bd6197450e859f190d12e689887e70f7218bc5338a690b7e1a5441d849f118a256a0accfcd17da3f3432e862f15263ef4580913715363f3425c91310fce1cec3f486a31f9a187c2e58a3710ba056452445cb837e14f640b829289733ef448d8a26887719342d54425a66210921d6c4d50942172c20e833909e20f341d68396884b10ec7e6842513b236b432e913110f61f9c4e986d913ce27b43b789e8884b10ec7e68425097214f455d8a0318c62e048118b2e94070cfc3b78ff516922e5462187c08a7b2b6c55f876f159510967e6843b212644c43f3873b084a14f241dc83b067e293c2b6453da2621f9c39d9093152640bc5a1443b88763f3429e80690aa629144ef8a5b1476280c4fa833f213628fe99b938a8aa72764351865d22621f9c16a84e510f6274c9f289e913ce28a426b833f0aa6069433a49d393a2271c4e984d7271d21ee51b8a3f09ae3eea21dc43b0d46226a25ccb4d1732406456f443b89723f3421d84e510f62acc7fa8abb067e465c597487b950a2afc56586330d2a126c8948ab488772d345cc8adf18fe21ec24d8d4b0876311255dd19716752ace3de87ed0ca2465c579443f8f721b6421f856c89732acc7e691310fce1ee455d8c7727ca3fd49bf843f887e50bc591443f887e12e263bd1310fce1cec5a185c3144e2d0c26b8ecb27ce2cd255dd1310fce1cec55d8c77213942f619f856ca13b461c5138a6909ae299a55dcac51576135c7de8a269b5b277c52d919713e92d0e59493e716f52b1e25085ca884b31dc513440b849610920f7c1ef149e2d0c24b840b1b5a4f944e941ef8ada4a845a28c1122621f9c9f281ef08d22b1a5a1ca4f0382070c5a1509b93be296c91189f4836b06d42db509391724bbc5fd4c778b823f842df8c769f8f1a84015825f0af131de6b18a66989b313463b49d99f8e2762263c083010e131a73ad4391cea506a70bc2d52731136621d84d91c2d35de16b8d7694bb135c24d833714b9088e04c82229a5317146944a5d8c3e29743f3864f0be248c252ec78d14b942162868eaea0ef12ec2da44db8c36136c2da5053914224e46ce504b85aa0afc18942b98c2a0ae24dfc4a1094e26fa512c4e9144922ce15f88b2a07342b491b89789f9b40d47e68b4ea06b19343f1502f8b86289a814cbcb0212262a813ce4f05ae0b7c10a8238a047125c43d4ef5893611b243dc63310f64f9a6e2c5d51b89023e0478ef48ce719cc1205019837e450a7e6c5d50d2645247e64a5d94ba1f3a4dac69f1249268e4da8c35093e268a805d2e70af13f3680585ee9b9b37347be82031f99402e2f4906524bd400e24d891e8ddf46f43774fe5893e1a527f0c5bf0b8229ea7e3c5bf0b8227427decbc50b862a4a7ddc62f0cba44c489b87e713b228742df89d093b327642e18a369a8b06246a24dad990231fc6d68a449f6f41ac7f94dad9bd62b2a11fc217047d275e4eb84d313a524e645089391b593e662ea86930bde10bc2d54f918baa02127b2c22b28aa2d1a630d4550451287e2528c60915b17543498643115a09d250dca211432287c3b78a1a915b371c45686889eb7127c4c64f4583fa0a727a1c1c11c51052e19f814a9e7f09d42ea82ed05de3c9e2178d049e47197c5474ddb9bb64b3a3ffc7ff1b8d0b0662782c09de718848d24dc78d2617546e385349de34e749d34ee584b63b7e2db85b90ab60ef2289c513260d371e8f6868885c300fc17045458a8a491a633c50320150dcea0f8c66849b04ec1268036810b371c042813b06e600da76dc26304b616da76cc5f31c513b5e2a385828b4f1a4c2ea86430546169a766c6930baa169e2d386889d972e1426b8b7a9d7f134c5f04eb7974a134c5d04eb189ae2f32752c5bf0ccd3a6e5f393ad17493a462df85c115710aae27583b505560b7a633cc670b862b7a517ca2f18893a1e31092549cef10cc1a78ef2849f093c0684e1ba522386c731c035191d30562f88c149bf72d5c16d8b9e9b0f361c7318f429a6f115477449c58fc2271494087bd2699142e2ad824d849a142a647c55b1bf531f631b867d1a6e202a63ad219241a323a632c65d0cbe31d248cc9190b7e170455b4c4f9cee319463e4919958a170c627488797aa2e8416d8b5890ef2464443887698cb0cdc19d8c649cef0ce419d8c509ceb1704a124e7383b2371a731c3871e8938a6310919a9c370dfc9bc9291019e06e26fdcedb0b6937e632f8bdc8a170ecc2dd43b98772142a6f4d3f50ca131de63b833718bd313619c833b1899377e2aa8e54802f005c85b83108ba313a4275835e834f174c2e840f781ee069a280cf7f0a0237126eec1371dc1373e6d683851b55372e51c8dc50b55069e80181a71b99371e2db85b9010e04ea2bccdc727b615e46d04dc79f3244747b64db59b423e2c1c58f889b67015c1b24db1848e36c26c1cd831b6536c606f820104ef09dc8b0806e9b0b3f247e383871b75360e7d983871f6d066e06e819a90bf0e4c1c6921704063e0a1c1cdb107063a1c6e540f781ee372c1c48dc881ef0e3407b438390be0e0c6e34d818e32082a6bfc6230fc21ef419d85650bfe4a02398c64b0e6110de28184369aef137c6da4d6d8406200a606cc03067e3032156c6510fce1fa43dc82ac8aa71ee43c6856508e7) (ReplayFast.packedGroup 6 0x13ac2f485ed21ee29348528de303b605dc08b8514846b03fc2af809d05ae293410fc93b22a903fe07f8433046a193408882cf086a157c10f8a030fce17a46e58f7f03ae0ad44e586d913c508d685680ff0bd204442af864d086616ac2aa86dd046a087e2ea821f0ffe372a11acb5301fe10cc2af82a9086a280c3f3878d0626287450f41ef8c22185451b40ff8c9a03fc34f81ef046a179a0f7d37f01ff193408881ef059e00b450187e709d6157c1d785df118a23d451c843f0c564ef42258ddf0c8e06dc804824d06c2045407f866d02e110fe2af82a912d2044417b843f0d923fc2462c64d0bcf157c2d543af8c9a04440f782cf005a242c3a68a7483df157c0f782a9022200b417b864d0592075c2ef83af0942293c74d8f7a8bbf0ed42f343af822200b42af81d70c9a0b240f782a905ee280c3f3878d215a0c4c21f85df0d9223144e581c31ef507bea1b8111005a0bdc326855f0592075c2cf897903de17043648ae3153e3dec7f783af149d25e63268111059200b4485c55f03ae0bdc7f88f7d1b9a41344854969894e12844df897927ca25a24fac34907664fc249dc4eb01363c22415c4eb01363c12354c0d723c50c3e1da830e8a2f0ecc01b451585ae4afc0bb443f93ea0c4e4b0919705d72cf4a1f8b3283ab137c5b881d483431f7c9e48e288223068421f83d9087e1a5c0d084eb05aa19d43268313059a2b2c9a882ef05da145c28a82eb012a24ec0888ab28a2b145435445178d2e425441585170d53046c3544acb887e2aee34b802a95670a8c0af4a03a26219543288633140521a618a886883df157c9fa92cd03dd2a1608b944c94eb19344b79197093f359424f84a5166510fe0d086a120b229d421f802a94eb068435082d509d6492c303905b091913f627e8d26943f2a344bb8a8e887f064476d82fe875b05dc11985bb1f5e16da18ac0351e79060e32683150305093e50f8f5b17990686326855f0d42068402e930d00560bb4177851107590686350864d0abe093c02e8a491bc60a4401593f71d2e0684166424f8abe29d4350805d00560b641278a850b8a1fd421f883a950b378c16a90f703b6026402a8016849f378c16a933b0d42139445e91450c16182491089070bae00d487b8217012617642e7824f077925f64be8c6894eb157c5244a55a32e2a32524c1d700b928de3ff8dc2945717045304a03972a2dcc250874d16ed27de2e08f42907b0cc42b441b583ee4b9c0da43afa2621fc43ad89450a4a0c1a04bc3b509ba02fc22983af232a49740c789f707d2025c41e81d91e9127de2f58f49129d1a9e21a869f046b174c2f7415da64a10d434f84e3076a130c84783e900a6025c11a85ef0d4e173c0ae81d8918b29a44bb8a6a8bbf17048cb88c4898713741da90a30c16182426192250dba063c2ec81d9129e177a4fac6210f9e257c83a81c71e4527b66ba8d292681277e22689d38dba49742e28c3a92fb32543b78c8092ef0cec80149758cba2fb22a2cd550a8a3a7241fc555107d22b62df833f055917c615188ac855b187c15685f30be24c3a495c0e30219238e32f892a898b1854262487b894221ea462cec521a23d2a45bcc5f0b862b52459cbd701662f3243dc5bf10f5226e209897490f7356c19c8c1490772d2459d876f165d205e471946c8da317042df8a668d631b442f885fd0d611aee3138d3688af00cc22b44d98d3e136235bc6a1213d009622780248a13188486e401f85ae007a263c6250a11075626381d48d47125c35b44fd870e347a02ecfcd00ba1934984851104ea0bbc17683ad855e3e62174c2a3055d056613d89f680bb01741d6815905a613f417486bb087f2f2421f8a450ede29522a9c5bf179110fe2df918685d3056484186090d460b4c8ce8ed1087e175c10a82e91ad113f602e8fcd17d9093e97c84e509fa093a02ec1590d42429402e44b989ae12e202ec15900ba154c35091310fca40fc41d881718aa4f845df8497084a2f0241dc15900ba154c41d8c5527c22f0a41dc159102f4cd4813455382b20b4c35d81590aa6017499a86a122621f9481f8fcd12822f84212902717b1172e65b8d11040633ca2a9c159233a01743508fcd20963b4416c912504b60bfc3fa81a10b8a2f845088bcf0bde125c05c859f1f8d12e62df938e875b0eb40ac8fcd169a2cbc25c8b490ede031459d44b98d460eb47e68b4d165e16fc0ac889b16760cfc26b84b912fa127c6a844b985a622cc21fd08305a622dc11c825b24720bfa1d6c15900ba4cd435091310fca40fc85283ad16462c9c24b9027164a10966ba924511b10eb60ac84250d4242948ce821500ba393c89887ef0f621fb43b887e70efa1ee4317843f209612e43b783ad13d225dc58b84a50b3e402a25ccb331fca25e221fc6a100560b6417f87f5032217142f7832d0921017676882d900b910967e68b0082b33f340ac843f084a0dcc8cb918713bd10967e68159087e0dcc4fa8b2f218a10945a484d503623b6489b4425887e10945978a7513ea056425c806912fa154c88a8b208aa70ce4253942d08323f3a25cc4b9232e2a6225cc9f5167629d4597833f0ede3fd45a487bf0f2612e424f8a2b057e25f225cc4d7067e4fec34a443fa66210fa1d6c5bf10a20eb221fc42522621f9c32e81591f9a10fc9f284b913b2274a25cd3e5213a16fc545443f8972)) (q (ReplayFast.packedGroup 6 0x3e9c475890b1f4209167ca824b048a3ea42d88f929217022c7d183f511721e0c3bb8f9504963ea40458fa3014e0eac7ce48eb81163e8c7d383f51172369c798808b1f46200c06987ab00be1e143c0911b001e000c03848b99006022c7d180d3084d211e0538f9c9007022c7d18fa50f670e546d345ed87260e347ce8459814e3e7a045c08b0bd23ea2045c08b1f4902d63d58e128117034c0748e3f1e6202d47ce8da700760e4c68084590d7e1b2c7ca80bb1a9a022c7c9821d259d116622c86be816b3e541258da700be03a471f803b00f23cc406980b51f3e10047d2838d1a021af407687b288b31b2c7ca91391ecd03b60be8ee0816b0e7418f90671f2a092c6d380e91c7e00ec03c8f3119ee3e9409f84591dc202d41fe8fa107ae41945a584ab1e22455c2cb93b31d2502d60be831f01a602d4401857d056a03b456589bc88b3369c7988fa5027e3e54125805f01d238fc03c80d31f4e148c201818121d50d46348863b24c647b434542eb8f0234e205fcc9511d61c4c47585ed0fc6132c05f8c9505d6087428583b502b63fcc2d5843306a20c2c2e78459012a086405b45ed8b3a168c485894b192a0bac1df88b91d6e359c4b085ed0a8e37ac42381fa92834d2c6f548b9928225a417584cb22a222e48cb8bfa928325a432688eb05aa0bac10e8d0b191a1a849cc81d71216339c15f894119e5242e175821d1216293c2698af29a171a844b4811105aa17b43149056991b132c8a848e191c237aa4b4c4cb05aa3cdc69b496197a2134c5f1494b941e134c505420f813a3a7c0ad86dd21ee185c304860f041e09022f6cebf179d0bae64a89611a6e34fc6468d27013a0bac6ad86651a1625a4a1f42eb8cca17b41759187129517b62f68d5b837629322f6c6651a164a6c2f649698caa413c4b44d3f92c234dc6468d270cca359c69ed187141d25a633289690ad917b622985ec9a4f349c8198be09a4f134c6934d3797a6134c5f2445988b2441401b4d2985e2034222dc59b0121056e0ad845b1ed118fe31f94929a4f40cc5e74c959fee3ac45e1453785ae090411c80990a6d258631384cb0d323254554939912c1325616b8c8d951a134c54848478f821d0c9f5829304fe09a43ad871f168e451c105813902fe3624269884685df0bbc89f412f825e023a63bc66b28dd11ce3c9847298c719749d54c5d81ba43aa3cac1091dc61e5262ac5a3029d31162d1835e988700f48fd4b4b897e2b62465c40911952b7603e91f292df25bc56e8d8d0712363a56ec38b071a3d824b7cf5d1b160e547af4941893e25048cb896e94b302f435b83bc93bb277452c8b4b277e29ca52cca5916962b72364c64d0d9130ee16a86290d2e415a364c6c9163530560c8882c97af13a43b54b958c6e0a74a4c87d496ef09ec16d943a869b112c31e9259069a13225b9c1e527ce09a48994b7189a6042424c8d9108df1cec3c6828f0c0611ba5a9cdb51b3e0e541c48d9c9693365c5a2cf75071a3de25a1c5a30fc52cf66aa89a29667165c2d29290954b091c0fe8d3e93cb192c62e40d9833e03640fe925a8bbf177c4f28b11037e2a92593c69d00552bce56292e1166920be02982408ab3020404383e887672bcc7f983b3090300d4011882e87670ecc3248555268e3fcc274862b0c9a112c2ac861b107e0a1c08e8481109a0174593851585ae1452593c6490c5628e473c8ffd215a51a21d9c555268e3fcc1d9844b0c56437c41f4af3947218ac2258af31d72047408a85d314723dfc2aa93471fe600dc193900c95e7167c2af80ff0c56155422584e909023f0c84386470512186a571c1d70b4a06ae0d590912392075c13a8090916f3a4445b493b9276076a56ac62325692b2e243848520f12ace3f387e50f3a40fc4f6441f87e20f0482143ff8dce1d8c1ff93b1083d2a7e02080712476037479a4213842615e2542d04d142d29d61348f649273217c49c83851b7929b69b583bc946f02ec8f8493992723dd2512c25f1ec639ea50fce891b1a04bc7694a1d9cb234f41c38e569407017c0328dc893eb3bb409983871ddd016e08e805a93af189c348905e938b0cc464649bf93ea21ca4dec059006d25e6588819312f510fe4a783ec835306a421f492f8c4224ba4b4c3311d3d0f3e3bd8bf906620e9c1e7468d838e1a324adc65d153112c60e184b092971334a2d494985ae505a49fd2810bfe161a485c55f149e134c49f81c1121524fe4eb81c314d9243648693b7038229aa07ec9bd01f915ae310856a9217071c4f4456b867615aa3ffc7ff1292070c4ad435586aa03f2482c4e9023a444c23f4355823a0d5423f435186a2026c74f48c586762c8a419c49d1d81052e31084d702950d66012883306b224122fdc5c10bf5159621a830e89870b54542409785ae025c26143ad875a15922fdc1c71c51156e2ad8f2e8ad727142fc85fb267e15aa1d6c5fb075a1efa454d4431f19016e1ac805a8fff071c4a546db8c424442364d039094a405a2f6c64d16361b6c5a241a1838e18840d045e78b824d822efc55f115114de10b81d4875b1e4c732423f89d2046416b93ef0a7e30641aa861510460eb411f45158132289221fd4270bdd0ebe0ec8f2686c30cec19c8bfe86271834a41402f803a00bc1b28536846b1a4c2ea92f10a6a1a240c8894e81fb24fc07e40ff81fe157c11a809d05ae) (ReplayFast.packedGroup 6 0xec749800f1f4a03c40bd80e0815f0e9c6d380d500b33e947d0803b1d26369c01e87ab00b21d3c7d140599f4a00ec7498da7007a1eac001840500b202bc220838100e21af43b183a300063e947ce8e5b065a3e7a057c03b1d2600f43d583bf07b60f5c71f8f9d0726046202ccda700b2146c7d2803b1d2600f43d58f9d072611a43cb40599b4e01647b387ab000610d42f48f95056a3ea406f824b22961b1439b86b304e638fc10e92e280b30e8c01d800300b215cc2188435015e0d7c8009087104611f2057c3e1088213841af4015871202d47cf400f9f46036c01d8e9300861eac7d280af1f3a0e3c23488d3001e1b3400a92b6815f3e947d1803b1d26010c0a68fa1078a0fc43d980ae829b06ac05a8fa51f463cc4294814d1b4d06ae7d28fa300763a4c0218f9f07120fcc05783c51f420c8479883f300763a4c0218389015e0f147d083bf01b61eac2948e6d0f0e1c140cc8de703023c445a58fa6833700ec494803b0336014c1ee83210b4a0d9a0cdc929250d02d605a819b1b4d02d67d38381081a4a4401d8003035641ac25580b51f4611042cb932906bd02d601d8e930f560fd477080b51a8906ae1df83dd1c7e3b8401d8e930f56062438486e90d96364c798419b8702000c7d283951f4641941eb84bf0736523a0aac7f31dc104f601d8e930df6435a070cee11b4e037453b813d0df63e740aa84ab20c9027e03f83f1078241b2023c0411a0100ee67b80e1007638fc001804f008e00ec71f80e102d233dc0f54047917a027a01dc0e10a36011c7ce8da71e6200ec7d1814d072a3e920a6c0d50f56384c0ee86c309fe3e9a01dc14d1e22058c7988da7008e3e7402b80e11f4a035428d87ab000600ec0468f9f071a384c35f86c30d961c140cc8def02fe3e9c7cd840910ca3e4c0b9cd4d1f290236272839d1d062c746d7403b8076035467b83bf011a41a43678fa70e0a37ba0a6cf311b4e00ec06a80471f3a015c04480e109ca146c3d581511bce05cc38187010cda446c3658e13011a0efc1e98fa5071a3e7c83385971b5d011e02380d71e61011e0708ee1008e146c3d58da71e6205f42c48eb30e06446c709838103563e5208cce1301aa47f2070c11907021eac0708e3f1b4e3e540cd87f881c3038467b91ca81c33e8c7d282451b4e3e8c79880e11f4e05347ce8fa502320e043d581dd1c7e0584788817b1f1e1c0c375822083bb03943d5803b1c261afc36186cb0e0a02349608de7077e0b82070cee11f463e9408c83810f5606246d380e10dce44647988005065503861c080e107ea14848be414d9e623b840be8fa31f4a1eac7c787010d96234c71f81611dfa3c420a2c27b14f24cca08cc11926263e940a6912e82331eac0a28fa31f4a07743d982eb02322672175c1451f4609147d241dd87023e940a28fa308ba1eac0ee8f9f1b4e30943cc84a9048b14a47984221a3563b820eec39f24b10516001814503ba3e741108fa1063209148e6948f1f4e3e7c22e87ab1f4a0e141f78f30848b07741108fa107023e7418c845d0f5648140b58e3f008e0f1c1a187610d8e384c6d34221828a10140ee8b7509020ef20eec3a3028a000c6f88f9f1f4a11e402b87ab19ee02e451b88551f4246e496c8e3f0442369a0a2ccf7077e051401282451f3e101c42183e3069e015c23b83571c7e420487382d703ba3d9c3d58da71f2a0ad4112808e848b210c1eb8fa106ae0d3c7988fa5077e11747708245071a369a122c31b0f56053c1f78e3b0eca3e9c3b484ab081214642c7818f23563c42110c38d06360fe43da8e12828b139c33681448357087411082251f2606ac7b3419b843a08841128f9315c63d9a0a2ccf72371048e9868868815f036c89e808c81171bcc0a2400f87961b4a001c08b1f46000c7d38f310a4a3e546d3880301a602f477087ab0b121c0c37f870722360ffc3c48a9f1f3e353c7ce92030b163ea2001c08b1f46000c7ce87ab1b4e48ec35e86c30dce1c147d28ee1001e3e6c0c38f310a523a8a001c08b1f46000c1fb83f308b23ea2001cfa51b4e37740018da71dc2022c7d18f31001e1bc43c48d38801f3cc40be800f1006022c7d180d31d0a048c8d58295000a3c447508301015d000e7cd880301163e8c0698da71f2a3cc4181817f1f4a02bc001819a815f14a409f91791a01003e0458fa3001e02bc67b83f707e60fc47d48f9f1f4212142439362815f3e946d38f31027e022c7d1852923f63cc46d3808b1f460bac7d480af048a3e7a057c0af108d0bae00280031f4a369c798813f1f2a092c2be8ee08337017c56182ea815f3e946d38f31027e022c7d185291f2a003c4018a9f0d861b1c38287891a9e3ea445c80af03360c041818f9b0d0e350c79242e19e223ffc7d042458b1a3b82007c00f01163e8c7d380b58a4a3cc2007cfa7001e38fc7988da70302022c7d183f51006034c05e80b50f0a1e8c21083bf078a0f2c7d08f9d1afa4dc205ac803223602d2007c8eb1f3e3e9c0078fa11b4e022c7d18fa705c209147ce42e1883e1e0c3bb83aa848b3e8418d8f3103023e54032808b1f460fd440180d3048a3e4c42c8852848b014c7d0808b1f46091417082331a650b866d382b505c23d9a122c31b01163e8c1fa88030f69003e0458fa307ea200c06984271e6201940458fa307ea200c3c287810ece09146d1800e91d7))) (q (q (ReplayFast.packedGroup 6 0x2532155c5bf09aa1c5a144c7b903864a52133c4a3093a2f32128d07b266509163199406808718dc02142438aaa156a11bc4e906b107c630781f0839f03340e7401ba3ca006a110c18d2561086601f8d6c8423126c3f5401785aa005a102c4a511f107c630482b883bb0b5c6b441cf819e0dd20d6c499039e0cfc3ae41a38d4e16aa0cdc03f07922a920ccc78d0f3a01620cbc6290d26153c2ea84da82e749645e6415b817e289a0aac44b06a9046698c88208227044c08c85a917c9046608c859f0225046657f811302322a448cb815a82332f8c3188aff022604642d2815517c1046632887e70e761ee457f8113051a180408c815b8b4a2f8208cc1130ad208dc198931d1785044e507815b032e2f8c0b9815b17ca0464165819717c618c432787e70f1a044c46d80910a72383c17880d103324214a14419982322f345da88db06620cdc5e1894f21810466089815b17ca04640a6c1bb1f99046608c889702b60244089411995fe056c5f28bb5141e04640a6819717c6044c548819904d2348c5d241998c62193c3f3873b15224fac13c87ed0e3a081410581e100da26340cc85bd17490666318864f0fce1cec9f582790f1d006e273801a832f165c089414d82b62f9408c811316ba18cc32787e70e7605347e64173832e2bfa08cc11917ca056e2d1811282332ed425390ad1319044e46d8be102b604645f28173033226340cd82cb022618ac273802100620a14818910b217e068c2ab81f11136473a0cdcbe115fe056c08c8be5033604148cb92a71521066e0aa93d88333056c5f08aff02322f948cb8a91033219045f34199941e056c5da8be115fe04645f284a70caa1f9c3c6819909ce1ee40e18fb91fba041430094570ad104660ad85a1023106665e680bf067620ca08cc59d176a2f8457f815b02322e94507819917ce1f444c6806d0356275c548419997c606642739431033506ae0e182690db236020cdc54727a208ea0ccc65d0c4e2f3405f833b0bce2a4434c905e82b7283c57f815b16ba2ed45f0819b1785056e0cc8be5176a2f8457f8a0f21722f0c2df83390d322e940e1856d0f821c7c3a1829302b61a044c6415b80da04241058bcd04d213a40ad419b867216fc0e188631ac506665e18aff17c216fc69e4197832e2f945ae81e50592450c00181c30a022f820cbcbe516ba065c80c8a90832f2f945ae81e50c664c0c6988eba82e72bfc5da86210abe2d7431980ff17860acc32885bf14ba0ce408287e9179a207c156885d17c6300445986470aaa23dc7e19087051104665078aff01fe2f942ce8be30b5204620adcaa9152105560e18a0e829b06ec90e8afe82332d7431c81e52922070c2158be5027a1d1c3e2829d1dae0b64a1e8118827b1cec6b14119976a2d740f282d91d362bfca4881c302320c34162898d00da51e4103411995fe2a443318d62821b3f8c42840f19d3e113405981611ed103b64d6929f1d59039624886130b163692070c5a318790376200857f264d036e2e187de81af2a044f089c9038e27fa06ad0d314b62b7c0df8b4c80771ffc01d4025804a11ea05ad12122a902be0ca8d490fa502962228ab2811b11340ad89df21be04ea040c2f10a72253a03ac15b076a0c2c5fc82ab013604ec126821900e90166222860480a731cc6e8404ba06e08e2023cfcd0376450a021c26905b64e8201ec393072a3dcc8338f76807725ac4bd81bf12ad00562fe94328007000c798400f835a0a22001c003030200ec74987ab1dc21fcc375858f0e061b0c00780a5032e369c00a90b4801f000c770803b1d2603bc0078fa107f6060403f87ab21d203746d3401584ce3e52001c00f1f4200ec7498fa500060ff47d480151b4e00f468086bd0dce055200ac0431f49000e7d280031f520054021c5ed1b4d005600a8f9b02fe3e940078fa100fe00ec7498da7007a037402182491f29010e02f8046800700ec74980031c7e035c00a8f9b04ae05fc7d2800f1f4201fc6d3805f221e29dc770400380863e747d2804b1b4e014c0018395071a3e8c7cf916707c637c416b808c809700547cd825702fe3e940078fa100fe00ec7498da700be00f406e8047a1aa3402021c0151f36095c0bf8fa5001e3e8403f8da700be0e4c06e90d5008d00567d28fa7001e3e8401d8e930006064400a8409105a3e4c0218f9d009611a418c8da700be0e4c06e80470d7e446c3af8343078e38fc04088291f5203b456e40439b4e3e9c0c88003002a10244168f931f4a003c7d0807f00763a4c3d580dd008617b47d482510a0a3b82021c03b1d2600f47d3819100060054204882d1f263e9468086bf0d96010c0b98e3e80871af43908191000610244168f930102459c465821d0486084200acfa500763a4c3d58fa30a52310c6d3400f801e3e74798803b1d263e9400a8f1101e21eac8df86e50279003e007819b1c7d00560218fa31f4a003c71f80151f4e103c25f93731f3a00ec749846900963b8479885291aad00560218fa31f4a1eac2908f31030203940cc87070f1201647ce8015100d016607285210f5606040cc87070f120e3c4034043801e38fc0218fa7074e3cc46d380dd00b1010e1ed84bf031e2d2c019815e801f3e9401d8e930f56010c79880d7015e003c7d38405016a3c4425f90651f3a11a477080ef021a362428d83bf19da190c79040b59e62) (ReplayFast.packedGroup 6 0x372022c2170b823b0c32f8afd03da044c10b865509be1fbc3d8868f09da01142954217822612944b98497215a2bea0f6c415022107a6315912f1a2905c6173889c827700d40ed40f7863e4eca041c08309d20b5c0b8844b24ae0b5c06984e9215a020c482811502de01bc58e80c5214a0b3c16b933b02761e9407b88bb276503de190831f0b6a17ac07b41978fb20dfa041c92902c20b5c120811d022a020c0aa80370bc61a6406984e9163a0c520bdcef1143d05568a9824081a749641a982d726761d340aa821721ee176401a93a505bd00d601a855d042e034a0bac0990481030e06184e905ae2c740b7c2d709d24a2a0a4c0531685049e74b82a51da102de0ed931680df02dc0378287050a049c0438037064e442a093c06f0c2e16d427482d70c5605ba06ec0870a2d02de08e8515016d034e2db8d470b7502de0378287050a185c16b844b01a64c5c01b9271106e0c7c2dd821509d2429463b80b702e20a1c0c2927281a701bc14382850c2e034c16b844b09d211fc0ba8837046616ea069c06f050a0a1c041803709d2316c0ed406f9252192c74e81150a9e0b5c225862b02464c5c08e814880a70f040018e0f05464dc46354003805a169497683c1078a000c6e2400797fa4fda001c34f01d2034c2cb86450c520a54973827513360a8c0cb85d527ee0a942d38003043a03745038d8711ce361412582730e6a446c38881e903da001c02989f500dd037614a83c701ba36ec78c8f3b1f923b9c7e8817b0afe04cc09340dd940608041238d7b1ac237246e8807b01b90f1e5018a1d11ce361403c824b0402358406e8dc8878b165c70785a506fe2ccc2a8802d0bd216d21e0d2ed072f0bc429c894f00590d363338743052628540df8a96858b151c4fb42138a4622a20fcca3f244506b699b8eac82b306b497582c50426253485c81f90b420d341cb81090b4616a41e28159140e108c487826725790e5e1a683c517990d361e08bd70b320d320fcc5a904260e5c2d085a325d60b144a68a070946146c85c8bd706be108c518841d204217a451b859d078e40940fc8a4124163ecc2bf901a872f084c0d685a1072e134c97582c5129a042422e8a07094642e44fc827b0b46108c95e439789a64bac162894d08ba281c25183bf083a0cdc76087910ee20e5c62292eb140e0cdc1df82c5129a128c28d90b928ee17a451b859d204a07e4509857f1f6506b697582c50426253431382d50b42279c1e281130b3a168c2d489f117ae27bc50389e906be151c0d6947713d6137c8dc4365905e0d9212fc49d0f29084e2d08b270b3a4bac2d183c903ae42e412f82c5042606821e4d2eb0b52168c5eb863d0b3a0f1c16283c921b63b5424883cb02d64afc6fe43dd88a610a493643d38c721f0c3578585088643221e5c4e509be1a7459380171ade0f942f743c999f6482c68243c78c7a42e431387d917590f1616a862709ca46e46a543c18c7a49641cf93c0877b378c95f43ab9b06373c1c9838d1f610e762ee85ee86a339ec77283508237046c87d439b83fa366a1bac27b288a0b6c9d181fd17290d9e19d879486b3199c77983558e863faa170c5911b6d0ace134806d0326082c8549146849f151c2fd41a183c616744c885a3131e151c4b9894d03861a640d081130566265432e82ab130e13ac1278665017e1334950898b0f8249f43a18e42849f0acc4ca865d03c6189c4fb905d12b906860f185a9049e0b842718973130a0acc4ca865d05f2071c1aa85c1034241f408283310676120c4c4435585f226141aa8331067635544c442f985f2078a1aac55f05c20874285835508ba133c2b2898a86ab25cc9c587c10e861cbc3ad81c705c20efc0f185a1130622fc146894d04fe47a46c4914685c325cc4c281e30d36189c4c380e1131e0ce417084cb09ae13444c4898b20ba49f44ae8105117d0b864c3898501c2263c19c89730566265432e81e30bce0be2159c2b3127a044a159c1e30c760acc4c885350b460b644c7894d05c216844eb898306522572170c1e30baa498c27685a30b5226144c382a317ae262c6ff8988856716740f1c2b303c6263c02380908567078c2d2898e849f03844c741e39326011c4ca897327ca257489887e70f1a1cec12782b30cca078c4c4823706620cec3bd8433130908de4528ec683c7264c1278047132a25cc9f2895d05ae44c43f2903f104e078c0468113131635d42e290f7046d0ace4c982e112e5093e4c98973130e16fc1704047932625cc023898f0566093a1a7ce0f0a7234a2127d197252625743208986808f264c4b980471f9a06ec3f49097269d011e127897f12e6011c4c9424f932625cc1a7898b0262044c1aa89871f9a13540dd835912ba170c3588e07020a49f412743598c520b5c349939886ab0d3c389898a869f190c41382f1046a264c2cb89910c6219443f3878d01c2044c26686930cbe187c4c380db12ba03848528989049e169448f833713090d0e2a38d6303864ce2195c26903822382194c941168d0be64c28f9709ca189c2af859d12da25340eb87ff0c7a4bfc4b8865d0c6a4a2c17c8b53086a258c3b5835f0672366c42f8f8485f325b42af929105f24844901837f12ce41046aa83291cea259413c84450db50c6e0e18293047611cc3a0430d85aa4a2a175c2b312e50b868c3894c8573168c5db42b38386)) (q (ReplayFast.packedGroup 6 0x2ac05685b3000e415401985b10c4e01e42d1859d11ca16a409280cf098203e451b863d201103e631386dd25623ba2067c5a915c639e405c941302c60024067857f1cba394c71a90531ae23502067ce391c7a38c472083030bbd02b62d88076815716c405540a18b6202ac03c81130b6238dc2d880790a4639ba018c0310b6201ec03c80a11c5a02ae04d8076814301dc03d80790136387471585230225026e20283db01d216a422040778d3217ba018c07b00fa383478b807701363c54018811281370f6c2028edf0b6e137c262403180f601f4018407780f601f478b807b00fa3c3408985250bd23c52018c5251e19001e00385d524c5001e0678007006600c434380a11c1a3d4c348862700ee14342db8edf0aba13ac33a809b049a05a408140a19ea618ec313807b00f239e42d985b11cf606447fe882d0976025470f8e2f090a40347478e268063001c31d80330c4e00c42d892631cf612f47fe4031800e028433b8627015a02ac03c807d006212fc0c784bd030a4ac48718e1501f216b40048e511c661bbc3f940318c76189c03c807d2176498c400818d05ea130472482a526c5001e34880330c4e001c01880cf006601ec03f807d1e26096c2ea81b8819f18ec29a40a18d22189c018c16502ce19d2003c63b0c4e01fc03c807d1c9a325c00390bb1cf612f42d7825c800f01e403f807d1c9a325c8488031000d00ce313807f00f201f41a789490066033c7268c97014242ec93193f70442040455140a182be0d3c0678c9700f201fc03e8e4d0142397c1918864814301fc0678079069e0284735803306f639a2050c15f069e033c64b803300fe01e44ac8e5f092201fc03c8e1900fa393405085a90b5e0dfc30986ba81430284056807f00f215dc2c981791c89057e4a4834f019e00cc03c807f00fa393464b80cd02be0404958862703ea16bc77441f5a0e616d2067c033129207d406780cd1ea6104417d83c507620c821e2c03324c60d3c03d80791c5a38bc712837b8cf223ca0fac1f506a30b5ca0941f592922e4c8358fbf006725241a7863d006603340c78c9711763c82019c9490c7a0d3c313807b00f201f41e281f5081e2b6428c803326d604640c28e211c4616c41528e7a83eb18f4313807f00f201f47268c9702be4ac425e80310c3607d428c88970d220dec2a785af06a224dc47d88a312461a045b8883883eb01e403f80cf082e104c2aa81f511c90f164eb8519081e102499743c180f201f41618e4883eb15040fa8e44869f25241a78691013a0d4c852837b817e234446a807b00fe197c91687a10c421ff446643538b46237a1a7c8f305ae505c4998699214a02fc04e8113069e0d4c48b891d0c461fdc2df85a312610d4e46688d1213216a4463434f91aa1e6c03d807f096623ca190d06b0c4e18f442d849314da033426042a99f2e0aa218ace471ce215fc73342a982e60aa444a886b00f20384451859d11ca151c0fd884485533f9c1548b8f09da2a74907886f05cf230c45788f3282a213a154c82505ce21bc07082a885cf234470284e50d3649ac6aa816902c6150c8328c96855301e403e81090e56237a0b9c15911d9056e0c9927e80230124041815b0b7e0114024801102e62ac419c881f07662b5a0b9c15b0022157c15484d510f5056e02280ff1516020c024411f88a2113422780350a2a00da024c11302b61dbc008855f0552056c19d86a30bfe125c32a87e70f7215a408f87f10eb61fbc3d880bf015e1f943a284450c0603fc0228a8b16ae01240b982e7179105ce07f82db0fea106c9d784f528ca42242e284ed103643dc0ea891680930cec35185ff092e19543f387b90ad21e3423a80490fca1d1422384490c0617d407f82a115f204f498881bd119a3d0417381e7179202c49d7415b802203fc0ad8c2716f2128481d87e716f22c8c09e8a3082b7056c008855f0551056e05f887a823f02fc00880ff022219345c1815b02e62ffc5b38bf70b7e047c319841d103e193c60787e70efa41241e6417381fe04443b78b9e82b70044088864d170602fc07f8c03181a2f342df8d5080230b9c008817302b6167c18a415b8b7e46c419f815b17a90c560b9831500220b9c07f897d017e044c190876f170d0c862df82db0dc61dbc59b4173862a00442df82e7008a42b404184e924b20dec0b9926b0662041440f8ae1150625b45bb8a70862b00442df8111008a0c54041925906f60cc440f8aa6862b00441738111062a30843b78c12862b044418a862f002216fc2cf8c0f0a8e044407f855f161a464450d4315817e00442df8111067e207c58f859f1839004608880ff173e0b9c07f804502260044856808309d2258c55f8a7b24d6299c0828b768023044c173838101fe011405f859f00222e0463492530fce1cec5978d631475004607f8a8b177e03fc5ab93f5092e51cc2e290f724a21f9481f8e9509ea13b43f787b11ede0b6c35287f10eb61d143f687c901fe3c0c05794650326092c0ea8c59122e245486581e5222e004414d41d585ae137c29b914503a90b9e08880ff0be105ce07f804515722b5c748881f06620cfc0b94045808a465c583862f0b82197489b93e505ce044c26a84cd11262be40468afc85cf02fc02285c1232e289c5834045a32e044c02284d515f209ce07f82178c8a0bc4984823483db13ac9f883ed0136) (q (ReplayFast.packedGroup 6 0x2ec2013c0270abe193450381c3038204a458b856103462c52013c11b232e04f431584e5004e499208dc13d02520ecc08d413d8256157c0a7813d16422c5c40b8561162a10d40a68653163205740afc3b51cc60c3a0a6c55f029e2c8489887e70f72205c58b8029020a4a9c53285c10ada11ac761413d827a44c43f3885702122ec209ec12b0abe053c61a89a302124f62094c06f14c9046e8cb85c10915012e6db804a819f13e403fc339118901ee2e086c0807b2a84a118acc802b0564067867700fe157c2ce8015161e29ac0eb890d03be27ac3e082690e3e00f410540158252151c33b807f02b2033c486807b0b824a843df87c10f261d0c08d813d02560054a19893d0c0609ec13f8293171a2da44fe8e6503f60aac6c48a52827b046c067890d025201ec2e092a10f821d0c2af81d702b20b1c9118f7116d209a44fe411b827a41bc161867700fe0e042ce80cf121a04a403d85c125421f043a1828d04f2046c2af81d702b224f45d1814d04d22d140d5414d92a6128c523413d819e243403d855f03ae05647bc8ba304d2283203dc07b0cee033c09e89d5121a157c0eb807f20de0b0c4b3806d1b4104f633b807f20de0b0c4b384a3127a2b3203dc677019e2754486855f03ae04a42a3807f0b3a289453f813d0c7201ec0f287c50b0a0e347b6411b8d2218ec313811a825316745a08159019e19dc03f855f182e2b440e381d7149606ac134803d9ef200f45a4412583e639fa067c9d7019e00b2081c0eb073903c670793f3032e407a067c67700fe18ec2af8897020241bc07880cf0a6904061c0893d01f203a43488e7d0d020b5c4d085e91592055473d92ad26c9033e1c080ce81f31104a478f6a819f0b0c70782d7019e110407482411bc60ef485b40f197be18ec072c1591c11033e31d86270a064534072853a81870cec2fc8661075902b624e8366802b198400a407f97be01fc056814f0b522f72056c5a518aa30e2050c86d04c101fe03f8bb3014216945ec40a195fa2f048cb8a8f0b3e2f6c44b91b1067e2f2a03fc07f15fa2f648cb8641151d01fe2d28bb280fb0e04048407b83ca04f40e1872480f304242374077864e0cbc2ca40339996327c09b8cbe803706641e787ad2485001e003801b0fce194431888e50b2e00cc003801b0fce01dc32885f3226201e403e894303f6219a019c00700361f9c01986510c62239432a913100f601fc44594631102125c2508879102a21d203fc07f00fb001c00d87e70ca218c4472946300fa167c0a7407f800e006c3f380330ca218c44728655226201bc496849b0b3e244a03dc00700361f9c898807b11e6001c00d87e70ca218c4472859b000e006c3f386510c62239403f86550186518c4818497121101fe003801b0fce194431888e50bc2453403ec00700361f9c32a84a10936194431888e512aa42b45e6407b800e006c3f386510c622394898888b28c6166c440903d10e900ce00d87e7000e4cb4457401b91221ca4003807900fa006c4378e0111be02847e6401b815a00cc00d81bb00f6237c1ab8b4e80f700cc05680cf00370efc003845d0f3a1cec3dc807b00fe0a4c14681050c02180c2fb801b11be15a482883310cca03c425a88d4815b00cc39d88cd015a21bc07c921d00de22ba07cc00703763f3446f80cf8386213a056c729000e01e403e8e01019e053446f4033815a03e40808103119a00cc0dd8891076a1cec3dc828d11be180441e836e82072934466410181f240cc46640f981f2040443781bb0e5201dc03c807d045209a4050884482033f3400340ad8efa001c30f807f00f202b446884d70202040c7e688850b860f443e784190cba00b44a141038e5206ec067886e8203040c0dd81008207001c7e688de8203224400388d10e76233c146827911be001c32681d303a2078c01988c10b4a3e4404840cf80f201f49c840ad8efa02b446840ab8c9a116a03bc8c300ee001c05581112262105447940ab91be01dc003859724a6239203bc8c30fce01dc05580cf052203e646f872900f201f44378e010b8237cc11640cf91be23440038111082a1a843be8e170c16182405688f313a62332056c07f00f216fc93b40ab8fce4cc4019c79d00f601fc01940778fce01dc003864d082a1f8a050c86f0f3a1cec394807b00fe01e403e81bb045a0a3433285c30c06233425a8f51076a235203bc0770c521e7403d807f11e61a8407081130966385c46a40778e7601dc4378891115e4f9c42740778d2e1e7403d807f113e35dc019c8d1245a235200dc8cd00362342018c6211d49001e47681730552230c03b8031000e00cc03f811310de02840558f4706063f2a055c07900fa0b0c0d08891109e064c13481bf18c2451a050c07b00fe02ac78d82c301423c3a055c07f00fa02ac82a8fc104d2213a055c07f1fda0b0c7a680a18326068203bc031000e01ec03f807905ee230c47988af05b63c7c0508e5e806300cc01884ed00ee21bc00382e680ef00cc461886f022601dc3ab8699109e09a46368681104901de03c8729109e47a41a94031806201dc050c16702ca4a2a03bc03100ee028431e807900fa02ac725818d09821232055c0ad015622ba056c2db118502ae08983c100f201f446181a1032638ca050c00711e501de2d88077014200cc2d88e7900f2026c2ce88e502520c52050c0310142) (ReplayFast.packedGroup 6 0xfc675405780ae457a014c8970121006e278801a804f009c01440a58b821a32014c0291771009e2ce802680b31f3c333880903a100a601480a5177900a650380270d32046c313905f016e00a40798b088053009c2d18bb7016e016401480f31eb22fd2079c159004d02de01386990236189c50380b7028a009c34c811b0c4e417c01385a3176e016401487170b7e046c34c88fd1856001c079816f0d02309c4c289a7032601e408486f30eae1eb40a090b3015e4754299818705ba13cc0c24145804e168c5db8699023600a40a28b15214a052c58b414586a2009a079c0270c4e00a457387170b7e417c5b74007838618d404a81e504f60b6c0038ea7270e05140a78732800f0b6c13d86350a8e188496890a71012202c40881c9037a1cec3ee87490f8e1d6c2c0933301e63f5c183831d025a05f400341558c42199c3a187cf10121d1c31a8547103a40ac99982db1fae456c631814f81e617242e3812d0395046e503811b176e053c532805900520b120a7c0270b4601640148bb7049e2a2208dc5a3004d029662a802680b30164544802709962aa202cc05915ee009c2d18bb7140e37ac3e087430382132c1498b55014a0c345ce40a59bd61f043a193eb04f2009c19481ab14a60cac16c813903c218fc4c24059940e009c15c866506862bda013c1cf0f4a2eec0e7815f029e009c08d84eb04b600bc052852d05ae0554165805903d20ed410785eb17f1016605f8bbb008e1f9c3ce878d00b205fc6ac41e9817e011c3f3878d0e762c646178c37116a3214232823682ff02fc1df8bbb008e1fbc3d887e5207e1f9c3ce878d00b22e845e688ff09e235d493f88d9128a14c412b8f6f02fe06120abc44509e2271448f415589d60b5c04e905d149a05540ab8177022e48820abc2d103d102962758bbb008e1a8482c905b05aa029404e8dfd2096055a052cab5155a2ac44e980a5155d096e037852c82372eec0e7802702be011c3f38bb70052046c0378aab125e2ac208dcbbb039e009c02387e90fce2edc30f8029017e1f7c2df811b1629009e02387e7176e009c4c2806907aa2edc08d8af682bf011c3f38bb7029e087402285c10db2009c5908973144e01a458b87fb09ae2c5421a815e8093078402441cf81420242068c8970045025e933809680cf070c9ff871680930b6415d4023927a008c02480bf003a190c34985d50a6a1a2427680a11b8e096c0168a39083230c432887ef0f620a8c033843304c20342011c643127a1a4c2ea868909da028429a82f326120bc402387ef0f6202fc0e78bcd005a106421780230a55073e49e81cf092e044a0e7c6430d26175434484ed008e1fbc3d8893d017e00b420c80d18a56044a055c49b015502de272905c8143000c05d4095898e19841a1401d812a046400e4095803a30ec00e8fcd0a22376c86785e4803b1a5c177801d1492144400e8095082a028204ac2d5212a02541ad40238942053a00ec2d50a221a5c05b8abb05da0074303860f1e721a1482f85b5068e215401180931bea393a00ecabb05da02dc20a82d50a22073c1ec8035003a034402e829122da024c00b40bda11a195205bced1016e09d405e85dd1a090a466f1805c816f0b5499d401d803a02da13ac0eb0ded0986326914d18e906369a4836482d71a5c34586b70ded04a60c4818c800740cc09485730b4a04640708b431b8a09d410a802d0172000c17a4149808e37a2094c1490b46046416489a10b4a168c16b8b1d02d604a208ccb430d4235dc99a80530c52098463585d50232296212fc897017507468158e9508060b6c13d875b0e861ae41828307243a4224071818103a1097632f91f4849b071c03d40bb817631ac8f085d50d2609341ab8ef8849b37142a78ae30ae902ee05d85d51b8a1a4c13a805318664aaa05dcc6b1b8a03842d280bb169e093401640bba5da02ea126c3d7146e500410d415d808e1f9c30f87cf144e31e2055c4a1179901f6172875102b9011e03e804701c2194431891310156011c7f9824d04ba0f541ee425d8e623fcca4583d520d5093622a8327291502ae64c937f0ca218c432a9131188e51ec24d9197190201bc570407d808e1944316850728c6248463340478c9a011c126807d008e093432886312262097402380ab049909762d28c46849b093403786550ca218c4898825d0942097c2cf8ae1008a326212fcbb7008a2ad212ecc91008a2b6a126c6550ca218c4898864d1882167c6084047808e044c29c805305e2195432886312262125c2508d590b3e249c217802c846b08b45e740478caa193408984a5215a011a117ca89049a2a5c1178234849b0cec530855f219a196c12f81a0818712540618d7e846b126c438845d017e044c351876f0caa110c2228a8b0fde2a3c3d890ef00e908be5448871086e2a642b883d5151508b652a8afa845319941848305045e05fc35440bb84c202ec32185d5054608d496780672039001e00391d08443001c2054219800e31720fdc007043102c600380b083eb001c87541f3800e3d020efc0070e29074e00390ec83a3001c40d41cb800e15f20d1c0070395065e003936c831f001c77d418d800e43a20c2c0070da905e600386ac82e7001c36f4165800e1b5a0b1c007221d0576003912a8033001c00c414d800e432a09ec007208904a66a9814703c5046e0148baf0972))))) (q (q (q (ReplayFast.packedGroup 6 0x167402740c59f2e013a053c04f17be0054026409f8b46013a026c04d009f2f7404f8bdf0046097c5ec809f17ba2f7c011889704be029c40c804e814f027c5ee8bdf0046225c8cb8a8e813f029c04f40b784f60b6c28e8883092e3b24516908b28e620140838195080604a2053c00517ba02dc00888bd151e2f7405380b70022139434f8b5b17462bf40439222816f02dc5478bdd013e4f9457e409f8cee027a05bc083016d02f604e8e770b5502de00288bd000602dc5ec80bf17ba011c3f3878d0e7618bc32e8afd02262f2c11b8683092e32143018562816f000c5ee80470fce19745ec8afd178212e45e540b580ca1612053c0050d422f7405380b5022202dc02387e70f72417c06280f316621dd459240b7800a02da05ac005017a0b5406c80b501e72f740538111008e1f9c2af805d027606ec28a805510ae40a415f814681b300145ee80a702220b545a083b30d422cc482589730ac2415c59240bd800a2f7405380b78abe0b5452480b589d6492a053cbdd003a027e3f18bd8806316fc32e8ef306aa00c2043c739207e498474a40738ad6009a038cad1000e275202fc33b004d01662d4802680af055402c404f94d6011459f404d8b462f62020c1c306cd00fe0e08b88807318842df803120c6161c83e86b90c023d12019c7530f4e05cc0cb8063053500be0718181029900261f893c4800b119c004814109da18a433886690c4e18ac002859f074217bc2e2802f231a4b9c653823913ba008c02b402f800a18343388669005e0c4415d8cac805f00140048cb7074232d465285290cde19a42a18cab1952091c03181450bde00bc657838102821a1c13181911ade3284847813502fa027c659936919460bfc07a82951ff20c047d5402f873e0022002c009074200241cf80051a3e34b4020802f19e6172c171805f1a5500be68880090b3e0e04314866903ae06a410e8a631a050016004839f0cd217bc0a086290ce200140178039007e455403881d6805f00140d28009073e167c8eb86690bde05043148671005e1af4373804d03ae06a410e804f006601c402a915480e3021c1bc809d01260ddc28781d8806700cc6628cc91f8a330a026c005009a017e33485ef0b8a050427686290ce2189c2ea85b10472277402bcf0101a9013600281a500120e7c0a0866f1982333409b91ab19b64da40b083ec805f00241c086290c5601c409581370066333c1de80f3016d001633485ef0b8a00241cf866f07ce015c02681a50012475c1c086290c5600bc3c2911b000a01c4039812b00660ef408d405780120504276866f0c4e18ac05f84d925fe4d5a026c0090b3e182497385ba805f00248eb83810c5200bc0eb821d000a013c02680090702343c7aa8d0c809f00241c0804e800b00140208d091a3a33e468d8cd107e2091c09b81cb19bd013e6848a6319f101365318cfd1eaa33fa017c00923ae0e04313803f023601cc35e86e7009a057c0278f55005e33fc66b813f1d0a36c414a91931a25013e0048381023601cc36287370d7a43c43738cd519de33f409b91ab03361c9c69a8db119ba0a546838d1706024ab2026c0090702475c01f811b00e61af4878861d1a12327468e8cf919d6346c66883f1048e298c69a8137027a0bf40b7402f80120e048eb811b00e61b1c3c486bd21e218a4313815f1eaa33fc6788cd7048e298c69a819b026e05bc10e922713b900260268009005e009c02b838d072a061421a8d24809b00bc0138057072618a43158009009e10d41af8cd10282337c0be804d0bd23484125813701be104c30384fb1e42346c1fe81a3031e07ec67c829505c233aa027c669009d0026017802700ae181c334860b091e0024027c5ef014e49e2004c607005e18ac313860b004e015c24781a50c5231d458d839300120d7c1968cc701d222fc4a3804f01690026017802700ae181c315860b0282123c20481a50726017c6638cc507c646cc78e8e810aee00249eb405f805e009c02b83930c56189c0d2862918ea2c6c45f80bc80af3284655805f005e17a465c824b00c20504204860700ae146c27d8435194a3c84071813502fa32cc1fe81f480af00bc0d28c9f004e015c6578c9b0c52189c31580bf163631d40558c4f049a02f64a3804f013a02d631486711975013e338804f1e65015e01786290c0e18ac30581a5091e015c64f405f805e009c33485ef196a0e241c78cb1014e32ba017ccb7028218a43158467082600bc6888d1f06be481c18f91b3077e32f46d9934919b2332c0bf812f19e500be6888467004e0e446968141082619bc31486710c56017c0178435017a05ac94883db19da15dc2c88cbd1a06036405a8cf282d7009c1c88d2d00be17a4697824b077e18a43138d2b063216ac2bb8778817b17a40b5405f804e0e440a084670826017c276860719c217a46978cd9049604cc0be80bd0a3613ec7908d2b07fa086205ec6290c4e18ac62780bf017a31320c2c0270c5218ac1af818482d7181c0b580811d79061627e8393071a34620bfc591023505be06f8276825f0894097415f9a1e32ac1718d0c829f162c2d54145a3ae039c65541418c0e182c246411b82360504653820119c5050610184ae823732ac67281ff19e903ce1018d72816f339406f8071026e3332026ccab07263422004ccc301b2002201fc03f195e0134653403f8082) (ReplayFast.packedGroup 6 0xb5c0a240c181820e9401340f1875615e4829893910be0e141cd4005800a03c20c8c0050fb1063e002905c830f00141384123800a048a0c2c005107d05fe0028e1682df0014925416b800a26d20b1c00512690586002832482bf00147664155800a169a0a6c005124905160029398828300144cf413f800a22f209ec005069504de00281ea825f00147fe411b800a4022088c00520bd03ee00291de81ef001460f40f5800a2402079c0051d31036600280fa816f00148dc40b1800a19d2053c0050c3502467968f0b095a3ca203fc5b705a207c202dd29715e500a6020864d0052008c048405989ba0052014c0410c9a00a405d80908053010432680288083009400880270082193402c80a701fe0d7c06c91310fce1e3402d833b0ae225dc05b801480b7001401280590022016c45e80b080b719340138025014e036489887e50e8a1f9c39d805901fe0d7c02082cf0046016c008851b05b603cc03f82f71fd103ce16d862f243a4ccc0e48fd70d6a24ac3d740d980b2009405380ff06be008c0088b3d0caa1f9c5ea873b14522e044d7902d165d029e02c805b004e009405380ad800a22f400840a7814e02c407f849b1fc229740568fd28163008c5758b8b27ca29f2053c12b0c6603fc05380b11ad608d2058c6330ca21fc43f2903f0fce008c058833b103e2be436c81d1157d02c659186d9156d029e31986510fca1d143f88023283e2464368849b014d02b657486d914f5016e0128011015a02c407f805a8033204c00c405b8106382c637805a8163009c012804117420cec24d8011015a04c405880ff06be1a54605813105ee37ec80840b782620b3c17b8dfb1fd102c6317863316d902b601380250082005402c80231742126c4bb87930fde494481d8b6c80b300940088059023a045407f808300b735541b19087106e323a02cc02526520042012c041004e016c0128b6b1622016460d84a10106177c8c140598082009402d80271032193417b8eab215a0b3c0588998804b016c0128058814b17541994025800a190c22584e924d6495c9e08243091a045418f80f7268e186c4d98025036e467a02ccbed16be010402d82db014a02b413d80d921fe01648458297260a1f943f8812d016d0366856805a816f1d1405340ad82261b2484590ad12f102965af82db00820294326805b004e01a416782f7152602b44b980b1894e3fc2056c51b05b609ec954894d094e40ec46e827b05b61f9c3f287f10e7640fc3a2875b03a240ac74a824528ca0c1c2e385c9224e062413681f4814b020c02dc041004e016c5d380a51601029e14b827b0c660a843ad908b28e60b6c4028a2d28ca100c125818101c6357c0b140a58256029424d8bce814b008c75580590fce1f943f8873b0e8a1d6c616916305162d7c183830501c6008c31982451d760a840be8247179e2fb405b9473100a100c0fa407181c6053202dc0230082009c4dc805b169a010401389b900b625cc02080271372016c5768041004e26e402d802300b21f9481f87e70f1a01c4052908b1d2a064c2768113166a29bc10888491651029602080271372016c58840718082009c4dc805b1622001402080271372016c01180590fca40fc3f3878d2056422c74a85c5032613b487b81d5002a2cd4267891f033222f4626405b804601643f287450fce1cec02d80a5043a029c0388b85146a2e82053c0590fe21d6c3f28745207e1f9c39d8981106a30fc4cc8e95243a3aeca32824703fa02c2052c02300b618bc32e80590fce1cec3f8875b0fca40fc0528981106a30fc4d8896b13323a5490e83050fae3c0c0c0822704da0994201868303e9029601180590fe21d6c3f287450fce1cec0388ba1170a3f5c802812d266501c601180590fce1cec8168b5e80b7008c5cc89c1110631fa02cd25127f10106002804109d64d12020ca490222010400e8bec8083013c088864d00b2016c16690ff010649443f2903f004e0d7c7fd80411899016e013804f215a02ac0028027009e49443f2903f0fce1e3402c81110d42010470b8c5f179a273c00a4059813a0164261890680b319341668e96809f00148414041800a0b543508425273200560208015174501361c1802680830564027403d822602fc24a846c802b2bf4027804d002a2f7c32e804100b200f402b85c110fa1674038403d80b20104027804d002a2f7c01e812b121a03148539387288a3a9c071851f0302100c125806103e9016602d84cb00b1016e026804f002a2f7c020805700b616fc32e805909d624540038a3280b701342df804f155213ac2ce8c5880af1974312805680b32aa40274041809e00f432d8b5a807b01340d08041032600f4053865d0c4a02942e08059141a13a40e385c1228e2b4c3ac40598a36197405f9285147901060268113009e16740d0803d038e013c020805b01b202b402c40d998e237ac51e405b8f821d0c8148292808300f40e3944b0f821d0c29e403d8342013c02d803d0106013406c8bcd0b52009c52382670081036601e8083009e0b5c053865d034216a40138a0d09460aac02094131895031613d82db0e79027e2518026807b016c180803d159a027c0d0804f159e16a4013890d03ae128c795405b8602013c963809f018a068406c804f10fe2b3c2d48027121a075c4ea806d08ae368424e8ac117ae016c21a89be81b3)) (q (ReplayFast.packedGroup 6 0x10ec006c00d0b2e00242cf8024801b003401a8649009a01dc0d38fb71c0a0c4a03bc13f00190136353800d8b2e011c3f3873b006a00340268279001222941478b00809b00342e990b1002a00d414382851fe6037451c82790c32011c3f2903f0fce1cec3248597011a044c0978e790436167ca2780cb004e08c42508077084a19ac336804c80ef002456f93eb169901361438285016e444c0f6400d806a186402387e70c92165c004861f015a003451c85d3025e513c4ba8fbd0f9d003601a82d71fe6174c47a82850c3219242cb80af0cd6013400682a700ee05d40c2404da28a076a006c2d71fe623d401a8287050a09040498099001a20c419383b70b3e110402640af806a165c32480470fce1cec13c8127001202bc15382d71fe6174c14382850c3217bc8dd859f0b2211040748027048206ec091884d02260a340a389791b0d02be16b80b10ba615542ca84df1f6d02b62cb8096806b00d42aa8e5501e619240538443015a0f5408940ad8aaa005401180470b2e00245598bec806b15540798e550c92029c22180ad006a165c0118015008e15540ae88b715660dca01ac55501e6395407a8649014e23d401a813d0aaa03dc04c80af00ba005e02a8016815f02642cb80091852005422180470fce1e747f9859f074e10a41a3835f096a0544057811702d902be013864d05a20e0a056c55501e6192405385551fe61a7c2eb8b9280531d3401440ab80122a4c5d38d5d1601025e0048a9a811b00245088085810a193412f87e2810b008c81a401189da1c3c00a40098012020c0084009802202b4004813f0021002604680090376011c3f387b9010a03f40118bc90012021405f855f261a011c3f387b9037603f43f787b10f3a1e3439d808d0022193416b8113092e2be4988828d25be215c0f188c904f209fc13e8341066a04140bc86fd1912005426f88c1192605dc8a2946f046639ca042c0470fce00240dd80fe8013011c3f3878d0012009c042801512ee02343f4861f018e2efa042c009004e02346458011011a0b5c0b58085179a002401380ab09be157c02387e7012e0d7c01380b71fb6408420e8de1040628c2042c01105ae05ac05f8009004e02ac0a280470fce1e3419d8475020a31dc00882d71dd608e4008821505bd00269bf8023017e02340048a27010a461c52288ad14750216011883a8013023401180090aa616fc05e8a0915f2004416b81451dd6011c3f3873b0512070c7dc8331051a041413c8c9318ee23040ec90f704460212004c0230702023402387e90c3e00540638bc90c3e011c3f480b3018e1fc43ad87ef0f621f9c0468bbf15f228240898b9f1d9e3eb414480af001102f632680b30046023402387ef0f621f9c3c687e90c3e04c400a80bd018e060c444811f0212078a098c011011a193405982d1017e3bac09888ad02860b5c120823901260ad412c82de828702fc4a8931113cd04c632680b305a2008c008808d05ae2f342cf823925ce0ad4522894d040a28c205ec023002a319405e411f965e044c4b9815b161502f601180470fde1ec43f3808d17422f344978c53134a060c0ad40b3811a0174350801105a602342af80b3017a16fc08f814d02b9047e02387e7037602cc07fc0bd036224bc5e640bd811a2efa059c1bb0022023402387e70166009c05e833f0d420b4c0b784cb01fe008c59786a105a6011c3f2903f028a013c82580150226127c21240ff811a4c448258986817b1ee496f85690ada151c2df94668167004416980470fce1e343dc808d00ba06ec0b784cb191615a404b85ff1de9025e3dc92df0ada16fc591408d80224a9c008808d01fe011c3f381051ab6215a046c011027e004416b80ff008e1f9c2af8113016619dc99d80bd15f6023404b8014817b00442af864d017902ce089801101fe011c3f3855f0c9a02cc00a808d04e62cec05ec3b3017902ce32083b5013a0c2c08882d7115617ac107408d899a125c0cc40118abe004452480758d42011616a84eb016101062748163089a02cc2898169087d004603a8011023e0114020895b022624bc545407582aa004608f8045002201d4046839715310236984888c80eb047c00880410f3a1e3404684330e9a011c3f787b109d615640228113151a125c0ab80750029023608f80450022011c3f787b10c9a009c0898871045e2a1c2508a8d011a00540ad90ad03c5047e08f8011264a10dc21a850b26fe01043dc855f0262170436c8b07144e050c116830f099e00520a1d325086a142c9de88310a8904c699284350a1608bc54683b3277a386c41883a91d39047e9bf8027002201043dc8131023e1b641178a8b045a21441d98a94826304c4322815e8023157c00840418abe1f9c023801180824dfc008411f823e0ecc57c9115004e0ce48d88b02823f28ac57c811f16760cfc26b82ac823f289c26b822c80fb12949248eb518da064c0ad80e704920a640a1818b09de01f2004c00911b103f62df90bc80d316943a6861f002a03f408f8069135239d442e411f81fa005432f85a50e9a187c62b87df116e06dc73a40fd89d21d3408f803501f906de00a85a50e9a202c3cf8c19047e110c308861513da057c1b9415d8046005402387e90c3e21740ae8c2906ba133c9778a30835312c45e741a5866e009a0d1c6a10329066e63d821503b9065e16a816e832b) (q (ReplayFast.packedGroup 6 0x2aa4349811105ae16a42d1893d0bd203e40748e7b0ce632ec6f192bf003d010603e893d022600f402982f1002e16a4013863b0b46015449e8693012e075c03386810342128c05b80b309aa133400a88d70172272c4f18a09038e0204020904716a502e601e80170b4616a40138053012e1a4c02a8681034202dc0c980b914c2294c58140b9802e16a40138053007a025c349893d00aa168c0338681034218ec25180b70166133400a844d09d2070ca2487590f7642ca05bca9314222c040df82b28167064c05980b71606294c4f140b78db23642059d0cd12be3642033c0bf15f62f3c5e88a8d1416019c6f54097802e16a401385a300aa1a4c16b81111552225ca0b84cb177e2f3c5e888e300290216340803a80a7005c2d48027127a00f42d1845d017e044c0618693160218ec5b886810341005e03e821700fa005c029805501a202b402e8085001217f403f804d01ba4bca042c07d002e014c02a80d1127a00242a380cb1c5213540894017927a1a4c0018111112e065400480b3010a2f3403b8017012d0216349819501660444001800900aa03440a5805c807b00f404c841500f900f60ac80b7112e1a4c08885a9004e02141b082d7028a00545d084451552132c02a893d00fa02e45898b0b021a00f205cc0b91cca20cc340899681731e443de809197521dd45cf4085816e225c5d086930b52168c55485d10222009c31d893d1622306c0428495066e107481081010122266205bc5a300fa0adc5d3807d056e281449e81130172168c2d4807d05e20adc05b85d503720e9c2ef80271bee2a1c6f587bf0f821e4c3a193eb0526180c5cf81051cca13ac9358ba0817324f42d4807d05e20adc05b85d503720e9c9848027022637dc1cb8b0a816f01545d44085810a168c60240b196162cac574888f14cd019e3e0874300cd007600e85a313dd028619c80268127185483b40178556005a048cb71174d01f603e85a90c76015400280910d260df404981ef091d024e0c889b28123056403e408d84f6012203ec08d0c8201f2046c0bb00fa01542d58433005901f602e80a1001201f40128089838601fa03ec0090b7e015406893cd00fe00240128d630091015617490c7024a176c34985ef085a10e44168a38809f1074013402b800616fc0044013809e1a84088801300fa28dc05c8055209600ac08c81a30b560abc17f407d8d42004c08c808302220d7c2f7814f0181015635082d30106004c89780b103c6009c08c81110ba202dc6f0806d0049004e169816f09d6015403e84190b3e034407580ff042a046c08f80cd266a1a84015817105a605bc0098dfd0346005427580830112132c08c8009011a011c0e18445012a024c19f877e811b02bc2a3808d017a16fc2c3407d81d603fc10a811b019a4cd4350802b02e20b4c0b784eb01060464004859f01a217bc2e2805d0b7e03cc04880bd01da01f2048c0f30232002407580ff042a046c06686a100560b4c0b780131bfa13ac2f7805d0b62013c0898c15034600540b38083008e070c7018213012103ce169816f09d6015602e808301e6005a009c0eb01fe085408d86a10466045c02a8012823f4cd479f4013802600aa08dd335075d045e07f82330232241a07fc2d302de4cd408c823d0472014407f81a3027503fe02883df1bc6173a075c43d01d503d62cf80d081e7046400480f30f7a167c3ba80d081e70b4c35080f30cbe051400a40f3823200242df8ad4801300245f540dd8012436206dc009069903460048bee819700244ee40bd80124ba205bc009058102ce0048df8815f00246bc40ad80122af2055c009200d02660048baa812f0024628409380122dfa046c009165902160048c0880ff0024582407d80122bc203bc009167101a60048bf280bb00245e3404d80122a5a024c00916c5011e0048bd2808b00244774035801223a2014c00916a100960048a1480470024539401d801227ca00bca430013021401180090d4201140bf805d052204ec04c80168013008c16b800909d60274120946122a9003604e811105ae31242f5821e8013008c16b8025002a00a401a81132676002462b801d1eae3aac14a8ba7003a00340a487f10eb61fbc3d886f50c5e00244ba913709e2008c5e2807d158e263c013823f179e125c7d683c311b100d609f80228053002400e8bec804b002400e8bed004600340048be91602494c3f3873b005213b401281bb1d5e30b2014c00d00122fa492987e70e7600740118b0105ae251478082d91d56171487b8029051a09e415d92e711e100a601181bb004b0b5c0a284df077224440cd4023810a00340048be900460094042808d0012494c3f382bd1601008e042802300122d7a012c08500122a4a011c01d0c9a1f8c004802309d6065c02387f10eb61fb438e87e70e7602345808a93174e4fac5a38269296609e40244023803a00244ba8023008e1fa430f8bc51526246c06d402389d2065c326801d0fc6008c3a680248047193400e87e3008e1fa4046861f0052005401a91150226097443b8023001204ac03440358c9a00743f180248053193400e87e3004a193400e87e3001225d402387e7011a187c29f91150226025c3e780239cea1294055401d801a193400e802301a200a432280a10baa0bc405285ab03721d340af84bb0a7e046c03f4029804600a40688154804b) (ReplayFast.packedGroup 6 0x1c43ab87dd08861232038c30700e20c12087ce8b274601c60be8070805f1ae43a488110eb242ac183802f060904362a3827b05b618d4037829d172a06043a3874b0e921cec3e487591ac61614182806500e100360d9800c81bb037400640ad815a0032081c2db04f6511474a8b951d1a3a2c0e3880903ce05f4071873b2666449c6af9070820322fc07fc109034103e602f8a2e80fb01f400140f7808a033207ac04506bd03ce80f89e480b7016c58340b981e603d46e080b91fbd03d604980a51b7d03ce6de8fd901663f6a078cf8b01663e1a072c005142d02c6072805f01d5011e02380b08123011c04840ef808e2a12001caa9000503ae0238eaa81d3011c5f840e7808e177a072c047110d0386023924e81bb0b0c00140db8c7a000a06cc699000503460238a20819b011c5d040cb808e2862063c047180d030602382f6816f011c58940af808e2daa056c047058d029e0238a228143011c4e6409f808e2a9a04ec047184502660238a04811b011c57a408b808e2e9a03bc047175101ce00185a300e62b1203ac07d031d01ce03e8aa8801f01cc28d80bf00ee003c7548ef700ea4054077802501022bac08786e10dce1fcc708852f101e1f5203ac04700e901de007807702f625ca03bc003008e19dc891800c801f000c0238677001a003c03b912312e501fe012808080ef01cc0448076801f01cc007807f0113009404f407f801e01cc0238f6103262bd203bcded1ec204cc783407582560b1c006400f92e6000c00682c300e6016c80a800f13d216a4040400f8006003403982c300b640547a780750006196432b81af01b2003c05380c10ae6058483081d680eb375c7c082031fa901ce2b7811280d3170449f405d8006197416285a315d9016e0238ae515e90166001845d1a7602fa026c0b71f11011e0ac80028083011402d40358b3a000a014c05f063500962d480028047042403c808a8027004c0118dd5014a404a011c09301723762009d0111ba602cc807400da626000a004c06d0415001e2df800680070114001400781423a1a001c04700fe003408481e300fe01a40048003057e023400280af017e3bfc00980070fbe425c01a828c801b01fc0028003002602bc03480bf1dfe001c06d4009800a000c00980090fc6075a004c003002600140128069017e013401480230cba01640208009058a03d4006404d809a0166001801300690136001807519d201a405f80410006004c003805d008e016402640698282000a02cc00901ba03a2024c27f03bd003603b8007163601ca001c07f0006012405f800d1dfe001400380af008e044c02686670e8601640408025037e031c2d2800880b3001405792810c064fac0124003809202fc0068007000a02bc0128003001202240634049808e01fc0708009001a012439f87bd01d601649c5804c809302640708009001a0014003806901d6016402681c700920a343e0836880b31a7c0c740498e5e1d6c070865d0012146c0e39215018e042408584d7045209a4012400d8132011c03f804900b2017419f800c80b30cc4819931d0199012677f80070092007c004805f26fe044a024c04d000a02bc26987cf0e3200d48f788b1009209e4012826927520b6415d81e1296500d600f80ca805704dc05f401583ca31f2003c007002a007c0564015800e00ac02e400d80060022003c007026e0b5c0724007808200242e0804d000a001c0208069008e044c27580e70222027416b801500b20fac2f58cd30319001e002806901ca0034009859f01a201040048661006a02640128049000e01fa072c04100121704026400d808200242e0804d0082039407b8433001a2fe4415877b21ee20da072c4330aba2fe449d85b31131034e02280be81570694041c081123d016602c83e880df09ec31b8732808b020c06981d700de034c0228083215a001499882cf01560bdc0658f7a81a7034c03781ce81a71694037800501a6032c0eb933100de011416482f701563dea037c0450c7a42b40724045808a168c02281cf0b4a011627480450c9616a434c876b240a0d24935859d0896439c0b49323091d0116935811d022a01bc92c8345008a21ca037c197215a078c03780cb03ae0b446cc806d004903ae02084eb001203ac2df805c81d701f42658005015e002431087e101d61ef41d38ff301a201fc8db802481d7139400280af0012188426587f70f3613a403481131f6a011a060c485018103a619f80c681cf1334040801a81bf135c04b81a508e9033602f8008802f151c00b824e818f18841ac408981120022061c8a1016615e205ec38106e1009e1cc802681770db401340b9870e009a05bc38b004d02ce1c6802680d701ac01340a58726009a036c06d004d026e19e8026812f12740134093870a009a042c395004d020624a8026802b0ed400a407d89be0052033c453002900f6073803c80ab188406340538c724282020c0050fc500f61fb8220805b037c0fd401f800a2d0a00bc6650a4d0016002807d002e168c0eb85a9004e00f402a893d0d26386c00f8b53149e25bc0c98084803f001402085d500fa0bc40dc80170b52015470d863b014a4c242d181d7004e24f4040809b13b2057c04983bb097e061c0b693b301e1001600b85a30b52009c16b86930222007c080933b0c76015434080050205007e0168897002e)))) (q (q (ReplayFast.packedGroup 6 0x145834003800a2c1c0228025006a023400180dd12e601b4003802b14d22cdc0098dea8057001c012800301ba25cc036808d00be29847fa80139bca00fa003c045004a000c01a80070026321c16b802a8027011406e8973166e017c04b865d01b224fc2df8036800f009432e80d90026001c0888af88027011457d84cf00f9000e0098003008a004c2af800d011a1974012803501b200cc16d902b0c6e2024405878d0f8e26b459b805f0076044c1ea8039165500ee0228b37010601d2019c0d915de1974003811115d1004e022855f001a00d400980bf00760234021902b006629c201dca5f00ba2bba009c55f001a004c1ea80450cca009401a80cf008e321c26b80ed15d5004e0228025006a0f5406786d1008e19740128035000e004c83e40339dba26b2016c1110195008616d93330e721cec81f87450eae40ac74a8fd7060a0c1c0008403049606240104019833e0062013c1c3005a429a006c035001a00045f4400d8002284c0198001001a036401385bf00760444063403b801a000401980270b7e0364016803782222caa013c6210c6e000432e803705b6000c3fb8c630cfe009c8ad40038996000a01bc00100ed00ce000800d01b219dc00b8037016e027c07380e90c6e09ec6b187390e8a0a7412a829f207e1cfc39687bd0b8200043ea84030312159c2e686ab00660834135822a806f000416d802d14e2170405481c114ea1d5c3aa820d0f7240fc3558566805b0b6c0008d6303860dd439c80c5270e009e20187450302092c010c0e30066173200bc9f1014e276c2e081c72446015c06294450996147c0438a5080270704538400f806a2e5a006c001006a2d82000c025003e01140008017001a003c056812b0cee19742e2802713f6212c4ff89e100be052c4fc8cd3002600b44e480d7049e008421a80be805b29344fc40138aee17148e981d71bc6004c10e90f7006e15fc04780511cc1009e00b800d001e15dc33b802723a6004c10080b8804f17142bb8017001a003c0da80c2802736dc060801301623ec40598fb2804303c4042804c801f15dc01285c5001d003601285c50aee0034007d291048616d2006c01f0cee000400b800d001e03042bb85c501ae03bc87b8dd503ee009a007c01f001a005c00085770cee171400780af01ae43dc0fb80c1281200b2007c00d002e000433b81c301ae15dc2e290f703ee030402d802c801b003401280170cee007c0eb85771b6e171487b92af0182004c06480450161003600b802501b6007c2bb8da1001e36740fb800d012600846cd804501f5005e2bb85c501ba012c00b8025003e075c70d8041129a00ec02a8065001d01560eb80a5010a02cc7c180f120a64b9c2dc83d701e901060258017004a007c04b804103ae229a020c06b00820152035c0450351005e012804b01ba15dc00b801f0076075c0358e1b1f1101ae2bb85c50afe3db4032d2e7048616da00bc04b003e075c00b806d1b42018e86681bf03822c0200bc04b003e19744e589e31422005c0848061808a282a02ac04513d1012e02580250aee17142da929121ee04842db8677291603cc070884080970094121403d8356294c09c8016805f03740d0402d9baa009e2bf8da8801f36542bf8d9c8003003c000808c801f0094000800f0b8e172414a80ad02560b6c01394150152079413487590e361d241049485053601ac1418128804f011400f865d13de27a42e0805f02963a1c4f383d5017d003e000800f003e2c02007c00113c6151c16d863503ca003c0308065136d003e01681e505b6003c14d86210a8e00bc141828103ca0b6c2e385c90c6a011402585850f8a1f343e587c90f8e1e343ad8773101a0c141838e9504de06040e584ed02e604b4099813503261ea427b8055111200f45e6945d004d012e06d836b0922123c27680671d164e8c74a817d039609bc404880b026605943ce871b040e1be40e28153056212da007c6210a8e00b401782830502079406d82db00020a542e385c90c6a15dc3a3874b0d721d243dc87c910221d6488b8e95060a0c1c1b584ed04de06040b987230eda0114244806700aa41fc01e800f009602ec0e981c5013615a2025c0bd07460c5c2b482031b5640dc6dc402f8c6a19743ee8747290900b62a380db05b6171c2e486350886180c01681e5290a2e543a584ed0f924a2488b402d8c060b6c31a802d053e1d2c01787c900c602d2016c44301b60184896810e8003171c2e486350cba189413d80010a8e00b406d804b05b6043403181e5005e01c47eb404b8002012c04a8098809703dc00085c5009502463ba827b00de151c2af90f30ad2024422f93328097110c06d85470aee197405183d30f6e012c0128cd30991028e0f2809881234af408280e7254e032a037c66508c611840d6828e80a7067490e404b8aee0242016c001244617040e393cc800319dc000802d003e087413d829501ce034414687390e8a03ac029402d803e0b6c000827b25522842000c27b052a171c2e485770cee00040f280ad0256002c16d8375290a01bc3a3874903021cec3ac921d060a00b400f8a93018236a416b804a8017007c04540018002007c068400184f6172431a82db022a0184000800b01460a847538749039a1d6438590710609045606d82db04f618942e385c90c6a197401790891fae15ec038c10f09da) (ReplayFast.packedGroup 5 0x1f45c28b9109e219ec404878d02222dec01280aa8047001c01180051921008e0228007179e01fc02280d9000e2f3c05f801d01ba04ac00180110012001403e8b9904a209ec08581070222008c0f28639088a197c23687db0f16152c2a6874503e5008e01280f8803b011400180110012001c002801f0342005405f802b179e32440c98499003a008a015c045043a18d4000802b179a064c044825300e500ae0158045017e01e43d6811302b601f200ac13f0011004600380148013011400380030022039401680dd000a007c56f89c1179e027406a810904d20a4c39f871d004a0022016c01101ca001c001801f000a2b7c04e8b73173100460038011002b007c5084011803e00540038b5f000600440178109005a000c0038011000218d40198757101219ec276806305261d043c98a9304d231b40898849004a037c5e2403380061cec14981bf219900b600f8007011500560008007000609ec0f28c830015004e13d82db002900460038045003e2f3a003c0450006001c06680110cba00dc009802d008a001c01980390b7e2efa01cc045000e004400180370066197438b8bbf09a201f201bc00700c100ce0228007141603640888045000e0334008800300261974016c045019a2d6454680dd007a0682008c00700210076012806c802301140028bd4800f001c06e800301fe0072003c00500222d9432e814b000e00445ab4007800218d400180070a8e036c012805f05121f1440485810cf60dac276848907aa019c2788112803b000c00380250a8e017c11d4007800600744a68109005600b4332802500be3ab43df8793000e180c238402d800600744a68005142e00440128109000218d42a3805f012e3b043c8878b0f7a1f2481f85690b02160c0e480bb257a012433e401d8006001450b865d01b2004406e814b13f2007412681111391007602280bf086a0162008c0250006017c00e80010066197406c81f90c7209ec2a38625005a1ee439d87dd0eea024422293e900fa040c00889d0805b0004019865d03f218e413d85470f8a20242c0902b06d6028401b85090b7e00b201bc0db088649bc244403385121f144d6401d80be151c0028a170386014a003c05f08e201bc95e4003806a00dc0228033000e1974012800313d2020400e811302960f544f34037800627c2019c045000e1974012800313d200d400e89f100be052c4f383d5017e00cc022800313d2001c32e8069138d00ce022800313d200940898081017e001450b801f13de017c03e801b09e242bc02789e68007007c00140138002079416d80128007000c580402b804a025a009d02b18fa202c300870c800f)) (q (ReplayFast.packedGroup 3 0xc45f8a94801b000c08480090002133c0148a12801300045f440078006000406e800719322e6c072805f1ac6070c39f81f90f7a2b8407e800f18d1001e06e8003000e0004006801114ae002413d93e9214e07f4641401181ba003400180070002017c00881c3004e004c06984d70ade10d45be40138cba000c000807b00622a0c0078b7c8023197406e800300022804430827b004218dc9f4902b214e320c008810b020e091c404807d0032133c22285490dd9004606c8016801f0364088400b808a2f42004c001001d001e01a80770003001c005801f002a007406e80030022002400380230c6a0004009804501b2) (q (ReplayFast.packedGroup 1 0x2a001c00500060004003800900be00344e182eb001e0be44b680d3137601f40188081003626aa007c10100050036004805f00060424006807d0002) (ReplayFast.packedGroup 0 0x4a007c01a80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32428 : (runProg 6 (evenMask 217) (s32428,get4 s32428 0) p32428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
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
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h64 h68 h75 h78 h80 h84 h88 h90 h93 h107 h108 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R Z7749 u28 28),(R u1 Z3 1)⟩,⟨Z976,(R Z5097 u84 84),Z976,Z976⟩,⟨(R u7 Z1996 7),Z5600,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R Z6890 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4227,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1250 57),Z5216,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2187,Z5782,Z2187,Z2187⟩,⟨(R Z3235 u64 64),(R Z7050 u75 75),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4474,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,(R (R (R Z5334 u29 29) u90 90) u93 93),Z1606,Z1606⟩,⟨Z2431,(R Z6433 u108 108),Z2431,Z2431⟩,⟨Z3470,(R (R Z7274 u75 75) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),Z4807,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,Z5463,Z1818,Z1818⟩,⟨(R Z2634 u52 52),(R (R Z6779 u68 68) u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3689,Z7534,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3986 u90 90),(R Z7808 u108 108),(R u65 Z22 65)⟩,⟨Z1079,(R Z5121 u84 84),Z1079,Z1079⟩,⟨Z2052,Z5637,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6920,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4290 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1365 u28 28),Z5239,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2259,(R (R Z5962 u68 68) u75 75),Z2259,Z2259⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7121 u88 88),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z514,Z4566,Z514,Z514⟩,⟨(R u65 Z1692 65),(R Z5362 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z6626,Z2459,Z2459⟩,⟨Z3517,(R Z7398 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z817 1),Z4847,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1850 116),(R (R Z5511 u29 29) u93 93),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2700 116),(R (R Z6802 u68 68) u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3739,(R Z7591 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4122 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5152 u84 84),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2078,Z5692,Z2078,Z2078⟩,⟨(R u121 Z3055 121),Z6962,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4370 u29 29) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1427,Z5269,Z1427,Z1427⟩,⟨Z2339,Z6114,Z2339,Z2339⟩,⟨Z3353,(R Z7163 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z569 u28 28),Z4686,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1732,(R Z5392 u90 90),Z1732,Z1732⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6724 u68 68),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3569,(R (R Z7444 u28 28) u80 80),Z3569,Z3569⟩⟩,⟨⟨Z877,Z4893,Z877,Z877⟩,⟨Z1925,(R (R Z5534 u29 29) u93 93),Z1925,Z1925⟩,⟨(R u62 Z2790 62),(R (R (R Z6835 u68 68) u88 88) u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3783,(R Z7637 u88 88),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4169 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2141,Z5736,Z2141,Z2141⟩,⟨(R u62 Z3181 62),Z7009,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4400 u29 29) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1574 u29 29),Z5306,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2386 126),(R (R Z6334 u80 80) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3412,(R (R Z7217 u28 28) u75 75),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z683 78),Z4772,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1760,(R (R Z5426 u29 29) u93 93),Z1760,Z1760⟩,⟨Z2566,(R (R Z6748 u68 68) u75 75),Z2566,Z2566⟩,⟨Z3641,(R (R Z7479 u80 80) u108 108),Z3641,Z3641⟩⟩,⟨⟨Z917,(R (R Z5073 u84 84) u90 90),Z917,Z917⟩,⟨Z1961,(R (R Z5566 u29 29) u93 93),Z1961,Z1961⟩,⟨(R u117 Z2862 117),(R (R Z6859 u68 68) u108 108),(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3841,(R Z7717 u88 88),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R (R Z7759 u28 28) u108 108),(R u1 Z7 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5104 u29 29) u84 84) u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2012 71),Z5606,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),Z6894,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z247,Z4246,Z247,Z247⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5223 u29 29) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R u107 Z2236 107) u108 108),Z5822,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R Z3258 u125 125),(R Z7077 u80 80),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z456,Z4487,Z456,Z456⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5340 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2437,(R Z6502 u88 88),Z2437,Z2437⟩,⟨Z3489,(R (R Z7289 u75 75) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4816 u29 29) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,Z5471,Z1823,Z1823⟩,⟨(R u116 Z2643 116),(R (R Z6785 u68 68) u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3696,(R Z7548 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3998,Z7824,(R u65 Z27 65)⟩,⟨(R Z1097 u30 30),(R Z5128 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2056 u56 56),Z5655,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6926,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4310 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1372,Z5245,Z1372,Z1372⟩,⟨(R Z2264 u43 43),(R Z5978 u68 68),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3319,Z7140,Z3319,Z3319⟩⟩,⟨⟨(R Z519 u43 43),Z4582,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1700 65),(R Z5367 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z6650,Z2472,Z2472⟩,⟨Z3528,(R Z7405 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z840 65),Z4853,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R (R Z5516 u29 29) u93 93),Z1893,Z1893⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6809 u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3757,(R Z7596 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4131 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),(R Z5166 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),Z5707,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),(R Z6972 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4377 u29 29) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5275,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2346 u125 125),Z6150,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3372,(R Z7181 u75 75),Z3372,Z3372⟩⟩,⟨⟨(R (R (R (R Z594 u68 68) u75 75) u80 80) u108 108),(R Z4751 u84 84),(R (R (R (R Z594 u68 68) u75 75) u80 80) u108 108),(R (R (R (R Z594 u68 68) u75 75) u80 80) u108 108)⟩,⟨Z1743,(R Z5402 u90 90),Z1743,Z1743⟩,⟨(R u57 Z2515 57),(R Z6732 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3575,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z884,(R Z5058 u84 84),Z884,Z884⟩,⟨Z1936,(R (R Z5541 u29 29) u93 93),Z1936,Z1936⟩,⟨Z2843,(R (R Z6841 u28 28) u68 68),Z2843,Z2843⟩,⟨Z3789,(R (R Z7690 u28 28) u88 88),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4190 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1193,(R Z5198 u90 90),Z1193,Z1193⟩,⟨Z2151,Z5746,Z2151,Z2151⟩,⟨(R u126 Z3200 126),Z7024,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4413 u29 29) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1585,(R Z5316 u90 90),Z1585,Z1585⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6363 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3424,(R (R Z7241 u75 75) u88 88),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z695 78),Z4777,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1764,Z5435,Z1764,Z1764⟩,⟨(R Z2584 u52 52),(R (R (R Z6753 u68 68) u75 75) u88 88),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3647,Z7493,Z3647,Z3647⟩⟩,⟨⟨Z938,(R (R Z5078 u84 84) u90 90),Z938,Z938⟩,⟨(R Z1974 u118 118),(R (R Z5572 u29 29) u93 93),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z6865 u68 68) u108 108),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3860,(R Z7733 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R Z7772 u108 108),(R u1 Z14 1)⟩,⟨(R (R Z1047 u29 29) u53 53),(R (R (R Z5109 u29 29) u84 84) u93 93),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨(R u71 Z2019 71),Z5615,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6898,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z271 u14 14),(R (R (R Z4259 u29 29) u90 90) u93 93),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1312 u28 28),(R (R Z5228 u29 29) u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z5842,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨(R u126 Z3291 126),(R Z7091 u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4510,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5346 u90 90),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2441,(R (R Z6518 u88 88) u108 108),Z2441,Z2441⟩,⟨Z3501,(R Z7322 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4821 u29 29) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,Z5488,Z1831,Z1831⟩,⟨(R u116 Z2649 116),(R (R Z6790 u68 68) u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3712,(R Z7563 u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4018,(R Z7843 u108 108),(R u65 Z31 65)⟩,⟨Z1107,(R Z5138 u84 84),Z1107,Z1107⟩,⟨(R u120 Z2064 120),Z5666,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3020 57),(R Z6933 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4316 u29 29) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1385,Z5251,Z1385,Z1385⟩,⟨Z2318,(R Z6002 u68 68),Z2318,Z2318⟩,⟨Z3326,(R Z7148 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z550,Z4627,Z550,Z550⟩,⟨Z1712,(R Z5374 u90 90),Z1712,Z1712⟩,⟨(R Z2479 u64 64),(R Z6713 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3545,(R (R Z7413 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z849 65),Z4862,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1900 117),(R (R Z5522 u29 29) u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2761 117),(R Z6813 u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3762,Z7605,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4136 u29 29) u84 84) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R Z5173 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z5715,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6981,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4383 u29 29) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5287,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2356 62),(R Z6202 u75 75),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3378,(R (R Z7195 u75 75) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z599,(R Z4757 u84 84),Z599,Z599⟩,⟨Z1751,(R Z5417 u90 90),Z1751,Z1751⟩,⟨(R u121 Z2541 121),(R (R Z6737 u68 68) u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R (R Z7457 u80 80) u108 108),Z3611,Z3611⟩⟩,⟨⟨Z897,(R Z5062 u84 84),Z897,Z897⟩,⟨Z1948,(R (R Z5546 u29 29) u93 93),Z1948,Z1948⟩,⟨(R Z2850 u56 56),(R (R Z6847 u28 28) u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3821,(R (R Z7696 u28 28) u88 88),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4200 u29 29) u93 93),Z163,Z163⟩,⟨Z1203,(R Z5203 u90 90),Z1203,Z1203⟩,⟨Z2160,Z5763,Z2160,Z2160⟩,⟨(R u126 Z3206 126),Z7035,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4418 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1597,(R Z5325 u90 90),Z1597,Z1597⟩,⟨Z2404,Z6382,Z2404,Z2404⟩,⟨Z3430,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4783,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R Z1787 u43 43),Z5447,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2590 116),(R (R Z6759 u68 68) u75 75),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3656,(R (R Z7512 u28 28) u88 88),Z3656,Z3656⟩⟩,⟨⟨Z958,(R (R Z5083 u84 84) u90 90),Z958,Z958⟩,⟨(R u7 Z1981 7),(R (R Z5580 u29 29) u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),(R (R Z6880 u68 68) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3864,(R (R Z7737 u28 28) u108 108),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3955,Z7798,(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R Z5116 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,Z5630,Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R Z6911 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4270 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1358,(R (R Z5234 u29 29) u93 93),Z1358,Z1358⟩,⟨Z2255,Z5856,Z2255,Z2255⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7102,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z479 78),Z4532,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u1 Z1666 1),(R Z5355 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2451,Z6602,Z2451,Z2451⟩,⟨Z3509,(R (R Z7343 u28 28) u88 88),Z3509,Z3509⟩⟩,⟨⟨(R Z780 u14 14),Z4832,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1843 u52 52),Z5498,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2694 116),(R (R Z6796 u28 28) u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3729,(R (R Z7584 u88 88) u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z35,Z4027,Z35,Z35⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5146 u84 84),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u120 Z2072 120),Z5685,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3033 57),Z6946,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4342,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1391 u75 75),Z5261,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2330,(R Z6026 u68 68),Z2330,Z2330⟩,⟨Z3339,(R Z7154 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z557,Z4654,Z557,Z557⟩,⟨Z1724,(R Z5380 u90 90),Z1724,Z1724⟩,⟨(R Z2501 u108 108),(R Z6718 u68 68),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3563,(R Z7427 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z856 65),Z4883,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1911 117),(R (R Z5527 u29 29) u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6821 u68 68),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3776,(R Z7619 u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4150 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R Z5181 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z5727,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3115 116),(R Z6994 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4394 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨(R u126 Z2377 126),(R (R Z6218 u75 75) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,(R (R Z7204 u75 75) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z629 78),(R Z4766 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1756,(R (R Z5421 u29 29) u93 93),Z1756,Z1756⟩,⟨(R u121 Z2548 121),(R Z6742 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,(R (R Z7464 u80 80) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R Z913 u84 84),(R Z5067 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1952,(R (R Z5560 u29 29) u93 93),Z1952,Z1952⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R Z6852 u68 68) u108 108),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,⟨Z3830,(R Z7705 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4215,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z5210,Z1235,Z1235⟩,⟨Z2180,Z5772,Z2180,Z2180⟩,⟨Z3231,(R (R Z7043 u28 28) u75 75),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z418 65),Z4430,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1602 u93 93),(R (R (R Z5329 u29 29) u90 90) u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2426 u43 43),Z6418,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3443,(R (R Z7261 u75 75) u108 108),Z3443,Z3443⟩⟩,⟨⟨Z705,(R Z4792 u90 90),Z705,Z705⟩,⟨(R u107 Z1793 107),Z5454,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2625,(R (R Z6764 u68 68) u80 80),Z2625,Z2625⟩,⟨Z3668,(R (R Z7518 u88 88) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R Z968 u84 84),(R Z5091 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),Z5591,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2942 57),(R Z6886 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3874,(R Z7743 u28 28),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R (R Z7750 u28 28) u108 108),(R u1 Z4 1)⟩,⟨Z982,(R Z5101 u84 84),Z982,Z982⟩,⟨(R u7 Z1997 7),Z5601,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z6891 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4228,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1251 57),Z5217,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2188 u108 108),Z5788,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3254,Z7063,Z3254,Z3254⟩⟩,⟨⟨(R Z436 u75 75),Z4475,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1614,(R (R (R Z5335 u29 29) u90 90) u93 93),Z1614,Z1614⟩,⟨(R u107 Z2433 107),(R Z6434 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3471,(R Z7275 u75 75),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4813 u29 29) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,Z5466,Z1819,Z1819⟩,⟨(R Z2635 u52 52),(R (R Z6780 u68 68) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3690,Z7539,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3990,(R Z7812 u108 108),(R u65 Z23 65)⟩,⟨Z1082,(R Z5122 u84 84),Z1082,Z1082⟩,⟨(R Z2053 u56 56),Z5642,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4291 u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1366 u28 28),Z5240,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2260,(R Z5966 u68 68),Z2260,Z2260⟩,⟨(R u126 Z3306 126),(R Z7123 u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4567,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1694 65),(R Z5363 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z6630,Z2461,Z2461⟩,⟨Z3519,(R (R Z7400 u80 80) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),Z4848,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1856 116),(R (R Z5513 u29 29) u93 93),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6805 u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3753,(R Z7592 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4126 u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R Z5155 u84 84),Z1129,Z1129⟩,⟨Z2083,Z5696,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6964,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4371 u29 29) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1430,Z5270,Z1430,Z1430⟩,⟨(R Z2342 u125 125),Z6118,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3355,Z7164,Z3355,Z3355⟩⟩,⟨⟨(R Z571 u28 28),Z4691,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1734,(R Z5397 u90 90),Z1734,Z1734⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R Z6727 u68 68) u108 108),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3570,(R (R Z7445 u28 28) u80 80),Z3570,Z3570⟩⟩,⟨⟨Z879,Z4897,Z879,Z879⟩,⟨Z1927,(R (R Z5535 u29 29) u93 93),Z1927,Z1927⟩,⟨(R u62 Z2792 62),(R (R Z6838 u68 68) u88 88),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3784,(R (R Z7639 u88 88) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5195 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2143,Z5737,Z2143,Z2143⟩,⟨(R u62 Z3182 62),(R Z7012 u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4402 u29 29) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1578,Z5312,Z1578,Z1578⟩,⟨(R u126 Z2388 126),Z6350,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,(R Z7220 u75 75),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z684 78),Z4773,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1761,(R (R Z5429 u29 29) u93 93),Z1761,Z1761⟩,⟨Z2579,(R (R (R Z6749 u68 68) u75 75) u80 80),Z2579,Z2579⟩,⟨Z3642,(R (R Z7485 u80 80) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z924,(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),Z924,Z924⟩,⟨Z1963,(R (R Z5567 u29 29) u93 93),Z1963,Z1963⟩,⟨(R u117 Z2864 117),(R Z6862 u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3854,(R (R Z7719 u88 88) u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R (R Z7763 u28 28) u108 108),(R u1 Z10 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5105 u29 29) u84 84) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),Z5607,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),Z6895,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4251,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1296,(R (R Z5224 u29 29) u93 93),Z1296,Z1296⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z5830,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨(R Z3259 u125 125),(R (R Z7078 u80 80) u108 108),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z460,Z4490,Z460,Z460⟩,⟨Z1633,(R Z5341 u90 90),Z1633,Z1633⟩,⟨(R u107 Z2438 107),(R Z6506 u88 88),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3491,(R Z7293 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4818 u29 29) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,Z5472,Z1825,Z1825⟩,⟨(R u116 Z2645 116),(R (R Z6786 u68 68) u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3707,(R Z7557 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4002,(R Z7827 u108 108),(R u65 Z28 65)⟩,⟨(R Z1098 u30 30),(R Z5132 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2058,Z5656,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6928 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4312 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1374,Z5247,Z1374,Z1374⟩,⟨Z2295,(R (R Z5986 u68 68) u88 88),Z2295,Z2295⟩,⟨Z3322,Z7145,Z3322,Z3322⟩⟩,⟨⟨Z546,Z4586,Z546,Z546⟩,⟨(R u65 Z1701 65),(R Z5368 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2475 u64 64),(R Z6658 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3530,(R (R Z7407 u80 80) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z843 65),Z4854,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1894 u53 53),(R (R Z5519 u29 29) u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6810 u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3758,Z7597,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4132 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R Z5167 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5709,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6973,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4378 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1443 u90 90),Z5276,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2348,(R Z6154 u108 108),Z2348,Z2348⟩,⟨Z3373,(R (R Z7188 u75 75) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z596 u68 68) u75 75) u108 108),(R (R Z4752 u84 84) u90 90),(R (R (R Z596 u68 68) u75 75) u108 108),(R (R (R Z596 u68 68) u75 75) u108 108)⟩,⟨Z1744,(R Z5406 u90 90),Z1744,Z1744⟩,⟨(R u57 Z2521 57),(R (R Z6733 u68 68) u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3577,(R (R Z7450 u28 28) u80 80),Z3577,Z3577⟩⟩,⟨⟨Z885,(R (R (R Z5059 u29 29) u84 84) u93 93),Z885,Z885⟩,⟨Z1937,(R (R Z5543 u29 29) u93 93),Z1937,Z1937⟩,⟨(R (R Z2847 u53 53) u56 56),(R (R Z6843 u28 28) u68 68),(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩,⟨Z3791,(R (R Z7691 u28 28) u88 88),Z3791,Z3791⟩⟩⟩,⟨⟨⟨Z160,(R Z4191 u90 90),Z160,Z160⟩,⟨Z1194,(R Z5200 u90 90),Z1194,Z1194⟩,⟨Z2154,Z5752,Z2154,Z2154⟩,⟨(R u126 Z3202 126),Z7026,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),(R (R Z4414 u29 29) u93 93),(R (R (R Z386 u68 68) u80 80) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨Z1586,(R Z5317 u90 90),Z1586,Z1586⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6370,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3425,(R (R (R Z7244 u75 75) u88 88) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z696 78),Z4778,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1765,Z5437,Z1765,Z1765⟩,⟨Z2585,(R (R (R Z6754 u28 28) u68 68) u75 75),Z2585,Z2585⟩,⟨Z3649,Z7494,Z3649,Z3649⟩⟩,⟨⟨Z940,(R (R Z5080 u84 84) u90 90),Z940,Z940⟩,⟨(R Z1975 u118 118),(R (R Z5575 u29 29) u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2912 120),(R (R Z6870 u68 68) u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩,⟨Z3861,(R Z7734 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3895,(R Z7778 u108 108),(R u1 Z15 1)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R (R Z5110 u29 29) u84 84) u93 93),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u71 Z2021 71),Z5616,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z6900,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z4260 u29 29) u90 90) u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5229 u29 29) u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5845,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7097 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z470,Z4511,Z470,Z470⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5347 u90 90),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2443,(R Z6550 u28 28),Z2443,Z2443⟩,⟨Z3503,Z7337,Z3503,Z3503⟩⟩,⟨⟨Z777,(R (R Z4824 u29 29) u93 93),Z777,Z777⟩,⟨Z1833,Z5492,Z1833,Z1833⟩,⟨Z2658,(R (R Z6792 u68 68) u80 80),Z2658,Z2658⟩,⟨Z3713,(R Z7568 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4022,(R Z7845 u108 108),(R u65 Z32 65)⟩,⟨Z1108,(R Z5140 u84 84),Z1108,Z1108⟩,⟨(R u120 Z2068 120),Z5670,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3022 57),(R Z6934 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4322,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1388 u75 75),Z5256,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2319,(R Z6006 u68 68),Z2319,Z2319⟩,⟨Z3328,Z7151,Z3328,Z3328⟩⟩,⟨⟨Z551,Z4647,Z551,Z551⟩,⟨Z1714,(R Z5375 u90 90),Z1714,Z1714⟩,⟨(R Z2480 u64 64),(R (R Z6714 u68 68) u75 75),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3546,(R Z7416 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z851 65),Z4866,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),(R (R Z5524 u29 29) u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2764 117),(R (R Z6814 u68 68) u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3763,(R Z7608 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4138 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5176 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5716,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6985 u88 88),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4384 u29 29) u93 93),Z334,Z334⟩,⟨(R u126 Z1541 126),Z5290,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2360 62),(R Z6206 u75 75),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,(R (R Z7197 u75 75) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4760 u84 84),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1752,(R (R Z5418 u29 29) u93 93),Z1752,Z1752⟩,⟨(R u121 Z2542 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z7458 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z909,(R Z5063 u84 84),Z909,Z909⟩,⟨Z1949,(R (R Z5549 u29 29) u93 93),Z1949,Z1949⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6848 u68 68),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z3823,(R Z7698 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z164,Z4206,Z164,Z164⟩,⟨(R Z1205 u56 56),(R Z5206 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2161,Z5766,Z2161,Z2161⟩,⟨(R u126 Z3209 126),(R (R Z7038 u75 75) u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4419 u29 29) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1598,(R Z5326 u90 90),Z1598,Z1598⟩,⟨Z2409,(R Z6386 u108 108),Z2409,Z2409⟩,⟨Z3433,(R (R Z7254 u28 28) u75 75),Z3433,Z3433⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R (R Z4785 u29 29) u90 90) u93 93),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1788,Z5448,Z1788,Z1788⟩,⟨(R u116 Z2602 116),(R (R (R Z6760 u68 68) u75 75) u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3658,(R Z7514 u88 88),Z3658,Z3658⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5086 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1984 7),(R (R Z5586 u29 29) u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),(R Z6882 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3866,(R Z7738 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R Z7799 u108 108),(R u65 Z19 65)⟩,⟨(R Z1070 u93 93),(R Z5117 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2035,Z5632,Z2035,Z2035⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6913 u75 75) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4274 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1362 u28 28),Z5235,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2256,(R Z5875 u68 68),Z2256,Z2256⟩,⟨(R u126 Z3302 126),(R Z7103 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z481,Z4558,Z481,Z481⟩,⟨(R u1 Z1672 1),(R Z5356 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6606,Z2454,Z2454⟩,⟨Z3510,(R Z7356 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z783,Z4838,Z783,Z783⟩,⟨(R Z1844 u52 52),Z5502,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2695 116),(R Z6798 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3733,(R Z7588 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4030,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5147 u84 84),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u120 Z2073 120),Z5686,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3045 121),(R Z6955 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4346,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1392 u75 75),Z5262,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2332,Z6030,Z2332,Z2332⟩,⟨Z3341,Z7155,Z3341,Z3341⟩⟩,⟨⟨Z559,Z4666,Z559,Z559⟩,⟨Z1726,(R Z5381 u90 90),Z1726,Z1726⟩,⟨(R (R Z2502 u80 80) u108 108),(R (R Z6720 u68 68) u88 88),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3564,(R (R (R Z7434 u28 28) u80 80) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z864,Z4884,Z864,Z864⟩,⟨(R u117 Z1914 117),(R (R Z5530 u29 29) u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R Z6829 u28 28) u68 68) u88 88),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3778,(R Z7623 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4158 u84 84),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1169 71),(R Z5182 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z5730,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u108 108),(R (R Z6997 u28 28) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4396 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1560,Z5297,Z1560,Z1560⟩,⟨(R u126 Z2380 126),Z6238,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,(R (R Z7205 u28 28) u75 75),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z632 78),(R Z4768 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1757,(R (R Z5423 u29 29) u93 93),Z1757,Z1757⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6743 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3619,(R Z7468 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5068 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1954,(R (R Z5561 u29 29) u93 93),Z1954,Z1954⟩,⟨(R u120 Z2856 120),(R Z6853 u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3833,(R (R Z7708 u88 88) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4216,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),Z5211,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u108 108),Z5773,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3232 u64 64),(R Z7046 u75 75),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4447,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1603 u93 93),(R (R (R Z5330 u29 29) u90 90) u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u107 Z2428 107),Z6422,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3445,(R Z7265 u75 75),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),(R Z4793 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1799 107),Z5458,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2626,(R (R Z6769 u28 28) u68 68),Z2626,Z2626⟩,⟨Z3670,(R Z7522 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z969,(R Z5092 u84 84),Z969,Z969⟩,⟨(R u7 Z1992 7),Z5592,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),Z6887,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3875,(R (R Z7744 u28 28) u108 108),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R Z7753 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5102 u29 29) u84 84) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2007 71),Z5602,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2948 57),Z6892,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4231,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),Z5221,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2226 107),Z5817,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3255,(R (R Z7072 u28 28) u80 80),Z3255,Z3255⟩⟩,⟨⟨Z440,Z4482,Z440,Z440⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5338 u29 29) u90 90) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),(R Z6435 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3472,(R (R Z7279 u75 75) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4814 u29 29) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,Z5467,Z1820,Z1820⟩,⟨(R Z2637 u52 52),(R (R (R Z6782 u68 68) u80 80) u88 88),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3691,(R Z7542 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3995 u29 29) u93 93),(R Z7814 u108 108),(R u65 Z25 65)⟩,⟨Z1088,(R Z5125 u84 84),Z1088,Z1088⟩,⟨(R Z2054 u56 56),Z5652,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6923,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4294 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1368,Z5241,Z1368,Z1368⟩,⟨Z2261,(R (R Z5970 u68 68) u80 80),Z2261,Z2261⟩,⟨Z3317,(R Z7130 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z517 u43 43),Z4570,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1695 65),(R Z5365 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z6634,Z2463,Z2463⟩,⟨Z3524,(R (R Z7401 u28 28) u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z825 1),Z4849,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5514 u29 29) u93 93),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z6807 u68 68) u88 88),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3754,(R (R Z7593 u28 28) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4127 u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z5156 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z5697,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3057 121),Z6965,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4374 u29 29) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1439,Z5271,Z1439,Z1439⟩,⟨(R Z2344 u125 125),(R Z6126 u88 88),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3357,Z7166,Z3357,Z3357⟩⟩,⟨⟨(R Z572 u28 28),Z4702,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1740,(R Z5398 u90 90),Z1740,Z1740⟩,⟨Z2507,(R Z6730 u68 68),Z2507,Z2507⟩,⟨Z3572,(R (R Z7446 u28 28) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z880,Z4903,Z880,Z880⟩,⟨Z1928,(R (R Z5536 u29 29) u93 93),Z1928,Z1928⟩,⟨Z2825,(R (R Z6839 u28 28) u68 68),Z2825,Z2825⟩,⟨Z3786,(R Z7669 u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1184,(R Z5196 u90 90),Z1184,Z1184⟩,⟨Z2145,Z5741,Z2145,Z2145⟩,⟨(R u62 Z3191 62),Z7016,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4403 u29 29) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1579 u29 29),(R (R (R Z5313 u29 29) u90 90) u93 93),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6358 u88 88),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3415,(R (R Z7223 u75 75) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z686 78),Z4774,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1762,(R (R Z5430 u29 29) u93 93),Z1762,Z1762⟩,⟨(R Z2581 u52 52),(R (R Z6750 u68 68) u75 75),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3644,(R Z7490 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z926,(R (R Z5075 u84 84) u90 90),Z926,Z926⟩,⟨Z1965,(R (R Z5570 u29 29) u93 93),Z1965,Z1965⟩,⟨(R u117 Z2865 117),(R Z6863 u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3858,(R (R Z7727 u88 88) u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R (R Z7765 u28 28) u108 108),(R u1 Z12 1)⟩,⟨Z1023,(R (R (R Z5107 u29 29) u84 84) u93 93),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z5610,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z6896,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4252,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5225 u29 29) u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z5837,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨(R Z3260 u125 125),(R Z7079 u80 80),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z462 u14 14),Z4494,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1654 u88 88),(R Z5342 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u107 Z2439 107),(R Z6510 u88 88),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3498,(R Z7295 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4819 u29 29) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,Z5481,Z1827,Z1827⟩,⟨(R u116 Z2646 116),(R (R Z6788 u68 68) u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3708,Z7558,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4006,(R Z7829 u108 108),(R u65 Z29 65)⟩,⟨(R Z1101 u30 30),(R Z5136 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 Z2059 120),Z5661,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3018,Z6929,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4314 u29 29) u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1376,Z5248,Z1376,Z1376⟩,⟨Z2310,(R (R Z5990 u28 28) u68 68),Z2310,Z2310⟩,⟨Z3323,Z7146,Z3323,Z3323⟩⟩,⟨⟨Z547,Z4587,Z547,Z547⟩,⟨(R u65 Z1703 65),(R Z5371 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2477 u64 64),(R Z6674 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3531,(R Z7408 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),Z4857,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u53 53),(R (R Z5520 u29 29) u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2757 117),(R Z6811 u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3759,Z7598,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4134 u29 29) u84 84) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R Z5170 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z5710,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z6976,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4379 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5285,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 Z2351 62),(R Z6178 u75 75),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,(R (R (R Z7191 u75 75) u80 80) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R (R (R (R Z597 u68 68) u75 75) u80 80) u108 108),(R (R (R Z4754 u29 29) u84 84) u93 93),(R (R (R (R Z597 u68 68) u75 75) u80 80) u108 108),(R (R (R (R Z597 u68 68) u75 75) u80 80) u108 108)⟩,⟨Z1746,(R Z5407 u90 90),Z1746,Z1746⟩,⟨(R u57 Z2522 57),(R Z6734 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3579,(R Z7455 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z887,(R Z5060 u84 84),Z887,Z887⟩,⟨Z1945,(R (R Z5544 u29 29) u93 93),Z1945,Z1945⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R (R Z6844 u28 28) u68 68) u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3792,(R (R (R Z7693 u28 28) u88 88) u108 108),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z161,Z4196,Z161,Z161⟩,⟨Z1196,(R Z5201 u90 90),Z1196,Z1196⟩,⟨Z2157,Z5761,Z2157,Z2157⟩,⟨(R u126 Z3203 126),(R Z7031 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z387,(R (R Z4415 u29 29) u93 93),Z387,Z387⟩,⟨Z1588,(R Z5321 u90 90),Z1588,Z1588⟩,⟨Z2401,Z6374,Z2401,Z2401⟩,⟨Z3427,(R (R Z7249 u28 28) u75 75),Z3427,Z3427⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4779,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1768,Z5442,Z1768,Z1768⟩,⟨(R Z2586 u52 52),(R (R Z6756 u68 68) u75 75),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3651,(R Z7497 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z942,(R (R Z5081 u84 84) u90 90),Z942,Z942⟩,⟨(R Z1976 u118 118),(R (R Z5576 u29 29) u93 93),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R (R Z6874 u68 68) u108 108),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,⟨Z3862,(R Z7735 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3903 u84 84),(R Z7787 u108 108),(R u1 Z16 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2022 71),Z5625,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z6905 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4263 u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1341,(R (R Z5230 u29 29) u93 93),Z1341,Z1341⟩,⟨Z2253,Z5846,Z2253,Z2253⟩,⟨(R u126 Z3293 126),Z7099,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z473 78),Z4521,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1659,(R Z5352 u90 90),Z1659,Z1659⟩,⟨(R u107 Z2444 107),(R (R Z6554 u28 28) u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3505,Z7338,Z3505,Z3505⟩⟩,⟨⟨Z778,(R (R Z4825 u29 29) u93 93),Z778,Z778⟩,⟨Z1836,Z5493,Z1836,Z1836⟩,⟨Z2665,(R Z6793 u68 68),Z2665,Z2665⟩,⟨Z3715,(R (R Z7578 u28 28) u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4025,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,(R Z5141 u84 84),Z1110,Z1110⟩,⟨(R u120 Z2070 120),Z5671,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3029 57),(R Z6939 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4330,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,Z5257,Z1389,Z1389⟩,⟨Z2320,(R Z6010 u68 68),Z2320,Z2320⟩,⟨Z3333,Z7152,Z3333,Z3333⟩⟩,⟨⟨Z553,Z4650,Z553,Z553⟩,⟨Z1720,(R Z5376 u90 90),Z1720,Z1720⟩,⟨Z2482,(R (R Z6716 u68 68) u80 80),Z2482,Z2482⟩,⟨Z3547,(R Z7418 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),Z4867,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1905 117),(R (R Z5525 u29 29) u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6815 u68 68),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3764,Z7613,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4142 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z5177 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5725,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6988 u88 88) u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4391 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5292,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u62 Z2362 62),(R Z6210 u75 75),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3382,(R (R (R Z7198 u75 75) u80 80) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z625 u29 29),(R Z4761 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1753,(R (R Z5419 u29 29) u93 93),Z1753,Z1753⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6740 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3614,(R Z7461 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5065 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1950,(R (R Z5550 u29 29) u93 93),Z1950,Z1950⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6849 u68 68),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,⟨Z3824,(R Z7700 u88 88),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z166,Z4207,Z166,Z166⟩,⟨(R Z1206 u56 56),(R Z5207 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2162,Z5767,Z2162,Z2162⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7039 u75 75),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4420 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1600 u93 93),(R (R (R Z5327 u29 29) u90 90) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2411,(R Z6406 u88 88),Z2411,Z2411⟩,⟨Z3437,(R Z7258 u75 75),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z703 78),(R Z4787 u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1790 u43 43),Z5452,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2611 u118 118),(R (R Z6761 u68 68) u75 75),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3661,(R Z7515 u88 88),Z3661,Z3661⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5087 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),Z5587,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z6884 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3868,(R Z7741 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3978 u84 84),Z7800,(R u65 Z20 65)⟩,⟨Z1076,(R Z5119 u84 84),Z1076,Z1076⟩,⟨Z2041,Z5633,Z2041,Z2041⟩,⟨Z2965,(R Z6917 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u78 Z293 78),(R Z4282 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1363 u28 28),Z5236,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2257,Z5923,Z2257,Z2257⟩,⟨(R u126 Z3303 126),Z7110,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4559,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u1 Z1674 1),(R Z5358 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2455,Z6610,Z2455,Z2455⟩,⟨Z3512,(R (R Z7358 u28 28) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z811,Z4842,Z811,Z811⟩,⟨Z1845,(R (R Z5509 u29 29) u93 93),Z1845,Z1845⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6799 u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3735,(R Z7589 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5149 u84 84),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u120 Z2075 120),Z5687,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6960 u88 88),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4350,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1393 u75 75),Z5266,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2334,(R Z6086 u108 108),Z2334,Z2334⟩,⟨Z3351,Z7157,Z3351,Z3351⟩⟩,⟨⟨Z561,Z4670,Z561,Z561⟩,⟨Z1728,(R Z5390 u90 90),Z1728,Z1728⟩,⟨(R (R Z2503 u80 80) u108 108),(R (R Z6721 u28 28) u68 68),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3566,(R (R Z7437 u80 80) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z873,Z4887,Z873,Z873⟩,⟨Z1919,(R (R Z5531 u29 29) u93 93),Z1919,Z1919⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6831 u68 68) u88 88),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3780,(R Z7627 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z88,(R Z4162 u84 84),Z88,Z88⟩,⟨(R u71 Z1171 71),(R Z5192 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z5731,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7002,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4397 u29 29) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1562,Z5301,Z1562,Z1562⟩,⟨(R u126 Z2382 126),Z6270,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,(R (R Z7211 u75 75) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z638,(R (R Z4770 u29 29) u93 93),Z638,Z638⟩,⟨Z1758,(R (R Z5424 u29 29) u93 93),Z1758,Z1758⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6744 u68 68) u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3620,(R Z7469 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R Z915 u90 90),(R Z5071 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1957,(R (R Z5564 u29 29) u93 93),Z1957,Z1957⟩,⟨(R u120 Z2859 120),(R Z6856 u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3835,(R Z7713 u88 88),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4221,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1244 57),Z5212,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2185 u108 108),Z5777,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3233 u64 64),(R Z7048 u75 75),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4469,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1604,(R (R (R Z5332 u29 29) u90 90) u93 93),Z1604,Z1604⟩,⟨Z2429,Z6426,Z2429,Z2429⟩,⟨Z3446,(R (R Z7268 u75 75) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),(R Z4798 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1805 107),Z5459,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2630,(R (R Z6775 u68 68) u108 108),Z2630,Z2630⟩,⟨Z3672,(R (R Z7527 u28 28) u108 108),Z3672,Z3672⟩⟩,⟨⟨Z971,(R Z5094 u84 84),Z971,Z971⟩,⟨(R u7 Z1993 7),Z5596,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),Z6888,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3876,(R Z7745 u28 28),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R (R Z7755 u28 28) u108 108),(R u1 Z6 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5103 u29 29) u84 84) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2010 71),Z5603,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2949 121),Z6893,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4232,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5222 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2232 107),Z5821,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3257,(R Z7075 u80 80),Z3257,Z3257⟩⟩,⟨⟨Z450,Z4486,Z450,Z450⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5339 u29 29) u90 90) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2435,Z6470,Z2435,Z2435⟩,⟨Z3475,(R (R Z7283 u75 75) u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4815 u29 29) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z5468,Z1822,Z1822⟩,⟨(R u116 Z2642 116),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3692,Z7547,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3996 u29 29) u93 93),(R Z7823 u108 108),(R u65 Z26 65)⟩,⟨Z1089,(R Z5127 u84 84),Z1089,Z1089⟩,⟨(R Z2055 u56 56),Z5653,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6925,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4306 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1369,Z5242,Z1369,Z1369⟩,⟨Z2262,(R Z5974 u68 68),Z2262,Z2262⟩,⟨Z3318,(R (R Z7133 u28 28) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z518 u43 43),Z4572,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1698 65),(R Z5366 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2467,(R Z6638 u108 108),Z2467,Z2467⟩,⟨Z3525,(R Z7404 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z827 1),Z4852,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,(R (R Z5515 u29 29) u93 93),Z1871,Z1871⟩,⟨(R u116 Z2706 116),(R (R Z6808 u28 28) u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3756,(R Z7594 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4130 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z5165 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2091 57),Z5701,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6968,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4375 u29 29) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5272,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),Z6138,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3359,(R Z7167 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),Z4730,(R (R (R Z593 u68 68) u75 75) u80 80),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨Z1741,(R Z5401 u90 90),Z1741,Z1741⟩,⟨(R u57 Z2509 57),(R (R Z6731 u68 68) u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R (R Z7447 u28 28) u80 80),Z3574,Z3574⟩⟩,⟨⟨Z882,(R (R Z5057 u84 84) u90 90),Z882,Z882⟩,⟨Z1931,(R (R Z5540 u29 29) u93 93),Z1931,Z1931⟩,⟨Z2842,(R (R Z6840 u28 28) u68 68),Z2842,Z2842⟩,⟨Z3787,(R (R Z7689 u28 28) u88 88),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4187 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1187,(R Z5197 u90 90),Z1187,Z1187⟩,⟨Z2149,Z5742,Z2149,Z2149⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7019,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4404 u29 29) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1584,(R Z5315 u90 90),Z1584,Z1584⟩,⟨(R u126 Z2391 126),(R Z6362 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,(R (R (R Z7238 u28 28) u75 75) u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z687 78),Z4776,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1763,Z5433,Z1763,Z1763⟩,⟨(R Z2582 u52 52),(R (R Z6751 u68 68) u75 75),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3645,(R Z7491 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z935,(R (R Z5077 u84 84) u90 90),Z935,Z935⟩,⟨(R Z1971 u118 118),(R (R Z5571 u29 29) u93 93),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6864 u68 68),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3859,(R (R Z7729 u88 88) u108 108),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,Z7769,(R u1 Z13 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z5108 u29 29) u84 84) u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2018 71),Z5612,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z6897 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,(R Z4254 u90 90),Z270,Z270⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5227 u29 29) u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z5841,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨(R Z3261 u125 125),Z7090,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z463 u14 14),Z4506,(R Z463 u14 14),(R Z463 u14 14)⟩,⟨(R Z1655 u80 80),(R Z5344 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2440 107),(R Z6514 u88 88),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3500,(R Z7301 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4820 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1829,Z5486,Z1829,Z1829⟩,⟨(R u116 Z2647 116),(R (R (R Z6789 u68 68) u80 80) u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3710,(R Z7561 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4010,(R Z7837 u108 108),(R u65 Z30 65)⟩,⟨(R Z1102 u30 30),(R Z5137 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 Z2062 120),Z5664,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3019 57),Z6931,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4315 u29 29) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1378,Z5250,Z1378,Z1378⟩,⟨Z2316,(R Z5998 u68 68),Z2316,Z2316⟩,⟨Z3325,Z7147,Z3325,Z3325⟩⟩,⟨⟨Z548,Z4626,Z548,Z548⟩,⟨(R u65 Z1704 65),(R Z5372 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2478 u64 64),(R Z6698 u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3534,(R (R Z7412 u80 80) u88 88),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z847 65),Z4858,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,(R (R Z5521 u29 29) u93 93),Z1899,Z1899⟩,⟨(R u117 Z2758 117),(R Z6812 u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3760,(R Z7601 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4135 u29 29) u84 84) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z5172 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z5711,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6978 u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4382 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1445 u84 84),Z5286,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 Z2354 62),(R (R Z6190 u75 75) u88 88),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3376,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z598 u68 68) u80 80) u108 108),(R Z4756 u84 84),(R (R (R Z598 u68 68) u80 80) u108 108),(R (R (R Z598 u68 68) u80 80) u108 108)⟩,⟨Z1749,(R Z5411 u90 90),Z1749,Z1749⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6735 u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3609,(R Z7456 u80 80),Z3609,Z3609⟩⟩,⟨⟨Z888,(R Z5061 u84 84),Z888,Z888⟩,⟨Z1947,(R (R Z5545 u29 29) u93 93),Z1947,Z1947⟩,⟨(R (R Z2849 u53 53) u56 56),(R (R Z6845 u28 28) u68 68),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,⟨Z3818,(R (R Z7694 u28 28) u88 88),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4199 u29 29) u93 93),Z162,Z162⟩,⟨Z1199,(R Z5202 u90 90),Z1199,Z1199⟩,⟨Z2159,Z5762,Z2159,Z2159⟩,⟨(R u126 Z3205 126),(R Z7033 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4416 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1589,(R Z5322 u90 90),Z1589,Z1589⟩,⟨Z2403,Z6378,Z2403,Z2403⟩,⟨Z3428,(R (R Z7250 u28 28) u75 75),Z3428,Z3428⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4782,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1771,Z5443,Z1771,Z1771⟩,⟨(R u116 Z2589 116),(R (R Z6757 u68 68) u75 75),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3653,(R Z7508 u108 108),Z3653,Z3653⟩⟩,⟨⟨Z943,(R (R Z5082 u84 84) u90 90),Z943,Z943⟩,⟨Z1977,(R (R Z5579 u29 29) u93 93),Z1977,Z1977⟩,⟨(R u120 (R (R Z2928 u88 88) u118 118) 120),(R (R Z6878 u68 68) u108 108),(R u120 (R (R Z2928 u88 88) u118 118) 120),(R u120 (R (R Z2928 u88 88) u118 118) 120)⟩,⟨Z3863,(R Z7736 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3931,Z7788,(R u1 Z17 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2023 71),Z5627,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z6910 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z289,(R Z4266 u90 90),Z289,Z289⟩,⟨Z1355,(R (R Z5233 u29 29) u93 93),Z1355,Z1355⟩,⟨Z2254,Z5852,Z2254,Z2254⟩,⟨(R u126 Z3294 126),Z7100,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4523,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u1 Z1663 1),(R Z5353 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2446 107),Z6578,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3506,Z7340,Z3506,Z3506⟩⟩,⟨⟨(R Z779 u14 14),Z4831,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1839 u52 52),Z5494,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6795 u68 68) u88 88),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3725,(R Z7581 u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4026,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1119,(R Z5142 u84 84),Z1119,Z1119⟩,⟨Z2071,Z5680,Z2071,Z2071⟩,⟨(R u57 Z3031 57),(R Z6945 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4338,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1390 u75 75),Z5258,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2321,(R (R Z6014 u68 68) u108 108),Z2321,Z2321⟩,⟨Z3337,Z7153,Z3337,Z3337⟩⟩,⟨⟨Z555,Z4651,Z555,Z555⟩,⟨Z1723,(R Z5377 u90 90),Z1723,Z1723⟩,⟨Z2488,(R Z6717 u68 68),Z2488,Z2488⟩,⟨Z3550,(R (R Z7419 u80 80) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),Z4877,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1909 117),(R (R Z5526 u29 29) u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6817 u68 68),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3775,(R Z7614 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4146 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R Z5178 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5726,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u116 Z3106 116),(R Z6993 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4392 u29 29) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5293,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 Z2365 62),(R Z6214 u75 75),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,(R (R Z7199 u75 75) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z626 78),(R Z4762 u84 84),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1755,(R (R Z5420 u29 29) u93 93),Z1755,Z1755⟩,⟨(R u121 Z2547 121),(R Z6741 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,(R Z7463 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5066 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1951,(R (R Z5559 u29 29) u93 93),Z1951,Z1951⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6851 u68 68),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,⟨Z3825,(R (R Z7701 u88 88) u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z194,Z4212,Z194,Z194⟩,⟨(R Z1207 u56 56),(R (R Z5208 u29 29) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2171,Z5768,Z2171,Z2171⟩,⟨Z3211,(R Z7040 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z402 1),Z4422,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1601 u93 93),(R (R (R Z5328 u29 29) u90 90) u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2423 u43 43),(R Z6410 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3441,(R Z7260 u75 75),Z3441,Z3441⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4789 u90 90),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R Z1791 u43 43),Z5453,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2613,(R (R Z6763 u68 68) u75 75),Z2613,Z2613⟩,⟨Z3663,(R Z7517 u88 88),Z3663,Z3663⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5088 u29 29) u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),Z5588,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z6885,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3873,(R Z7742 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R Z7804 u108 108),(R u65 Z21 65)⟩,⟨Z1077,(R Z5120 u84 84),Z1077,Z1077⟩,⟨Z2048,Z5636,Z2048,Z2048⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6919,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z296,(R Z4286 u90 90),Z296,Z296⟩,⟨(R Z1364 u28 28),Z5237,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2258,(R Z5958 u68 68),Z2258,Z2258⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7120 u88 88),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4562,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1689 65),(R Z5361 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2458,(R Z6614 u108 108),Z2458,Z2458⟩,⟨Z3515,Z7364,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z814 1),Z4843,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1847 116),(R (R Z5510 u29 29) u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6801 u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3737,(R Z7590 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u118 118),(R Z5151 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 Z2076 120),Z5691,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3048 121),(R Z6961 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4362,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1426,Z5267,Z1426,Z1426⟩,⟨Z2336,(R Z6102 u75 75),Z2336,Z2336⟩,⟨Z3352,Z7158,Z3352,Z3352⟩⟩,⟨⟨Z564,Z4674,Z564,Z564⟩,⟨Z1729,(R Z5391 u90 90),Z1729,Z1729⟩,⟨(R Z2504 u80 80),(R Z6723 u68 68),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3568,(R (R (R Z7440 u80 80) u88 88) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z875,Z4888,Z875,Z875⟩,⟨Z1924,(R (R Z5532 u29 29) u93 93),Z1924,Z1924⟩,⟨(R u62 Z2789 62),(R (R Z6832 u68 68) u88 88),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3782,(R Z7629 u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4166 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5193 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2140,Z5732,Z2140,Z2140⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7003,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4399 u29 29) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1563,Z5302,Z1563,Z1563⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6318 u80 80),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3390,(R (R Z7216 u75 75) u88 88),Z3390,Z3390⟩⟩,⟨⟨(R Z651 u93 93),Z4771,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1759,(R (R Z5425 u29 29) u93 93),Z1759,Z1759⟩,⟨Z2560,(R Z6745 u68 68),Z2560,Z2560⟩,⟨Z3633,(R (R Z7470 u80 80) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5072 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1959,(R (R Z5565 u29 29) u93 93),Z1959,Z1959⟩,⟨(R u120 Z2860 120),(R Z6858 u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3840,(R (R Z7714 u88 88) u108 108),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4224,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1245 57),Z5214,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2186 u108 108),Z5778,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3234 u64 64),(R (R Z7049 u75 75) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4473,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1605 u93 93),(R (R (R Z5333 u29 29) u90 90) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2430,Z6430,Z2430,Z2430⟩,⟨Z3469,(R Z7273 u75 75),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4799 u29 29) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,Z5462,Z1814,Z1814⟩,⟨Z2632,(R Z6776 u68 68),Z2632,Z2632⟩,⟨Z3677,(R Z7530 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z973,(R Z5096 u84 84),Z973,Z973⟩,⟨(R u7 Z1995 7),Z5598,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z6889,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3877,(R Z7747 u28 28),Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32428 ok32428)
