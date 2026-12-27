import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s32682 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362402902) (lf 6272640672762163413028) (lf 155653)) (node (lf 22542605918217) (lf 8633850931400998748188) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040845519) (lf 1117004865827602490) (lf 16040845519) (lf 16040845519)) (node (lf 958547) (lf 2056262) (lf 958547) (lf 958547))) (node (node (lf 221195) (lf 126452897726522) (lf 14497022040) (lf 221195)) (node (lf 16040452263) (lf 8634103132980131954716) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 7896161336625625464904) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 122054918258696) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161191059) (lf 126454307012636) (lf 14161191059) (lf 14161191059)) (node (lf 4362575901) (lf 8412535047308448284716) (lf 4362575901) (lf 4362575901)) (node (lf 123160269275294) (lf 1026943867054456922) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244331) (lf 111060070252556) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 13422510152) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 1035927976698921014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040039) (lf 1130500273559961622) (lf 2040039) (lf 2040039)) (node (lf 3506533) (lf 111060741341206) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597575) (lf 85771235426332) (lf 11006427172) (lf 1597575)) (node (lf 1053937981860438154) (lf 85767947239452) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 102762974726248130400632900) (lf 1035951066443415610) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1126035161941164210) (lf 76974940848136) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 95118293049477) (lf 918844280247222283) (lf 999917870841004102) (lf 95118293049477)) (node (lf 1499315) (lf 100059450884136) (lf 1499315) (lf 1499315)) (node (lf 1117012018962530504) (lf 8265096220299510841420) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293449) (lf 8781325796003048243212) (lf 3293449) (lf 3293449))) (node (node (lf 14295408773) (lf 16643981352) (lf 14295408773) (lf 14295408773)) (node (lf 17181450424) (lf 7896071249239915102252) (lf 17181450424) (lf 17181450424)) (node (lf 140752589668568) (lf 1130480481410842632) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244351) (lf 738671705165398036) (lf 3244351) (lf 3244351))) (node (node (lf 10625612834976808796176) (lf 125358553464916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 58829174317131) (lf 9150485880549023481910) (lf 58829174317131) (lf 58829174317131)) (node (lf 13355938164705535279146) (lf 1130525562596212762) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3506547) (lf 7453232287984164061210) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630814725) (lf 9328607272) (lf 12349390886) (lf 4630814725)) (node (lf 90673421238059478307651620) (lf 7822320292945868685340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 990910679573217428) (lf 8265060184905422045248) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712130743) (lf 747672307484590088) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 1117004867103031372) (lf 1302673) (lf 1302673)) (node (lf 3691405335) (lf 136347495383080) (lf 3691405335) (lf 3691405335)) (node (lf 6241869909) (lf 9150593979034708475980) (lf 6241869909) (lf 6241869909)) (node (lf 3293461) (lf 76970511826956) (lf 3293461) (lf 3293461))) (node (node (lf 50029725442067) (lf 109963377180726) (lf 50029725442067) (lf 50029725442067)) (node (lf 55530505183301) (lf 918828888023990316) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 1130525561388253192) (lf 15772442819) (lf 15772442819)) (node (lf 3244363) (lf 7969786154746709934100) (lf 3244363) (lf 3244363))) (node (node (lf 12013854883) (lf 126458870415456) (lf 12013854883) (lf 12013854883)) (node (lf 1053955576127045770) (lf 1026920777310224438) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742765) (lf 1130514568150859812) (lf 7315742765) (lf 7315742765)) (node (lf 3506557) (lf 747687700647411744) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1122439) (lf 1053936880133685292) (lf 8781623050071129653290) (lf 1122439)) (node (lf 1062946280693858444) (lf 8486457122796149047324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881943) (lf 1026926274868363328) (lf 122610110881943) (lf 122610110881943)) (node (lf 893021) (lf 7453250292487068925960) (lf 893021) (lf 893021))) (node (node (lf 3288473613) (lf 1117015861950873696) (lf 3288473613) (lf 3288473613)) (node (lf 1107986125593821334) (lf 1053958868151468072) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 8486511196778003169364) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 8191120057635816423436) (lf 3211553) (lf 3211553))) (node (node (lf 33537051025421) (lf 15435874362) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111747289221) (lf 1026915279752085548) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 1130485979774369812) (lf 15906676901) (lf 15906676901)) (node (lf 3440987) (lf 909809593067241494) (lf 3440987) (lf 3440987))) (node (node (lf 1368103) (lf 1008892084880736284) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 1053947873035026490) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076833871) (lf 1130514568553513002) (lf 61030076833871) (lf 61030076833871)) (node (lf 11543863340) (lf 96761721258016) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 286739) (lf 15033171979) (lf 6494019616045590200356) (lf 286739)) (node (lf 1333091880732508168) (lf 7379517370382741323804) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5704933395) (lf 1026937269984591930) (lf 5704933395) (lf 5704933395)) (node (lf 679987) (lf 1130525565817438282) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 136348770959418) (lf 1071975470918910040) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 819749693805658152) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441764553) (lf 9150539933640156676168) (lf 119311441764553) (lf 119311441764553)) (node (lf 17248821441) (lf 6051198665889813790732) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161240211) (lf 12214255656) (lf 14161240211) (lf 14161240211)) (node (lf 4362526767) (lf 918828887084318764) (lf 4362526767) (lf 4362526767)) (node (lf 53332690018337) (lf 1117018059967332442) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440941) (lf 8781623033578455236620) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 136352864600136) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 7822284278442500816950) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876169) (lf 1130525562327777302) (lf 1876169) (lf 1876169)) (node (lf 3457383) (lf 738675003700281370) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335443) (lf 864776894657298443) (lf 122056797306916) (lf 1335443)) (node (lf 26941055131685) (lf 1053928081825677340) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400518164) (lf 1053967664244621370) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 81372987424776) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 1026930675263766600) (lf 122060286967896) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 100061598367784) (lf 12282388627) (lf 12282388627)) (node (lf 51133398212635) (lf 9150539935839179931724) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244301) (lf 6493947545257412608012) (lf 3244301) (lf 3244301))) (node (node (lf 10256777031044682629126) (lf 109962706092076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4765294659) (lf 8486367059599694495788) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 137997836353544) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 81368558338068) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 14362034262) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 8412634131997808754742) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962059) (lf 138000118136864) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424633) (lf 7453277323980437848090) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221568645) (lf 117656804573224) (lf 111061815083046) (lf 13221568645)) (node (lf 97318390292645) (lf 9150485866255372320796) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 9150503900445091135552) (lf 1761367) (lf 1761367)) (node (lf 1117028512710705334) (lf 74771488571400) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1433739) (lf 1008922874092453972) (lf 1433739) (lf 1433739)) (node (lf 7986405399) (lf 1116998268757737512) (lf 7986405399) (lf 7986405399)) (node (lf 6510321741) (lf 9150621000632472748108) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 6272631652368769122316) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 123157516910646) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 8633995055385167888428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162520133) (lf 1130488178260787212) (lf 59930162520133) (lf 59930162520133)) (node (lf 3490125) (lf 9932685332) (lf 3490125) (lf 3490125))) (node (node (lf 8338730055520019054755) (lf 128658162139236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928551710733) (lf 9150593966940080570422) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941739) (lf 1130496976098770982) (lf 1941739) (lf 1941739)) (node (lf 3408255) (lf 90164651393056) (lf 3408255) (lf 3408255)))) (node (node (node (lf 40134926016521) (lf 864791188308672523) (lf 107763951239216) (lf 40134926016521)) (node (lf 401455) (lf 8265105201110486532124) (lf 401455) (lf 401455)) (node (lf 9076798002144061571222) (lf 8412724209487914467392) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105595) (lf 96766150443016) (lf 2105595) (lf 2105595))) (node (node (lf 9731940489) (lf 10469310492) (lf 9731940489) (lf 9731940489)) (node (lf 16711688377) (lf 128649974726696) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001999) (lf 8634112170965712289876) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195173) (lf 96766418878476) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663780156267462668) (lf 112163071557696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7822338331541218279556) (lf 9150593961442522431532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 1130494775867523092) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 7453223278585886048278) (lf 3318163) (lf 3318163))) (node (node (lf 88858040197222780681601030) (lf 1116978477548240924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062970472097464460) (lf 963880277192015930) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943823) (lf 138000521019440) (lf 16040943823) (lf 16040943823)) (node (lf 1105978) (lf 111063023042592) (lf 1105978) (lf 1105978))))) (node (node (node (node (lf 1106053) (lf 15301959780) (lf 792723699068698660) (lf 1106053)) (node (lf 58827831877675) (lf 8264961085922410414108) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 1008923970718318650) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 16846274670) (lf 2023635) (lf 2023635))) (node (node (lf 42334217707533) (lf 954868679756480523) (lf 118760409858116) (lf 42334217707533)) (node (lf 11879702701) (lf 918828887084204072) (lf 11879702701) (lf 11879702701)) (node (lf 136903762043081) (lf 1008916274136957000) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227907) (lf 7453151215494289850380) (lf 3227907) (lf 3227907))) (node (node (lf 10182981046450943836164) (lf 13690830888) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11732417493144888000542) (lf 1008900880973905964) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1585320401457315872) (lf 9150621011627589025888) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211569) (lf 6051225691885624573972) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 123158993305676) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061188665412) (lf 8486367065097252634678) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1925227) (lf 1130494776270176282) (lf 1925227) (lf 1925227)) (node (lf 3457387) (lf 84667093221402) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1089541) (lf 85771235835932) (lf 7453250308979743342630) (lf 1089541)) (node (lf 24741897609229) (lf 7822284264148849655836) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330785989) (lf 7822320312737077985344) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147447) (lf 7453160220494521352200) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980775231620) (lf 954875280517398604) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416491669) (lf 105557411708968) (lf 12416491669) (lf 12416491669)) (node (lf 50033349713947) (lf 1008918473160212556) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 84671790792716) (lf 3211535) (lf 3211535))) (node (node (lf 118208171532435) (lf 11543461932) (lf 118208171532435) (lf 118208171532435)) (node (lf 13624713411) (lf 900814489514475564) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 1130500272620437512) (lf 6913024067) (lf 6913024067)) (node (lf 3162439) (lf 7453223277486374420500) (lf 3162439) (lf 3162439))) (node (node (lf 6644097059) (lf 128657222615126) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385788735498) (lf 8265096208204882935862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234498250) (lf 138002265882656) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3539321) (lf 972878684917268506) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074183301) (lf 128652189450280) (lf 8191327237512327004198) (lf 11074183301)) (node (lf 97318390243469) (lf 8412634117704157593628) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 8412670166292385923136) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693419988264583256) (lf 90169080578056) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695879) (lf 1008923973335646294) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 112156226453544) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 8412679184486756958292) (lf 6241755165) (lf 6241755165)) (node (lf 3195163) (lf 7453232280287582666764) (lf 3195163) (lf 3195163))) (node (node (lf 86871888846986) (lf 12885426234) (lf 86871888846986) (lf 86871888846986)) (node (lf 125907840311491) (lf 8412670155297269645356) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604253569890156580) (lf 1130496974353940492) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473749) (lf 118757188632596) (lf 3473749) (lf 3473749))) (node (node (lf 88255274378863047984037892) (lf 136355146301546) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124504285601153036) (lf 900825483422728250) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1941733) (lf 137999849930790) (lf 1941733) (lf 1941733)) (node (lf 9060024331) (lf 882796790993436704) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 9740205152083120300038) (lf 1053942377691824182) (lf 8191327243009885143088) (lf 9740205152083120300038)) (node (lf 385063) (lf 1026906483659063324) (lf 385063) (lf 385063)) (node (lf 1777753) (lf 8486529200181396406336) (lf 1777753) (lf 1777753)) (node (lf 2105565) (lf 107761266884616) (lf 2105565) (lf 2105565))) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (node (lf 33539064422427) (lf 1117021358502264872) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376087639) (lf 1026938369496268886) (lf 6376087639) (lf 6376087639)) (node (lf 3211559) (lf 972878683977744396) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230797) (lf 123158187999296) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412670172896167501956) (lf 8634112148975479734316) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007335) (lf 16845537300) (lf 15504007335) (lf 15504007335)) (node (lf 3440993) (lf 7453250300183650320406) (lf 3440993) (lf 3440993))) (node (node (lf 88859811120685952352403462) (lf 7379472334386467536924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 1117002666804314170) (lf 5302214727) (lf 5302214727)) (node (lf 1958125) (lf 1130525564072607792) (lf 1958125) (lf 1958125)) (node (lf 12885426187) (lf 111055641034784) (lf 12885426187) (lf 12885426187))))) (node (node (node (node (lf 1597573) (lf 15704612970) (lf 972878685588357156) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 864776894657544220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1744981) (lf 126450683035706) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 630578716770140168) (lf 2056371) (lf 2056371))) (node (node (lf 81000833945388945089052676) (lf 1026926274868150283) (lf 13556596806) (lf 81000833945388945089052676)) (node (lf 12953460881) (lf 1008900880973791272) (lf 12953460881) (lf 12953460881)) (node (lf 136904298930377) (lf 8634103157169387765832) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 6272568601973985820684) (lf 3178761) (lf 3178761))) (node (node (lf 14295408787) (lf 15033172008) (lf 14295408787) (lf 14295408787)) (node (lf 1441187618913386528) (lf 1116987273641410604) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1153045214564942040) (lf 137998105485324) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359035) (lf 693635711173345300) (lf 3359035) (lf 3359035))) (node (node (lf 14966579351) (lf 136353133035596) (lf 14966579351) (lf 14966579351)) (node (lf 13490495625) (lf 7822320307239519846454) (lf 13490495625) (lf 13490495625)) (node (lf 61030076604459) (lf 1130511268944838682) (lf 61030076604459) (lf 61030076604459)) (node (lf 3482023) (lf 6272631660065350516762) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 1053928084040663068) (lf 7453277330577507614758) (lf 4630585349)) (node (lf 26941055082509) (lf 8486367050803601473564) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237781) (lf 9150485886046581620800) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798679) (lf 6272586614173472079880) (lf 7986798679) (lf 7986798679))) (node (node (lf 647199) (lf 1026932871938015243) (lf 647199) (lf 647199)) (node (lf 11946721428) (lf 6040272936) (lf 11946721428) (lf 11946721428)) (node (lf 12765561280206010400794) (lf 1117004865827717196) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326223) (lf 738667307118886924) (lf 3326223) (lf 3326223))) (node (node (lf 963857191810515078) (lf 128654404042796) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15235375299) (lf 8633977040986658373676) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 909801899371872264) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 7969741118750436147220) (lf 3342663) (lf 3342663))) (node (node (lf 11476967587) (lf 15435874394) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 8412679167994082541622) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9224444022773874507946) (lf 1130494776941264932) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3391869) (lf 10335338522) (lf 3391869) (lf 3391869)))) (node (node (node (lf 73735) (lf 900814492534374444) (lf 972878685991010346) (lf 73735)) (node (lf 792728653582860428) (lf 7896161312436369653788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151126) (lf 963875879414054976) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956054201) (lf 7453232278088559411208) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7600842271574581133446) (lf 125353654517850) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107986675685277862) (lf 1053954470104891432) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832804045) (lf 1035944469373599828) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 765688907164893196) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236565) (lf 14362001466) (lf 18143888236565) (lf 18143888236565)) (node (lf 112713432342661) (lf 963864884297777196) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789637) (lf 137998105100300) (lf 15369789637) (lf 15369789637)) (node (lf 3424599) (lf 693636808134836246) (lf 3424599) (lf 3424599))) (node (node (lf 15369347237) (lf 900805692213231644) (lf 15369347237) (lf 15369347237)) (node (lf 112713566560397) (lf 105559156588602) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 1130525563401519142) (lf 15906676909) (lf 15906676909)) (node (lf 10470121500) (lf 999890383049900064) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 109960357789828) (lf 6040272907) (lf 1507398) (lf 109960357789828)) (node (lf 11879702695) (lf 8412724189696705167388) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348809) (lf 8412634141893413404744) (lf 53332287348809) (lf 53332287348809)) (node (lf 974943) (lf 111059801817096) (lf 974943) (lf 974943))) (node (node (lf 5570256915) (lf 117658213859356) (lf 5570256915) (lf 5570256915)) (node (lf 4362575931) (lf 7527091331768779194412) (lf 4362575931) (lf 4362575931)) (node (lf 123710025162911) (lf 8486511197877514797142) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424553) (lf 9395814412) (lf 3424553) (lf 3424553))) (node (node (lf 120956816408716) (lf 136352327729216) (lf 120956816408716) (lf 120956816408716)) (node (lf 56630151028807) (lf 954863182198292534) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526567) (lf 137998775877654) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375461) (lf 12349259798) (lf 3375461) (lf 3375461))) (node (node (lf 1035927981061849222) (lf 774704903854850076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731143) (lf 1008918473160097850) (lf 7449731143) (lf 7449731143)) (node (lf 1941681) (lf 1130522266879852612) (lf 1941681) (lf 1941681)) (node (lf 13691347020) (lf 14496235552) (lf 13691347020) (lf 13691347020)))))) (node (node (node (node (node (lf 286725) (lf 1106010) (lf 747687702794911780) (lf 286725)) (node (lf 26940786663433) (lf 9150359765465805717532) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 963886874261880890) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 138003608223814) (lf 974947) (lf 974947))) (node (node (lf 352267) (lf 126453166161978) (lf 14899675230) (lf 352267)) (node (lf 1450033) (lf 9150611967044938924060) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 954873078205808712) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018049) (lf 130851011411976) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403111059) (lf 128653330300956) (lf 10403111059) (lf 10403111059)) (node (lf 4094009373) (lf 8633895976193365557292) (lf 4094009373) (lf 4094009373)) (node (lf 1008928926440472734) (lf 1035951066443415642) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260715) (lf 8781559983183671934988) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 123158724870216) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 1053942375476838454) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892553) (lf 137998776188950) (lf 1892553) (lf 1892553)) (node (lf 3539301) (lf 118757322850326) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1204363) (lf 819740903416971292) (lf 999889283538534436) (lf 1204363)) (node (lf 1053936882281627786) (lf 1008892084880883740) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 102762974726248130400632852) (lf 1053965465221333050) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 991349) (lf 5682263782215928414216) (lf 991349) (lf 991349))) (node (node (lf 112710479093893) (lf 954873077803057163) (lf 1071975465952673862) (lf 112710479093893)) (node (lf 1466531) (lf 864791188308672552) (lf 1466531) (lf 1466531)) (node (lf 1117015867454570696) (lf 8412670172889455689804) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326217) (lf 6051225687487578062860) (lf 3326217) (lf 3326217))) (node (node (lf 954848892909928580) (lf 100067101294636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17181450416) (lf 864785692495446060) (lf 17181450416) (lf 17181450416)) (node (lf 140752589652184) (lf 1130484879457419272) (lf 140752589652184) (lf 140752589652184)) (node (lf 3277119) (lf 747678904554356756) (lf 3277119) (lf 3277119))) (node (node (lf 10625756950164884652048) (lf 126458065109076) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 50032947060803) (lf 7822338321638029361206) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355929156955920744490) (lf 1130534358689366042) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3252619) (lf 828755800259641370) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 112159246352424) (lf 972878685722574886) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 900805693421453340) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 972894631594852500) (lf 8412634137495366893632) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577781975) (lf 765686706262507528) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433745) (lf 963886877550231636) (lf 1433745) (lf 1433745)) (node (lf 30239992635415) (lf 918839882200645672) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869901) (lf 8634103159368411021388) (lf 6241869901) (lf 6241869901)) (node (lf 3162391) (lf 909804095509102604) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 112162400469046) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 8265060173910305767468) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 1130534357481406472) (lf 15772442787) (lf 15772442787)) (node (lf 3293515) (lf 101165002440724) (lf 3293515) (lf 3293515))) (node (node (lf 15235080355) (lf 128657893703776) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 1116992771199811638) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 16845668388) (lf 7315693645) (lf 7315693645)) (node (lf 3539325) (lf 765702099425329184) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1237127) (lf 1116987274916986924) (lf 909828291610361904) (lf 1237127)) (node (lf 1433647) (lf 8634031075386093895708) (lf 1433647) (lf 1433647)) (node (lf 135804250415255) (lf 1035933474257322048) (lf 135804250415255) (lf 135804250415255)) (node (lf 892989) (lf 8781415865796572561416) (lf 892989) (lf 892989))) (node (node (lf 2214731785) (lf 1053967664244621323) (lf 2214731785) (lf 2214731785)) (node (lf 12953526455) (lf 1117009263874179112) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034775) (lf 8634085149367948017748) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 7231916387398939181068) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 15704342586) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 1053936877918961708) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369543845) (lf 1130488178797658132) (lf 15369543845) (lf 15369543845)) (node (lf 3473755) (lf 10066591766) (lf 3473755) (lf 3473755))) (node (node (lf 30239321546787) (lf 1026906483658653724) (lf 30239321546787) (lf 30239321546787)) (node (lf 1062970472097464516) (lf 1116998268757737530) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449927759) (lf 16845717546) (lf 7449927759) (lf 7449927759)) (node (lf 12214919222) (lf 909823886718533664) (lf 12214919222) (lf 12214919222))))) (node (node (node (node (lf 548883) (lf 15033524320) (lf 7453250307880231714852) (lf 548883)) (node (lf 1333091880732491784) (lf 7527091322972686172188) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6107619411) (lf 1035944469373550650) (lf 6107619411) (lf 6107619411)) (node (lf 13651122103079349665842) (lf 1130534361910591562) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1400971) (lf 900825487650652224) (lf 1071978769453793374) (lf 1400971)) (node (lf 11215841098488869093392) (lf 94561892663336) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136903762043093) (lf 963880277460566088) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162371) (lf 6124985642184786214924) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 475176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532535) (lf 954857684640153644) (lf 532535) (lf 532535)) (node (lf 53332555800609) (lf 1053968763756265562) (lf 53332555800609) (lf 53332555800609)) (node (lf 3457325) (lf 8781650055176219508748) (lf 3457325) (lf 3457325))) (node (node (lf 253979) (lf 116561923440716) (lf 253979) (lf 253979)) (node (lf 40136939708425) (lf 864791190053584950) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711983305) (lf 1130534358420930582) (lf 16711983305) (lf 16711983305)) (node (lf 3359083) (lf 747682203089240090) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597587) (lf 864776899690758172) (lf 130852890460196) (lf 1597587)) (node (lf 26941055131661) (lf 1116978477548388380) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237843) (lf 1117018059967332410) (lf 121510599237843) (lf 121510599237843)) (node (lf 991351) (lf 5682272789415183171592) (lf 991351) (lf 991351))) (node (node (lf 7526974222789667537028) (lf 1053952273028038728) (lf 130856380121176) (lf 7526974222789667537028)) (node (lf 12416606373) (lf 1026920777309929512) (lf 12416606373) (lf 12416606373)) (node (lf 52232909905995) (lf 963882476483821644) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260685) (lf 7231817308207136849932) (lf 3260685) (lf 3260685))) (node (node (lf 10256777044239291965446) (lf 112161729380396) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 5033746499) (lf 8633941012189639344172) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 1130493675550572552) (lf 6778806339) (lf 6778806339)) (node (lf 3178821) (lf 909808493555613716) (lf 3178821) (lf 3178821))) (node (node (lf 2885984291) (lf 123159664394326) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 8633995060882726027318) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411962027) (lf 138000520839200) (lf 131407411962027) (lf 131407411962027)) (node (lf 3449251) (lf 101165405093914) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 9328869416) (lf 8191264187117543702566) (lf 10000375941)) (node (lf 97318390292621) (lf 7822338307344378200092) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 7896161332227578953792) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 909801896485847048) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 1026937272333533268) (lf 1695883) (lf 1695883)) (node (lf 65424633159703) (lf 918844280247222312) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 9150639015030982262860) (lf 6510321693) (lf 6510321693)) (node (lf 3293463) (lf 7453223273088327909388) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897477251082) (lf 125356540198966) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 112713432342723) (lf 9150503889449974857772) (lf 112713432342723) (lf 112713432342723)) (node (lf 59930162274341) (lf 137998104789004) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375445) (lf 972858889278636052) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 136354743648356) (lf 1351717) (lf 1351717)) (node (lf 51132458639373) (lf 8634103147273783115830) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726117) (lf 1130500274633703462) (lf 15906726117) (lf 15906726117)) (node (lf 3441023) (lf 909817289648668704) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9740061023700435124228) (lf 1026920777309929483) (lf 11811733552) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 8412679153700431380508) (lf 3154468903) (lf 3154468903)) (node (lf 1108004270019068054) (lf 8486511185782886891584) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056429) (lf 7969786148149640167432) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 136347495645224) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510338135) (lf 9150621005030519259220) (lf 6510338135) (lf 6510338135)) (node (lf 3227941) (lf 7969786150348663422988) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663781805736230924) (lf 116561118134336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8412634141899923931268) (lf 8486529189186280128556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012121219142) (lf 1130496974890811412) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342687) (lf 90170020102166) (lf 3342687) (lf 3342687))) (node (node (lf 88859811084653856798556166) (lf 6715389547731715719196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854107422429315212) (lf 109957203165242) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 909823889604427824) (lf 16040943791) (lf 16040943791)) (node (lf 475147) (lf 118759604551712) (lf 475147) (lf 475147))))) (node (node (node (node (lf 1138821) (lf 15436144742) (lf 7453277329477995986980) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 8412535038512355262492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134467) (lf 1117010363385823290) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 1130534363252768862) (lf 2023603) (lf 2023603))) (node (node (lf 42334217674757) (lf 963875879145439243) (lf 122058944790596) (lf 42334217674757)) (node (lf 12953460911) (lf 954857684640038952) (lf 12953460911) (lf 12953460911)) (node (lf 123709622493385) (lf 1117002666804461640) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260675) (lf 81373255860236) (lf 3260675) (lf 3260675))) (node (node (lf 1243039678052057092) (lf 14227767336) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1581121) (lf 1026915279751823404) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098144) (lf 9150639026026098540640) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3244337) (lf 6125012668180596998164) (lf 3244337) (lf 3244337))) (node (node (lf 778271) (lf 125358016593996) (lf 778271) (lf 778271)) (node (lf 1477229061188648968) (lf 8633941017687197483062) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 61030211084331) (lf 1130496975293464602) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506539) (lf 909811792090497050) (lf 3506539) (lf 3506539)))) (node (node (node (lf 872488965) (lf 1008892087498440732) (lf 93469628776486) (lf 872488965)) (node (lf 33538124898317) (lf 864776896402423836) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510330785941) (lf 900825484630753344) (lf 121510330785941) (lf 121510330785941)) (node (lf 974951) (lf 82472499068936) (lf 974951) (lf 974951))) (node (node (lf 253969) (lf 112156226453515) (lf 253969) (lf 253969)) (node (lf 12349489316) (lf 109955995090984) (lf 12349489316) (lf 12349489316)) (node (lf 12765570287955625001034) (lf 1026932871938129996) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244303) (lf 7969687071156861091852) (lf 3244303) (lf 3244303))) (node (node (lf 118209782145171) (lf 123156845821996) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161584323) (lf 8265042159511796252716) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 138001058430984) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 90169885884436) (lf 3211591) (lf 3211591))) (node (node (lf 3422904355) (lf 136353804124246) (lf 3422904355) (lf 3422904355)) (node (lf 113813212455107) (lf 8412670160794827784246) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224444023324234498218) (lf 2056224) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3187075) (lf 999900282681540634) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 136348502523944) (lf 7453277332776530870314) (lf 13221666949)) (node (lf 130304007577765) (lf 8486421093999130017820) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641372183) (lf 8486457142587358347328) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307144792) (lf 7969732104954111623176) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1433759) (lf 1053959967663112203) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 1008918473160097832) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 9150548947436481200212) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 91268860657676) (lf 3244315) (lf 3244315))) (node (node (lf 85772310036618) (lf 13422362682) (lf 85772310036618) (lf 85772310036618)) (node (lf 125908377182403) (lf 8486457131592242069548) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 792710508083281932) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490133) (lf 122055723565076) (lf 3490133) (lf 3490133))) (node (node (lf 11611185315) (lf 774704900767809564) (lf 11611185315) (lf 11611185315)) (node (lf 100344827939107644646129676) (lf 918839882200645690) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941709) (lf 909818392046288934) (lf 1941709) (lf 1941709)) (node (lf 100064618266635) (lf 91264163037216) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 79174032212100) (lf 105557411708939) (lf 8781623053369664536624) (lf 79174032212100)) (node (lf 7449468967) (lf 1035913683048022044) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 8634103152771341254720) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941725) (lf 909801896486158344) (lf 1941725) (lf 1941725))) (node (node (lf 1812111379) (lf 109961632350236) (lf 1812111379) (lf 1812111379)) (node (lf 3959840811) (lf 819749694074175532) (lf 3959840811) (lf 3959840811)) (node (lf 6376087631) (lf 1035945568885227606) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 999900281742016524) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 125357211287616) (lf 121506572181645) (lf 121506572181645)) (node (lf 47833655337027) (lf 9150638997438796218412) (lf 47833655337027) (lf 47833655337027)) (node (lf 16577847527) (lf 1130525562193559572) (lf 16577847527) (lf 16577847527)) (node (lf 3490145) (lf 7453277321781414592534) (lf 3490145) (lf 3490145))) (node (node (lf 127005875298467) (lf 7527046286976412385308) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 954875276826345530) (lf 6375989323) (lf 6375989323)) (node (lf 2105583) (lf 1130534360165761072) (lf 2105583) (lf 2105583)) (node (lf 13422878792) (lf 573472) (lf 13422878792) (lf 13422878792))))) (node (node (node (node (lf 1138823) (lf 16644104312) (lf 107763145932836) (lf 1138823)) (node (lf 129204227498147) (lf 900805692213379100) (lf 129204227498147) (lf 129204227498147)) (node (lf 46734814781461) (lf 128649974726714) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 6272523563778688778248) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 1035933476472012864) (lf 14496235590) (lf 81000834017446539126980612)) (node (lf 864788446912544912) (lf 1026915279751708712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9150593986187843240136) (lf 9150620998433449492552) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3211529) (lf 7453160222693544607756) (lf 3211529) (lf 3211529))) (node (node (lf 10537312389) (lf 15301640232) (lf 10537312389) (lf 10537312389)) (node (lf 141300197695665) (lf 7379562415175108132908) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709958095064) (lf 137999045009434) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391803) (lf 7453178241490100633620) (lf 3391803) (lf 3391803))) (node (node (lf 122056462254230) (lf 117661971955796) (lf 122056462254230) (lf 122056462254230)) (node (lf 14564270217) (lf 7896107283534492270646) (lf 14564270217) (lf 14564270217)) (node (lf 58830516477995) (lf 137999044624410) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359091) (lf 6493992588950267789338) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409392645) (lf 1116978478555529244) (lf 7969786164642314584102) (lf 1409392645)) (node (lf 59926672416805) (lf 8633941003393546321948) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311307415701) (lf 7822338327135587500096) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 7453178234893030866952) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 1026932874555457612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349374612) (lf 123151745237032) (lf 12349374612) (lf 12349374612)) (node (lf 12765570287405265141786) (lf 8412724216084984234060) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195157) (lf 747674506507845644) (lf 3195157) (lf 3195157))) (node (node (lf 963870385950048390) (lf 136350985551916) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1017928978064244931) (lf 9150485875051465343020) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15772475619) (lf 1130514566271811592) (lf 15772475619) (lf 15772475619)) (node (lf 3457353) (lf 7453250299084138692628) (lf 3457353) (lf 3457353))) (node (node (lf 12013838499) (lf 15704342618) (lf 12013838499) (lf 12013838499)) (node (lf 8634004080183119200394) (lf 8486466144289054965814) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 1130496975964553252) (lf 1941613) (lf 1941613)) (node (lf 3416479) (lf 111061009776666) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 900814488306286603) (lf 999900283755282474) (lf 188423)) (node (lf 1062946280693907620) (lf 954848888949997596) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110882003) (lf 8265105220901695832128) (lf 122610110882003) (lf 122610110882003)) (node (lf 16711884985) (lf 91268592222216) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187857) (lf 128649974726667) (lf 1187857) (lf 1187857)) (node (lf 1107986675685277846) (lf 1117004865827602472) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14832803997) (lf 1053958868151517268) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 7453250294686092181516) (lf 3391773) (lf 3391773))) (node (node (lf 18143888236557) (lf 737338) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377215173) (lf 8265105209906579554348) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789605) (lf 1130514566540247052) (lf 15369789605) (lf 15369789605)) (node (lf 3490135) (lf 6051225692985136201750) (lf 3490135) (lf 3490135))) (node (node (lf 125905692565637) (lf 918820090991149084) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793849485) (lf 1008911876090232890) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 1130534359494672422) (lf 15906480301) (lf 15906480301)) (node (lf 1105960) (lf 93463186325536) (lf 1105960) (lf 1105960)))) (node (node (node (lf 109960827576454) (lf 9328869434) (lf 118759604551750) (lf 109960827576454)) (node (lf 16040468655) (lf 8486511165991677591580) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 8486421118188385828936) (lf 66526963769431) (lf 66526963769431)) (node (lf 909407) (lf 8191264170624869285896) (lf 909407) (lf 909407))) (node (node (lf 10134659219) (lf 10469720092) (lf 10134659219) (lf 10134659219)) (node (lf 4094124077) (lf 7822239236948668891180) (lf 4094124077) (lf 4094124077)) (node (lf 123160269340878) (lf 9150593984532266614870) (lf 123160269340878) (lf 123160269340878)) (node (lf 3457321) (lf 972854491232124940) (lf 3457321) (lf 3457321))) (node (node (lf 990878240020267148) (lf 112163608428616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687899719) (lf 100061598400566) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941351) (lf 1130493676490096662) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391845) (lf 972878684648833046) (lf 3391845) (lf 3391845))) (node (node (lf 1035927981531652230) (lf 8264916049926136627228) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449862223) (lf 1026932871938015290) (lf 7449862223) (lf 7449862223)) (node (lf 2105521) (lf 1130525565414785092) (lf 2105521) (lf 2105521)) (node (lf 14228185172) (lf 14898937888) (lf 14228185172) (lf 14228185172)))))) (node (node (node (node (node (lf 548869) (lf 1138778) (lf 7453232293481722200100) (lf 548869)) (node (lf 26940786647049) (lf 819740897981153308) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839167571) (lf 116554273030202) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 138004682096710) (lf 974931) (lf 974931))) (node (node (lf 614411) (lf 128649974464519) (lf 15973417070) (lf 614411)) (node (lf 35737416622121) (lf 9150620974244193681436) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769417) (lf 8265096218100487585864) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105569) (lf 8191327221019652587528) (lf 2105569) (lf 2105569))) (node (node (lf 12013723795) (lf 136349911810076) (lf 12013723795) (lf 12013723795)) (node (lf 4362559543) (lf 864785690750566444) (lf 4362559543) (lf 4362559543)) (node (lf 122609909481630) (lf 1053965465221333082) (lf 122609909481630) (lf 122609909481630)) (node (lf 3309867) (lf 118756651761676) (lf 3309867) (lf 3309867))) (node (node (lf 270367) (lf 125357748158536) (lf 270367) (lf 270367)) (node (lf 98531217821735768159698950) (lf 1116992771199549494) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711999689) (lf 1130514567211335702) (lf 16711999689) (lf 16711999689)) (node (lf 3359079) (lf 122055857782806) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335435) (lf 85765799510027) (lf 111061680865316) (lf 1335435)) (node (lf 1053937981793255562) (lf 1026906483658801180) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102762974708232082422267924) (lf 1117015860944044090) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958565) (lf 666607513789169672) (lf 958565) (lf 958565))) (node (node (lf 112711552835717) (lf 963880280480464968) (lf 122059347443786) (lf 112711552835717)) (node (lf 1466515) (lf 918834384642424872) (lf 1466515) (lf 1466515)) (node (lf 1117015867454554312) (lf 8486457149184428113996) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 6125012663782550487052) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 11543199788) (lf 1237015) (lf 1237015)) (node (lf 140750441873584) (lf 8265006130714777223212) (lf 140750441873584) (lf 140750441873584)) (node (lf 1859683) (lf 1130485978969063432) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 765693303332274196) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225552) (lf 128657088397396) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 58829040083011) (lf 918834385582129206) (lf 58829040083011) (lf 58829040083011)) (node (lf 13355938164155175485482) (lf 137999715434528) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375481) (lf 7453250302382673575962) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000343173) (lf 112159514787880) (lf 107763280150566) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 8265042150715703230492) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990909030104334484) (lf 8486421113790339317824) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781943) (lf 792708304429383688) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695889) (lf 116554273030155) (lf 1695889) (lf 1695889)) (node (lf 3691307031) (lf 954868679756480552) (lf 3691307031) (lf 3691307031)) (node (lf 6241869853) (lf 9150611993433217990732) (lf 6241869853) (lf 6241869853)) (node (lf 3211543) (lf 9395503116) (lf 3211543) (lf 3211543))) (node (node (lf 50031738707987) (lf 116560447045686) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042086981) (lf 8412634126500250615852) (lf 55531042086981) (lf 55531042086981)) (node (lf 8634112179769926238370) (lf 1130484879725854732) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391821) (lf 12349243412) (lf 3391821) (lf 3391821))) (node (node (lf 12013887651) (lf 136354475212896) (lf 12013887651) (lf 12013887651)) (node (lf 59928551710789) (lf 8412724203990356328502) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693613) (lf 1130525563267301412) (lf 7315693613) (lf 7315693613)) (node (lf 3359103) (lf 792723697592205344) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1368199) (lf 100059450884107) (lf 12349472816) (lf 1368199)) (node (lf 3288719403) (lf 9150539909450900865052) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568621101266) (lf 1053947873035239488) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 761917) (lf 792708305905909768) (lf 761917) (lf 761917))) (node (node (lf 3288473609) (lf 1053967666459263076) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 1117010363385823272) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034767) (lf 9150593983432754987092) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277089) (lf 792710504929165324) (lf 3277089) (lf 3277089))) (node (node (lf 51129505521677) (lf 16643981370) (lf 51129505521677) (lf 51129505521677)) (node (lf 125908377182341) (lf 8412724198492798189612) (lf 125908377182341) (lf 125908377182341)) (node (lf 1062975421309026468) (lf 137998641659924) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490139) (lf 6272631657866327261206) (lf 3490139) (lf 3490139))) (node (node (lf 56628540153895) (lf 1035913683047612444) (lf 56628540153895) (lf 56628540153895)) (node (lf 990904631520952460) (lf 918844280247222330) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503516619794991923246) (lf 1130525563669954602) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 12214255627) (lf 11811553312) (lf 12214255627) (lf 12214255627))))) (node (node (node (node (lf 548899) (lf 15301927012) (lf 7969759141945038684196) (lf 548899)) (node (lf 1400875) (lf 7822239228152575868956) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 1053958868151468090) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 16846094424) (lf 2056439) (lf 2056439))) (node (node (lf 1663115) (lf 900825483422728203) (lf 13153910852) (lf 1663115)) (node (lf 11215908654132681342992) (lf 864785690750451752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709622509769) (lf 8265105225299742343240) (lf 123709622509769) (lf 123709622509769)) (node (lf 3187075) (lf 6272559594774731063308) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 12885426216) (lf 1220629) (lf 1220629)) (node (lf 3959873583) (lf 963864884029112364) (lf 3959873583) (lf 3959873583)) (node (lf 1585320401457348696) (lf 1117019159478976602) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522861) (lf 5682272796012252938260) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 117661435084876) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 8265006136212335362102) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040009) (lf 137999044313114) (lf 2040009) (lf 2040009)) (node (lf 3391851) (lf 765696601867157530) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597603) (lf 918820095219302428) (lf 8191327236412815376420) (lf 1597603)) (node (lf 59926672416811) (lf 7379562406379015110684) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311307530437) (lf 1053968763756265530) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147495) (lf 6272568599774962565128) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046280383705464964) (lf 1117002667811340360) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416606357) (lf 1053942375476805672) (lf 12416606357) (lf 12416606357)) (node (lf 52232909905947) (lf 8412679180088710447180) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 693631313126834188) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279781031942) (lf 116559775957036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5570617411) (lf 9150449846254446313516) (lf 5570617411) (lf 5570617411)) (node (lf 6778806307) (lf 1130494775062216712) (lf 6778806307) (lf 6778806307)) (node (lf 3195205) (lf 9932374036) (lf 3195205) (lf 3195205))) (node (node (lf 2886000675) (lf 125358687682646) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 9150503894947532996662) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 138001863180320) (lf 131407411765419) (lf 131407411765419)) (node (lf 3473785) (lf 909828290133966874) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074117765) (lf 125351036780555) (lf 118758396592166) (lf 11074117765)) (node (lf 95119232770189) (lf 7896125283639350624284) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 954868680159297600) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988264583256) (lf 9127067656) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302663) (lf 1053958868151468043) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 1117002666804314152) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820749) (lf 963886874530332756) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 90169349013516) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897410068490) (lf 128655075131446) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111478853827) (lf 954857685043019820) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134604257418382426180) (lf 1130493675819008012) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391829) (lf 111060607123476) (lf 3391829) (lf 3391829))) (node (node (lf 55528357437477) (lf 128658296356966) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928551661581) (lf 9150611981338590085174) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 138001058676774) (lf 15906726093) (lf 15906726093)) (node (lf 1105931) (lf 11006148640) (lf 1105931) (lf 1105931)))) (node (node (node (lf 9740205138888510980100) (lf 1026920779927552054) (lf 8191264192615101841456) (lf 9740205138888510980100)) (node (lf 385067) (lf 8486466129995403804700) (lf 385067) (lf 385067)) (node (lf 1108007568621101206) (lf 8634085138372831739968) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2056413) (lf 12349145096) (lf 2056413) (lf 2056413))) (node (node (lf 11879456905) (lf 100066027552796) (lf 11879456905) (lf 11879456905)) (node (lf 4094124075) (lf 1117015860944044072) (lf 4094124075) (lf 4094124075)) (node (lf 6510338127) (lf 9150639019429028773972) (lf 6510338127) (lf 6510338127)) (node (lf 3309861) (lf 909828289194442764) (lf 3309861) (lf 3309861))) (node (node (lf 86322065875085) (lf 117660629778496) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670170696942895236) (lf 8634103141776224976940) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208400242012121219110) (lf 1130500273425743892) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375457) (lf 7453232285785140805654) (lf 3375457) (lf 3375457))) (node (node (lf 88859811120682653817520134) (lf 774704901707366428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097415308) (lf 1008916274136809530) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040911055) (lf 1130514568956166192) (lf 16040911055) (lf 16040911055)) (node (lf 1138746) (lf 122058139484192) (lf 1138746) (lf 1138746))))) (node (node (node (node (lf 1204357) (lf 15435874315) (lf 7969786163542802956324) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 8486322014807327686684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 123151745499194) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 5460866824533992112136) (lf 2056419) (lf 2056419))) (node (node (lf 42334217805837) (lf 105559156588555) (lf 130855037943876) (lf 42334217805837)) (node (lf 12953460909) (lf 963864884028997672) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930389) (lf 9150593976835685220424) (lf 136904298930389) (lf 136904298930389)) (node (lf 3318163) (lf 7969660049559096819724) (lf 3318163) (lf 3318163))) (node (node (lf 10537312403) (lf 14362001448) (lf 10537312403) (lf 10537312403)) (node (lf 4362575905) (lf 1035922479140782124) (lf 4362575905) (lf 4362575905)) (node (lf 123710025212121) (lf 9150639028225121796196) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260721) (lf 6272586620770541846548) (lf 3260721) (lf 3260721))) (node (node (lf 10671579287) (lf 126457528238156) (lf 10671579287) (lf 10671579287)) (node (lf 14564270277) (lf 9150449851752004452406) (lf 14564270277) (lf 14564270277)) (node (lf 59930564976683) (lf 1130500273828397082) (lf 59930564976683) (lf 59930564976683)) (node (lf 3211631) (lf 10335027226) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1409359877) (lf 1008892087766876188) (lf 8781415882289246978086) (lf 1409359877)) (node (lf 59926403964941) (lf 8265006121918684200988) (lf 59926403964941) (lf 59926403964941)) (node (lf 117112149942421) (lf 8265042170506912530496) (lf 117112149942421) (lf 117112149942421)) (node (lf 974935) (lf 7969669054559328321544) (lf 974935) (lf 974935))) (node (node (lf 647185) (lf 112159514902604) (lf 647185) (lf 647185)) (node (lf 12349489300) (lf 112155286781992) (lf 12349489300) (lf 12349489300)) (node (lf 12765570287955625000986) (lf 1035940071327088716) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260687) (lf 8191048000041778364428) (lf 3260687) (lf 3260687))) (node (node (lf 118209782210711) (lf 125355869110316) (lf 118209782210711) (lf 118209782210711)) (node (lf 15235326147) (lf 8412616112101741101100) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 1130511267736879112) (lf 15772459235) (lf 15772459235)) (node (lf 3227975) (lf 7453232284685629177876) (lf 3227975) (lf 3227975))) (node (node (lf 6644129827) (lf 15033172058) (lf 6644129827) (lf 6644129827)) (node (lf 129206509478091) (lf 8486457137089800208438) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224444023324234301610) (lf 138003608223776) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3219847) (lf 107762474844186) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 94567328596012) (lf 7969786166841337839658) (lf 13221798021)) (node (lf 130304007577741) (lf 8633995046589074866204) (lf 130304007577741) (lf 130304007577741)) (node (lf 65426780905495) (lf 8634031095177303195712) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130777) (lf 6272640657369000624136) (lf 16712130777) (lf 16712130777))) (node (node (lf 1695903) (lf 123154631229530) (lf 1695903) (lf 1695903)) (node (lf 135802102669463) (lf 1026932871938015272) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305037) (lf 1008922871206723668) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 8191102043237306908684) (lf 3277083) (lf 3277083))) (node (node (lf 86871821664394) (lf 13690830906) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747322053) (lf 8634031084182186917932) (lf 117111747322053) (lf 117111747322053)) (node (lf 13134604257418382180388) (lf 1130500272888872972) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3359063) (lf 130851816718356) (lf 3359063) (lf 3359063))) (node (node (lf 15369281699) (lf 819740897712603164) (lf 15369281699) (lf 15369281699)) (node (lf 12249124504285601103884) (lf 954868679756480570) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1941677) (lf 1130514568285077542) (lf 1941677) (lf 1941677)) (node (lf 117656804573195) (lf 909818389160312864) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 900799099506311300) (lf 116557561364538) (lf 13154844740) (lf 900799099506311300)) (node (lf 909359) (lf 1053928081825939484) (lf 909359) (lf 909359)) (node (lf 48934106603593) (lf 9150620994035402981440) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754267504860) (lf 9127378952) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1812127763) (lf 112160655638556) (lf 1812127763) (lf 1812127763)) (node (lf 3959775259) (lf 7084369473998944649260) (lf 3959775259) (lf 3959775259)) (node (lf 105784551419033653416149022) (lf 1117010363385856086) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 107761535320076) (lf 3260711) (lf 3260711))) (node (node (lf 86321998758028) (lf 126456722931776) (lf 86321998758028) (lf 86321998758028)) (node (lf 56629748359235) (lf 864791188308705334) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911015) (lf 1130534358286712852) (lf 16040911015) (lf 16040911015)) (node (lf 3514795) (lf 96767089967126) (lf 3514795) (lf 3514795))) (node (node (lf 819750800901554310) (lf 7822194192156302082076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 963882476215304250) (lf 7449731147) (lf 7449731147)) (node (lf 1958065) (lf 13154295876) (lf 1958065) (lf 1958065)) (node (lf 13422911560) (lf 13556596768) (lf 13422911560) (lf 13422911560))))) (node (node (node (node (lf 1204359) (lf 16643981323) (lf 8191237164420267802660) (lf 1204359)) (node (lf 783720904639398026) (lf 918820090991296540) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51133264076869) (lf 136347495645242) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859763) (lf 6493884492663606050824) (lf 1859763) (lf 1859763))) (node (node (lf 112710479126669) (lf 1053947873035026443) (lf 14898937926) (lf 112710479126669)) (node (lf 1466419) (lf 1053936877918584872) (lf 1466419) (lf 1466419)) (node (lf 1008925627905638600) (lf 9150639012831959007304) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3227913) (lf 82472767504396) (lf 3227913) (lf 3227913))) (node (node (lf 117108525670533) (lf 15435874344) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953518256) (lf 7527136367765052981292) (lf 12953518256) (lf 12953518256)) (node (lf 1153045214564942040) (lf 137999716098084) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506491) (lf 84672327663636) (lf 3506491) (lf 3506491))) (node (node (lf 35736342732817) (lf 14227816532) (lf 35736342732817) (lf 35736342732817)) (node (lf 118760746287240) (lf 900819987072614454) (lf 118760746287240) (lf 118760746287240)) (node (lf 13355938164705535475786) (lf 1130514567479771162) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3391859) (lf 7453223280784909303834) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483134469) (lf 1116978478823964700) (lf 882806693175001126) (lf 2483134469)) (node (lf 59926403915789) (lf 9150449837458353291292) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330671253) (lf 7896125303430559924288) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 8781343808202534502408) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 1053954470104891403) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 125351036928040) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 8486511192379956658252) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 765688905285763084) (lf 3227925) (lf 3227925))) (node (node (lf 963870386419851398) (lf 12214288438) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1613893) (lf 7822338316140471222316) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 16845438984) (lf 15504007363) (lf 15504007363)) (node (lf 3490121) (lf 7453277320681902964756) (lf 3490121) (lf 3490121))) (node (node (lf 15235063971) (lf 16643981402) (lf 15235063971) (lf 15235063971)) (node (lf 1053955576194228362) (lf 9150548930943806783542) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7315742821) (lf 1130500274499485732) (lf 7315742821) (lf 7315742821)) (node (lf 3441021) (lf 8191327230915257237530) (lf 3441021) (lf 3441021)))) (node (node (node (lf 319495) (lf 918828891312324652) (lf 111062083518506) (lf 319495)) (node (lf 1062946280693907596) (lf 8265096193911231774748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441748119) (lf 9150548936441364922432) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315055288) (lf 7969741112153366380552) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1140957193) (lf 128652189450330) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 116554273030184) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 1117009263874228308) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 93467883945996) (lf 3522845) (lf 3522845))) (node (node (lf 33537319477275) (lf 15033172026) (lf 33537319477275) (lf 33537319477275)) (node (lf 117111478853765) (lf 8412679162496524402732) (lf 117111478853765) (lf 117111478853765)) (node (lf 125909316706469) (lf 16845471756) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 7453178242589612261398) (lf 3359067) (lf 3359067))) (node (node (lf 15369281669) (lf 954848888546983964) (lf 15369281669) (lf 15369281669)) (node (lf 130305886871693) (lf 1026926274868150330) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 1130500274902138922) (lf 1957999) (lf 1957999)) (node (lf 1138728) (lf 909820588183601184) (lf 1138728) (lf 1138728)))) (node (node (node (lf 1138699) (lf 125351036928011) (lf 13557497930) (lf 1138699)) (node (lf 11745452199) (lf 8634085118581622439964) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 8633995070778330677320) (lf 66526426882121) (lf 66526426882121)) (node (lf 210014640652382) (lf 8781559980984648679432) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10403094675) (lf 123155772080156) (lf 10403094675) (lf 10403094675)) (node (lf 4094124061) (lf 819749696221659180) (lf 4094124061) (lf 4094124061)) (node (lf 1008928926440472734) (lf 9150611998930776129622) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162411) (lf 999876089399001100) (lf 3162411) (lf 3162411))) (node (node (lf 120956816359564) (lf 116561655005256) (lf 120956816359564) (lf 120956816359564)) (node (lf 56630687883331) (lf 1008906378532044854) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720846502) (lf 1130494776001740822) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424613) (lf 107762206408726) (lf 3424613) (lf 3424613))) (node (node (lf 8486322024707295297670) (lf 8412490002516081475612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 1035940071326974010) (lf 14966972619) (lf 14966972619)) (node (lf 140753462198448) (lf 1130534361507938372) (lf 140753462198448) (lf 140753462198448)) (node (lf 14227767307) (lf 999917870841004064) (lf 14227767307) (lf 14227767307)))))) (node (node (node (node (node (lf 286731) (lf 15033491552) (lf 7969741127546529169444) (lf 286731)) (node (lf 1333091880732508196) (lf 7084369465202851627036) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6107603027) (lf 1008922871206674490) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 16845979722) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 128652189450298) (lf 999917876880851032) (lf 1155211)) (node (lf 35737416605737) (lf 9150638988642703196188) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709622509781) (lf 8486457146985404858440) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105537) (lf 8781623031379431981064) (lf 2105537) (lf 2105537))) (node (node (lf 12013756563) (lf 11543085096) (lf 12013756563) (lf 12013756563)) (node (lf 532539) (lf 900814488306401324) (lf 532539) (lf 532539)) (node (lf 1843297) (lf 1117015860944044122) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 8191327223218675843084) (lf 3391789) (lf 3391789))) (node (node (lf 6375612447) (lf 128656283091016) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 7527136373262611120182) (lf 1646665) (lf 1646665)) (node (lf 2040037) (lf 16845553686) (lf 2040037) (lf 2040037)) (node (lf 3424615) (lf 8781623039076013375510) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597579) (lf 85771235573788) (lf 118758262374436) (lf 1597579)) (node (lf 1417261) (lf 1035913683047759900) (lf 1417261) (lf 1417261)) (node (lf 102762974726246480931749908) (lf 1035953265466703930) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958549) (lf 7453151213295266594824) (lf 958549) (lf 958549))) (node (node (lf 112711552966797) (lf 1008916276754251848) (lf 8781623067663315697738) (lf 112711552966797)) (node (lf 12282388643) (lf 963870381587218472) (lf 12282388643) (lf 12282388643)) (node (lf 52233044189259) (lf 8634031101774372962380) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195149) (lf 6272586616372495335436) (lf 3195149) (lf 3195149))) (node (node (lf 10256632915856606773254) (lf 105564659515436) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1597507) (lf 8412580083304722071596) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1130488177992351752) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 882786895388737556) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 136353669906516) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 8265060179407863906358) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307900137643) (lf 137999849668640) (lf 130307900137643) (lf 130307900137643)) (node (lf 3408249) (lf 93468823470106) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074084997) (lf 116557292929064) (lf 11140644902) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 8486403079600620503068) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990910679573102740) (lf 8633995066380284166208) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16577650871) (lf 882780298318970888) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302667) (lf 116557561413716) (lf 1302667) (lf 1302667)) (node (lf 7986405415) (lf 1053947873035026472) (lf 7986405415) (lf 7986405415)) (node (lf 6510321749) (lf 8634112166567665778764) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 972854491231813644) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 12214550582) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926090784102505085681668) (lf 8486421102795223040044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1130485979237498892) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 107762072190996) (lf 3457357) (lf 3457357))) (node (node (lf 15235113123) (lf 126459138850916) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 8486511180285328752694) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 1130534359360454692) (lf 7315497005) (lf 7315497005)) (node (lf 3383707) (lf 882795691481792544) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 100064886734902) (lf 972878686393663536) (lf 1122313)) (node (lf 3288719399) (lf 963856088204754972) (lf 3288719399) (lf 3288719399)) (node (lf 999917878962176150) (lf 1116998268757950528) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1711431637323710524) (lf 7453277314084833198088) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 3288604689) (lf 1117021359777448042) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 123151745499176) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338139) (lf 9150611997831264501844) (lf 6510338139) (lf 6510338139)) (node (lf 3178789) (lf 7453277316283856453644) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736280076) (lf 109964048269376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670172896167502018) (lf 8634085127377715462188) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 1130493676355878932) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 828752501456273430) (lf 3277151) (lf 3277151))) (node (node (lf 56628003266595) (lf 1053928081825529884) (lf 56628003266595) (lf 56628003266595)) (node (lf 1062962225558880396) (lf 954873077803057210) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943847) (lf 1130534359763107882) (lf 16040943847) (lf 16040943847)) (node (lf 12214951990) (lf 12348604448) (lf 12214951990) (lf 12214951990))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301640203) (lf 8781415881189735350308) (lf 77978150488493595035746308)) (node (lf 58827026571307) (lf 819740900128636956) (lf 58827026571307) (lf 58827026571307)) (node (lf 14295916739) (lf 1117009263874179130) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 16846143582) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 918839886428602432) (lf 111063828348996) (lf 1155085)) (node (lf 11215908654132681310224) (lf 900814488306286632) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136904298930391) (lf 9150548940839411433544) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195139) (lf 666609715362562060) (lf 3195139) (lf 3195139))) (node (node (lf 1243008891726479364) (lf 13422362664) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 483383) (lf 94564040261676) (lf 483383) (lf 483383)) (node (lf 12986944728738600517664) (lf 9150612004428334268512) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178801) (lf 82473304375316) (lf 3178801) (lf 3178801))) (node (node (lf 253975) (lf 13690945612) (lf 253975) (lf 253975)) (node (lf 48933166948361) (lf 8412580088802280210486) (lf 48933166948361) (lf 48933166948361)) (node (lf 136354878750920) (lf 1130493676758532122) (lf 136354878750920) (lf 136354878750920)) (node (lf 3441003) (lf 882790193923620890) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7158066364012550996100) (lf 954848891969896476) (lf 8781623046772594769956) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 7527136358968959959068) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311307530389) (lf 7527172407557188288576) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147479) (lf 675614715594063880) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046286980976582794) (lf 954875280248963148) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12013838485) (lf 1116992771199516712) (lf 12013838485) (lf 12013838485)) (node (lf 52232909840411) (lf 9150548943038434689100) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 7453178237092054122508) (lf 3162383) (lf 3162383))) (node (node (lf 100615985488019) (lf 117659287601196) (lf 100615985488019) (lf 100615985488019)) (node (lf 6644359235) (lf 7527172396562072010796) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 1130496974085505032) (lf 7181492323) (lf 7181492323)) (node (lf 3342661) (lf 972858889278324756) (lf 3342661) (lf 3342661))) (node (node (lf 3422871587) (lf 126458199326806) (lf 3422871587) (lf 3422871587)) (node (lf 99740291179273090748661770) (lf 954863182601158710) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 16844898336) (lf 129207851638955) (lf 129207851638955)) (node (lf 3506553) (lf 12349292570) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221601413) (lf 125353654517800) (lf 122056931524646) (lf 13221601413)) (node (lf 130303739125901) (lf 918820091930968092) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106488855) (lf 8265096213702441074752) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307161204) (lf 738665110377365512) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1433735) (lf 117656804606038) (lf 1433735) (lf 1433735)) (node (lf 101717107957911) (lf 954875276826345512) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820701) (lf 8265105231896812109908) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 7969732107153134878732) (lf 3162395) (lf 3162395))) (node (node (lf 711654513434574986) (lf 136351656640566) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747289283) (lf 8265096202707324796972) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604257418382426148) (lf 1130494775330652172) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424597) (lf 7969903248337021779988) (lf 3424597) (lf 3424597))) (node (node (lf 10773096719422698307588) (lf 136354877866086) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12249124504285601153092) (lf 8634112154473037873206) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726061) (lf 1130511269750145062) (lf 15906726061) (lf 15906726061)) (node (lf 85771235328007) (lf 792724797103849504) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 79791760605864921497911300) (lf 1035927978913873974) (lf 118759067680816) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 1008892084881145884) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568553951382) (lf 9150593972437638709312) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105581) (lf 972878683709308936) (lf 2105581) (lf 2105581))) (node (node (lf 1204243) (lf 10469457948) (lf 1204243) (lf 1204243)) (node (lf 4094124059) (lf 1117019159478976552) (lf 4094124059) (lf 4094124059)) (node (lf 52232909938767) (lf 1008923970718351446) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162407) (lf 12349177868) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230805) (lf 12885639232) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670172895966150788) (lf 9150611975841031946284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911075) (lf 1130511268542185492) (lf 16040911075) (lf 16040911075)) (node (lf 3408225) (lf 91269531746326) (lf 3408225) (lf 3408225))) (node (node (lf 88859811120685952419553286) (lf 7084324429206577840156) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695823) (lf 1053952271081603130) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 16845766704) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 12886007872) (lf 13153894432) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 1335429) (lf 15436177510) (lf 12349374500) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 9150404801462079504412) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 963886882651390098) (lf 125351037190202) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056403) (lf 5682227753418909384712) (lf 2056403) (lf 2056403))) (node (node (lf 80999653353768227677749252) (lf 1008911876090232843) (lf 8191327254005001420868) (lf 80999653353768227677749252)) (node (lf 11879686289) (lf 94564040146984) (lf 11879686289) (lf 11879686289)) (node (lf 136903762026697) (lf 8486529204579442917448) (lf 136903762026697) (lf 136903762026697)) (node (lf 3514795) (lf 5682272791614206427148) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670547) (lf 737320) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477601) (lf 1053936877918699564) (lf 4362477601) (lf 4362477601)) (node (lf 141302345490649) (lf 137997837049864) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309873) (lf 7231817312605183361044) (lf 3309873) (lf 3309873))) (node (node (lf 14966579355) (lf 128656551526476) (lf 14966579355) (lf 14966579355)) (node (lf 119310502109321) (lf 7527172402059630149686) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076801067) (lf 138001058578458) (lf 61030076801067) (lf 61030076801067)) (node (lf 3285391) (lf 972862187813208090) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 1026906486276390940) (lf 792724798580326438) (lf 2483101701)) (node (lf 33538393350181) (lf 8412580074508629049372) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510599237829) (lf 8633977051981774651456) (lf 121510599237829) (lf 121510599237829)) (node (lf 974903) (lf 693629111553441800) (lf 974903) (lf 974903))) (node (node (lf 385055) (lf 1026932874287022156) (lf 385055) (lf 385055)) (node (lf 101167016476820) (lf 116553870164008) (lf 101167016476820) (lf 101167016476820)) (node (lf 12765570287955624935450) (lf 1053954470105006156) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293455) (lf 8781343810401557757964) (lf 3293455) (lf 3293455))) (node (node (lf 819742003734659206) (lf 126455380754476) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161633475) (lf 8486403088396713525292) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 137997836664840) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 91269397528596) (lf 3293511) (lf 3293511))) (node (node (lf 11208532131) (lf 15301640282) (lf 11208532131) (lf 11208532131)) (node (lf 129206375243971) (lf 9150539923744552026166) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224435015574619766954) (lf 138004682096672) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3375485) (lf 909811792090808346) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1105927) (lf 864785695783780396) (lf 909828291207708714) (lf 1105927)) (node (lf 130303739076749) (lf 9150503880653881835548) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151174) (lf 9150539929242110165056) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018073) (lf 747672309632122888) (lf 17249018073) (lf 17249018073))) (node (node (lf 1695919) (lf 125351037190155) (lf 1695919) (lf 1695919)) (node (lf 828762948696850582) (lf 1035940071326973992) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101304989) (lf 1026937269984641108) (lf 15101304989) (lf 15101304989)) (node (lf 3293467) (lf 828755799320117260) (lf 3293467) (lf 3293467))) (node (node (lf 1286173) (lf 14227767354) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 9150539918246993887276) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676963) (lf 1130511268005314572) (lf 15906676963) (lf 15906676963)) (node (lf 3408215) (lf 8191327227616722354196) (lf 3408215) (lf 3408215))) (node (node (lf 11611185285) (lf 85765799608348) (lf 11611185285) (lf 11611185285)) (node (lf 121509793849541) (lf 963875879145439290) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676941) (lf 16845684774) (lf 15906676941) (lf 15906676941)) (node (lf 10470088732) (lf 11140382752) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 900799099506311300) (lf 117653516009483) (lf 999906881764573252) (lf 900799099506311300)) (node (lf 11879702699) (lf 1116978477548650524) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 9150639008433912496192) (lf 66526426882133) (lf 66526426882133)) (node (lf 974959) (lf 972852292208869384) (lf 974959) (lf 974959))) (node (node (lf 3422773267) (lf 116558702215196) (lf 3422773267) (lf 3422773267)) (node (lf 11584825526706189451290) (lf 7379517379178834346028) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123710025162959) (lf 8412724221582542372950) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309863) (lf 909804095509413900) (lf 3309863) (lf 3309863))) (node (node (lf 120956816408724) (lf 128655746220096) (lf 120956816408724) (lf 120956816408724)) (node (lf 47834058006599) (lf 918834384642457654) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 1130488178931875862) (lf 16577781927) (lf 16577781927)) (node (lf 3539297) (lf 909828289865531414) (lf 3539297) (lf 3539297))) (node (node (lf 1035923583015338118) (lf 7895981168451274506268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 112156226453562) (lf 6375989319) (lf 6375989319)) (node (lf 17248936113) (lf 16845930564) (lf 17248936113) (lf 17248936113)) (node (lf 13690830859) (lf 999910174259494944) (lf 13690830859) (lf 13690830859))))) (node (node (node (node (lf 1335431) (lf 16644137080) (lf 909817289648947236) (lf 1335431)) (node (lf 8633859947400709554314) (lf 954848888547131420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933972254741) (lf 1026943867054456890) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 7453115184498247565320) (lf 1728691) (lf 1728691))) (node (node (lf 112711552868493) (lf 918844284206678088) (lf 15972810822) (lf 112711552868493)) (node (lf 3959873587) (lf 1116987273641295912) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454570708) (lf 954875277229064268) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260681) (lf 8191029985643268849676) (lf 3260681) (lf 3260681))) (node (node (lf 14295474325) (lf 15704342568) (lf 14295474325) (lf 14295474325)) (node (lf 140750441873584) (lf 7822284272944942678060) (lf 140750441873584) (lf 140750441873584)) (node (lf 140752589668572) (lf 2056309) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211583) (lf 7969687075554907602964) (lf 3211583) (lf 3211583))) (node (node (lf 53330676293661) (lf 123159530176596) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 8633977046484216512566) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475754) (lf 16845586458) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3424627) (lf 6272640667264605274138) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630683653) (lf 100064886702120) (lf 909828290939273254) (lf 4630683653)) (node (lf 90671650296583557193433100) (lf 7527172387765978988572) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 990910679573217476) (lf 918839883140268096) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16712130775) (lf 738665108095631368) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187975) (lf 1053954472319729740) (lf 1187975) (lf 1187975)) (node (lf 3691405351) (lf 128649974464552) (lf 3691405351) (lf 3691405351)) (node (lf 6510321755) (lf 8634085144969901506636) (lf 6510321755) (lf 6510321755)) (node (lf 3277077) (lf 882782497342226444) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 105565330604086) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 7896125292435443646508) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 1130522262853320712) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 96766955749396) (lf 3195211) (lf 3195211))) (node (node (lf 11476983971) (lf 125359358771296) (lf 11476983971) (lf 11476983971)) (node (lf 1053954476615417994) (lf 1008906378532306998) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315742797) (lf 137999715713060) (lf 7315742797) (lf 7315742797)) (node (lf 3473789) (lf 8781623041275036631066) (lf 3473789) (lf 3473789)))) (node (node (node (lf 581639) (lf 1026915282369413164) (lf 8191327239711350259754) (lf 581639)) (node (lf 1062944631225090188) (lf 8412670146501176623132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804653084887) (lf 1008911876090445888) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056427) (lf 8781397851398063046664) (lf 2056427) (lf 2056427))) (node (node (lf 2214731789) (lf 136348770959450) (lf 2214731789) (lf 2214731789)) (node (lf 1107986675685179542) (lf 1008922871206674472) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1008927826794610844) (lf 8412724220483030745172) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3178785) (lf 7969759128750899150860) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 15301640250) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 1008900880974168108) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1130525561656688652) (lf 15906676933) (lf 15906676933)) (node (lf 3391835) (lf 84672461881366) (lf 3391835) (lf 3391835))) (node (node (lf 1026915284114751620) (lf 85767947091996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 1035933474257109050) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960551) (lf 138000118366250) (lf 7449960551) (lf 7449960551)) (node (lf 11543085067) (lf 882802288551657504) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 106507) (lf 125353654517818) (lf 999910180299456586) (lf 106507)) (node (lf 16040452267) (lf 9150593952646429409308) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332425) (lf 9150503904843137646664) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105593) (lf 118756383326216) (lf 2105593) (lf 2105593))) (node (node (lf 12013707411) (lf 125354795368476) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 8264961094718503436332) (lf 4362575917) (lf 4362575917)) (node (lf 123160269340830) (lf 9150639020528540401750) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195179) (lf 1071933684510670860) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (node (lf 56630687948871) (lf 1026920777309962294) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 1130496975025029142) (lf 1892581) (lf 1892581)) (node (lf 3457381) (lf 10066903062) (lf 3457381) (lf 3457381))) (node (node (lf 26940786663461) (lf 8486276978811053899804) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714443) (lf 1053954470104891450) (lf 16040714443) (lf 16040714443)) (node (lf 958563) (lf 138002265882694) (lf 958563) (lf 958563)) (node (lf 14228217940) (lf 1071975465952673824) (lf 14228217940) (lf 14228217940)))))))
set_option maxRecDepth 524288 in
private def p32682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4a8a9c00f0176454c34751578ed21c126dec65f1b7a37740459156a43306e490c522980c606642308138a44b17d46e547398e4a1ce2137c263244e37241379224a44f021c32f824b044146ae8d592258bea376a8c9d19301751aee35880ba821f00d402c80e302b201b435d810ea447038c6d3522181e603c46c891311af9487e17a8ddca43b022c8f8521b81d60a6a90cc65f01160924111521782ae06826b3d1b10341351601980351ace35148fc8d6ca42b46bc354521381ea049a908c2f50425483e25f840b09c612d2892c065224948368ed82070df61eb28edc62323b50546044866d04f20a6c06080eb02a2448407e817ca4170bfc1438318a41319ac32f826104be47de13b8224a3e3197c8f84d97a3c647dc1718d968e371eec38d520780b2038c0c181a1024e48168b886e2a4071e5c3814d979b2e44c48f186190c1a0b6a8e6c0612399365e8fb91e30c3218346cb82e305b5365e8fb91e30c3218346cb82e305b1365e8f182d11b2d480604b91ff8e0a1da435651fd9b1e47ee0758251053547e604380eb04a246628fbc65f23e547d60e582b8a3e7258c1838976a3e306fc13e8224a3df19ec6c551ed84f207d28f5c64f23d3199c3d387bb0f711bee3cc86faa3cf005402191e582fa054a8f1d1dd0cbe0c3c4a651e1818203348ba51d38cda185c8e946978d2e1d4a892c2792249477e87a850ea3b319b406980c123b20a6a8eec65f12c5476e315864ea3b309440be51d78f921d7e3dd875e8f531eac3d451d58d6e02ea328c6230c56194420384c10f4e108c3a6c7bb0e9947360769174a3970c4c32f91cd2395474e2438440a3a3197c58b83071655473e6d1867b1b414736187865f060e2e4a8e5c30b17054726044865f0446088401480d3224144c60ca9130a38f022407e816d02a51aee35d87b50d3547166c985991b39470e33585fc80f3011c03c44ff89fe349a132c26504ce37228e0c4010a0144a61fb8dd09ac7030406391289a9347046b18d4502b235226b1c16302b6358a8e0cd651b1a057c6a5407980c2197c0398079018a160c2f751bf8562348a8bec65f22fa17ba8dec05d0d6a1bd405d85e303e146ee141917a8dfb1ecc37e439b808e0e6a8dcc1ad0ad207c28dbc7a30de546d60938d7ea36707fc1018d2aa3631b8c8d7c7a30d39468e02e8203234546b60748072a3570fe46e851a980b602ec8b6812ca34f112422985051bb11c663e38718a34b0cc41f651a3806a01aa8d0cdd50ad237fa8cfc7b50d4d4676896828aa33736442b48d9aa197182c33390cb0f3544fe2a7860b227e1de28ccc04d0151465e3da86fea32b01748c351938d5e1ecc3525191810e010c054469580c601d43368043008a05ea346c3f507f237fa002c6ef0dee1a3434a86990e6e00128c7c6b301750016002806ea31b1e8c39a518b80ba017c6e85189834e08928c3c1ad03d5461619584530709460e0148224a3030fe46f4517f80d60004093517d87de45a28bdc66b0cd217f28bcc09705121a9c8bbc7b50e2145d60228072a2e745b405d516ba2d602ea8b8c7a30d8d45be0328072a2db1b1c3d186b2a2d71ad48758126a2d302ec35b828d0e2f1a5438b4005800a0e0a8b3c0810106364a8b2c0e51a79458e3d986c2a257016c01b80e300d602ec8958698a2c31e5c36a515f862606828aec4650271450e8a186eea2b7062409351598f661bba8abc1b9044945563d98730a2a71ed435851518dbe068a8a7c08902a14536060829aa29703ec09b51498d921e5c37a5147824e01ac8a2c6c322871ecc34c51418f6a1aea89fc7c70f35439604690e4a27b1a5437b513b808601ca89cc7c9226f1eec3c651358dee02ec34a86b6a26302248985133835a07a2898c10302a944be144912d81761c3c895c7b30d5d44a602580a8a24f0fdc7025125836e07d2891c06100f144860448154a23f0d5488ec4d9087d446e245865ca23307040e18620a1fb137487e46978d2e1eba88bc62d0c9918e631c837b08ad445615082b4a223190488851138c8219fc888c2e50cb90b9e320868305ce1972887c40d09b6443608f8440a21714343a687bb0edd44262e986748e9f1eac3a7471d8eca1dd438e475d8f8e1d72883c75d0f8e1e923cfc4b50c161d843d5879ea20b115c3a587558f8e1d52881c29905260362880c5f10ce943fe014802b0a8943f604e8178a1f70d1c007872b0f661a2a87cc64d21ef143487ac7a90f561dc2879c01500560da2878c06101da01ca1cdc061073601e2877c6ef0f661c3a876c0c1018a1402875c7970d9143a606580d1005d439e3128555037b199c3be87ab0f7906ee0dd81bd0c4143961fe83c0a1c718fc27d50e18cb6129220bc101082d437e26a83e8a1bb018403950db81f6048a86cc4d507d9435e2ed8674a1ab0184076807688db01841cc807688cf11b43088466a1a719a4336852289ff34ec2578d4089f713fc06a84faa1a307740ea802ea19f185c866c4dd0ce9432e3e387b6a19309fc11050c7837e08722d0c5bf074e1682862c6230c9e153c861c7a70ef71eec3bd50c1848242fe333870b0f321efa85ec5db2177135433a50b989860e9c25c50b7897e12d285ac101021205da859c7a50f8b1f1c3e250b1881e104401741fd837e09f40fe50af897e138c20584b2a15b11e4856464d8c461932856c37b0721) (ReplayFast.packedGroup 6 0x19c0bc805902fe0c2490986c30f661a6436487970dea0fec10082030d8e1e8c36980f502ae034c0a386a71b7a083490f46a781a6489c8fd922d1b750fee071817f01aa034c02c865f228e01ac133826b04e6000c01b8dbd03da489c2b385ef1bcd0c26071806702fe034c184914704ce09ac6ca92271b250c2603380d3040608048fe8d9480cf05fc06a80d3018e1864306865f2262065c6c091890612019c17092231bb2369c91d91851b9247241128227005200b40a983c102ae375404283fb062e495c6e59251244e1e5c6a786ab012d0fee91d92230342481c37292210f2e35a435591c7012e353a033d21d1c26083c1fd8066841f020c6f1406780ce054690e8de280cf4924184918902fe0164033800102a1019e9248309231205fc063805900ce054c0778151824e1b243cb86b52251019e0338151245e054413681571c260c248c4817f00b202ec35786b3041e1ecc3d186a70dbe1b1c115812b1aca36aa0a8c1571c2605fc02c8151249244a4107c309231205fc02c86af0d661ecc3d186df0d8e049c09580f1041e359627581a2841f352c8e38d6482a3055c90e813f1b2e05fc02c866d0cd2023c06e817d0d4e089c107823101761abc3d986df02a248cc91cc2b106411a9e06e817f00b2025c35387b50d6244a613680ba9c27065c70743098612065c15e8d811bb248746f2813f1b2e035406980cd018e197c0fa802d22be0f0470991278b323822184cd8102fe035406980c700b2197c89392231b4e44a491d91851b9247241128227005200b40dc8153078236e40ab8dd5010a0c243da86a7012e353c9138dcb062e09a4102912e86131ac437080bb061206828c2cd8122524624911813f1b2e05fc06a80d300b2197c041826d01761acc3d18735247237542cc8ddb0bde159c8c28dd0a47700cc01a8d4f238e35a291ccd812252462406a80c700b2197c1e08dd1064e0cc422983810716373a893d23907f70fec8af9126a47348e439a87a30d6648740bf8059248a36a4071923b010a457c05d924784ea379a922d2390e6a1e8c359817f00b2020c13692490175490618b828ea47348e491dd21d057a05fc06a80d3019a031c02c865f03ea00a401681530782055c6d88de101c6020c13680bb0d5e1ecc36f830b034148e690e82bd231204fc6cb80d3019a016491c859903f6159c8c28ddea4730af48c480d3019a01640fd8567230a457c70251ef87160e0a8ecc56703ed462689881971b1236046be91ef22bf0354069865f229315d42f74d81832e44c40bf80d501a6016432f915f229235e46c480e304e248e46c0923b01761acc3d186f3231208046bd92191afe06b40f885670bde47ba8c4c0d3018e197c89981e9231235fa6c0d131229209c46bc80e322be186430681e105c2016433483231b02080c18b886924814526033914923b248be07191651b5547668a4915f2262186430681e105c204fc6cb819702fe03540698059248a080c1008df11b5636f491787970d921b94928925723b149168af817f04e2451a8bfc0d3018e197c89981e9231236a28a3c0590d961da437b81e90012000c8a35149a2be065c0bf80d3018e016432f924704e2452492286cb0ed21bdc89981e923123792365c0590d421b2c8bf5149a48e09c48af817f01a6016407180dd1a96471c9138d651b5203c48999149024d4916923827122be05fc06a80d300b2197c92287970d6a1bd40f481ef000e159c05d85ef07f6449a922d15f249e4944922524fa48e457c89886190c1a07841708aa8a48f491c0699253040249248af91310c3218340f082e1027e365c0cb817f01aa0164927922f0f2e495c92c92550cf647ec6e25259832e48dc92885f51c25495e1838b7aa4ab080409f8d9701aa065c92780c70cda19ac32f85990cf6469470452518dca1b240bf80c700b2049c09580ef09c6054c0ab81a2a49f493c92a5247840249240cb924724a249566e2867b0bea371a929c20124920c4c92392511b760a548e45251832e493e90c8de50bea19ec6f3524d8f2e1c8a925cda924323692924c0e31b65491e8af813f1b2e065c0bf80d501a6016491787970d921b948ec8db5248b19ec91bc5f51b6d47660bf80c700b2049c0d080ef246d457e162915ea34b0ef48d283c0a2bf44c402c86691af2038c138915f0646476410183172482490e1878872a48344c46bc8317032e362491c817f017648f635787b30e1e0a3a8afd13122be351c01981971b1248e41388d7901c605fc02c80d3247602ec35887b50d1e1abc3d986df0d321a9409f8d970182031c03581e3247a054c0ab81a1012e48fe1898227053548f68988d7901aa031c32f802b01de03f41e0800f1ac236141d281630131457e89881971b1248e41388d7901c605fc02c80d3247602ec35787b30dbe1a648e38d61006a01ac1008d7b22be47e291dc08300fe35fc9138d46a4730fdc6c1523782ae054a91ac3f3017547661628d80a2bf055c898817f1af635e48af91d8a46705fc06080d30cd6097c6d2915f053548be13581ad0106197c35a86f5017607c42b385e10bde48ba918c183229e02240aa80fd0cda05f407580ef02ae09ac0d68083024e1b0c36487b30f2e1b7c35a86f5034602ec0f885070112055400e83ef0bc20364280827b245f449c709522d81ea062404182f5058a051c909922ba2e2)) (q (ReplayFast.packedGroup 6 0x304063865f077a02ac6ad84af1abd355e018921d0d6e46f48d28dc500ce459c0bf80c101a60334029804b1aa247f46ab46ab8062487435b91bd234a3714033916702fe035406080d3019a031c32f8db71b5236d48fe86ab1b5a0cc41e0412f82ae00c403380d3019a031c02c866d0c32183433481b723f207dc0fa8d490ace01442c1858105620b6c0cc8135025e147c251802f064e0e0c1c68e0c84df09bc8af522180ce00c490e9167234a05fc02c86b7237a02ec35a87970e461acc3d187351b8a030406980cd0706159c90fc1fb05360af41898310a3fb016405d86b50f2e1c8c35987a30e6a1ac43da86ff07160ca41c1856703ee07ec0d382bd042648fc18851ef8062487403391c59b2e47146d151d98b320ec2137c067006248746c9817f00b206646bf921304de0c140d051bd84da491a8d5c6b30f461cd4193802d00b20e2c8ec8382a34b1adc8c4c3f91c21461618190ca875709b417a800b001a05341d58218a3030f0401681f4a2ff0b2416090caa2bf19ec6f2422d845a432a877c68d1c0a0fc470547138d3a1e8c38992409c271abc05d4dfb862e373617a8b049b8b45ec35bd15f0063375c069865f0d6e00c406380591b8a36d40718e130bea37c418b8dcd034e06b41128de49b8b371406a80d30cbe1adc2f7856700ce05fc06380591c2637ec6c680e321de45fc112802d034e0f041fd80851b3945fe8b38d93035a0fea877c3f71b3537ee6d980e30102384c6e286b702fe01642fa90ef1bf644d605d8317247943be069865f018e0fdc6f483171b9a069c0d682251bbd384e1018dfb8d6e17d46f74dc584e21adc13492248d6f1adc6d7c27504e2376a35bc6b71c21359601b81ce8d6f492401880670cf637646d086b71bca0bd46b283f91c05359635b8de5035a019c6d0808102fe035406380590cbe02ec35886b30f6a1e8c37f87350432166470483c11c060c9c198856923de37ea35bc0671b4202040bf80d501a6031c02c865f044a00b40d381b907823714704820107ea0fec2b48e028d57197c6d882f50b3212bc60d43fba26a07aa018c0310332361a018c17f01a6016401886ab1aca09c41628e1321de1adc06e83fb22fe352c37992270f4636a4390830c8d6f05fc16282711c2643bc040805907f645fc37b87690d6e02ec91b83f91b5d0fee877866906460fea877c0671b19384e0338d8d0402080c162827102fe035406980590cbe02046d59249249606b417a83110e421c8c3d187970de646f40f891291b6d373613380d501a6197c2f7856703d636f6877828e9b73047c222479d8f761e743054d658d56049430c860d05c235921fdc081058a09c40bf80c101a6016490986c90f2e1bd4381917f040608046d5924b053606b41fd4d69844e084a6b2c2c50e2b0c1c49e46ab8062369a353c30b24ad0c265c5830f17b10a161138d6283db0164100803700d500c60bf8285061200c407180d3018e0164334865f04e2451c10086a704421aac07a9213240e1b1c0ab815b0f4607b4390832306220bd46a891f91b751aae0338d9e8d4f0c24142866903da178614a832286130a140928067033600c4071817f01a601646c880f524260c2490386c71a9e055c0ac87a31ad21c846b185e11b9209b4186c2f506210a160928067033600c407180d300b20b146c883091a9e0c340ab81591ad2358c2f08dc905ea1a9c14289508d4f35a46e6866b0562096a2f0c22700b2489c1268dcb1b7209a41028037051201ac8d78712861b0c246a780671b2200c4071817f01a6031c02c865f034209bc372830d05ea1e5c6e48715044a088491381b9044e372c6dc820505110c260338d91010200c4071817f01a6031c02c865f02b6068413786e505ea1e5c6e486ab0442089c0198096850b05fc06992271b920bd413781591ad20a546b1426f81ea02040a386d30da21e8c3da86c70dc204a40d182658892141c27d403186160c4c071806702fe030406980590d4e07b46c8808124261b0c36487b30f2e1a9434c86b5061202ec0188db9006e01ac1028dcb053609bc1138e131a9d00c607180c1018e0164142806b006200cc6a791f90152372c1268264850b019c6c880810626038c06080d3050a372c8fc829b1a9e089c0198e1286130c5c8d58dca83db019c0bf80d5018e19b4335865f061236042f08d951b2e07b46c792190bea368c8d291c483db038c033817f01aa034c02c865f040206a48a386cb04e61da46d186f703d917860bf8d810612038c02c808124261b0c36487b30f2e1a6435a86f50bc235546b28033040201aa6c0c0e30406099c8a345e180b205fc90986c90f2e1bd436187b30d321a9418480e301aa034c32f85e11b7a451c0358273000600dc6c081ed83da44a62b385ee9b7b038c06080d300b2080414d8227225236f413985f51b0144a604080d3018e197c0d38003044a3544709c15b012d36f6040817f0dea0354069865f03e2159c2f791bd1b03379c90c8dc68bc301640bf92130d921e5c38180810182034c0d6826b05360fee11392108613038c0bf80c101a60164184808124261b0c36487b30f2e1a6435a86f50e060fec10182011aca489c14d91fb044e36ec0d6826b0bea085405d81f10bc2371a6b2c17f01aa034c32f8dbd035a09ac05d81f12302159c2f78df28d4f0c4c033866d02f2375c18480810cda) (ReplayFast.packedGroup 6 0x6ac0da81b3044e19dc0a38157060602548658d191a3a01340584275831a197c13a83a31c16100489a43a387460a04708427584ea1a323c6c78d0f761b9e3e4867c8d1b003413680810316016405d86af0f661c3c6eb8def040649046d943a3801a09b4040818b00b202ec35987a30e6a1ac43da86ff0da206341d581ee84eb09d42fa8e0a84eb003413680810316016405d86b30f461cd435887b50dfe1b440c683ab03de09ec70841ef8062016432f813d0a0a11241c285670bde384209ec4011c2100360c5818d0102003409e8de31a8e05068c48e00827b00c41fe85050892023432f83c106620c9c010802d00b2378c8f88d47044a36bc13b80bb0d5e1acc3d987a30d321cd46d6813d03de374209ec05907020e141c585691b9d00366a2868d02a2351413a818b031a378c0a0800d031602046e8827500b202ec09e80cf03df022c35987a30de61abc3d9870f04ea00c402c865f1bd2080c0f78227044600a40d381e9057a0b1409b8d8283df09d4145413d8116197c1108225044e069c0dc86af0f661b9c6f48dbf04063592006c08b04ea02040c5805901761acc3d186f30e6a00c432f83a31baa46846f6820303d607bc0d3800d057a0b1411283851b0a033c09e43a38102375c195808b00b202ec35987a30e6a00c432f8569070a112428280d7044a37bc0d38d6e8283022c04080590176197c13b92191be608841128227034e05046ff86b10f6a1a3c35787b30d4a020402c8dbf1ab200dc1d141418102016405d86b10f6a1a3c35787b30d4a353401b8dc11baa353c19581409b8301642b4820107f5353635887b50d1e1abc3d986a5010201646e08d4d065600cc0a0c141012d35160c68e110cbe10046a29135850245226a2c5f51bbe380c6a251298406449e16291469c0738046fec3f11c0d377e13482711b9535162fa84010316020402c865f01761acc3d187350de635146ef8dfd04fe44a26fec0590cbe37446ef8de9011609fc1128203034e07aa6a2c0310802141422480590cbe381c19583850ace35142f7418d831a383a6fdc57d0ad230b26f9c277244d371610c8009028d0e8e35b8097074605060a0800e9b7b0cc407583ec9b7703946f74dad80b2376c7028df31bfa080c01c838b00dd06360c686b98cf6384235bc033013504f6224813c831b06347074263840636f4899418d8d720a0413d826301ae0324257818d0102016432f8e0707820cc46eb8def1c0237dc10180e507ee00e41c586b7017536960d68d6f84060fea6b4c38b1bed1ae6018866d0cd6197c35c826d1ad202341ff83bd078217bc016802100320cc46b780d89af7356c12e8d75845637ea6b7c0db07da027c07585750afe077c700818d010201641fb8dc31bae36cc6f78201226935a62578e069aaf0e0422481389a8f022c32f827f044a00b41ff83c09a8b09fc6f146b9895e197c703808d07fe0f040168de304fe089235bc6b3235e01ba355ce110cf6383a018d2490061165e33d912684df1ae405d412f9b1212bc6c240678cf6380a018ce01234a1adc0338031243a459c0bf8059237a02ec097826e850b457c6f3426fa34a1adc018806701aa034c06680c70cbe47bc1e091ab06623662097c067006248748b391a502fe016435b91bd01761acc3d186c70d5e1ecc36f812f050a379c1378da8850b04bc0338031243a459c8d2817f00b21adc8de80bb0d6a1e5c39186b10f6a1bfc3688dc50182034c066866d0cd20bd48fe81470016002407a8213044e48841c3838d1c1a361c6fb921f0332160428f819b01e635c20cdc43b094904be0338031243a459c8d2817f00b21adc8de80bb0d621ed437f86d11b8a030406980cd018e055c0cd812f1a920a1417a91fd029a002407982131ade089c02780a8850b36a40ac8d6a825f066c0ab8067006248748b391a502fe016435b91bd01761acc3d187350d621ed437f86d11b8a0304063828505ea04bc0a686ab0012355c109822701523572142c1510061066e0ab8067006248748b391a502fe016435b91bd01761acc3d187350d621ed437f8dc50506050c09786ab0336000c01b8d451b7635341428212833719b4334819b0a0e147c0cc8d471b6613140a08067006248748b391a502fe016435b91bd01761acc3d186c702b235d46b0840b0b2d351e334866d0336147c0cc85070062487403391670d6e46f48d2817f00b202ec35887b50dfe050c6e286b30f461cd409786ab098a05040ab86c71a8e35a42288db30b2f019c018921d22ce46940bf80590d6e46f405d86b30f461b1c35787b30dbe057490981a5057a472c7088de31a3e164c2cb917e833700c490e806722ce1adc8de91a502fe016405d86b10f6a1bfc0a18dc50d661e8c39a812f0d5605040ab86c70336066427d84491ad235d40948d789aeb05646b98d609ad3019c018921d22ce05fc6b98d479afe351c6bd8d63035635a26b9c05902511aae0ad8da91b4a06ac11882128337371435b91a500ce00c490e916702fe01648de80bb0d661e8c39a8143025e05040ab86b10f6a1bfc34780d5019a031c336866b0cbe185c0cd86ab02b2056c6b980fb1aae46046d690db087e0d3c1e0802f07d2069c6b1800f044e0cac1098de09ae735d433d8d72a30300c406a80d3019a031c33686190cd6197c07d8d5702460acc21d8dad05a246041f14dad81aa))) (q (q (ReplayFast.packedGroup 6 0x39489883f4800b04f40a082750cbe0234018800502aa00ac1e083fd0d5500166ef8275001a01646d18d951b22466c1fc80e5040612c46a683311b320e2c1fd8005000e07aa258c3fd0d1909d6006803107fe353401591211b3d05060a0813d22f505060a083a304e912ae5468307151509d609e82750d7244c46dd8ddf1bd2374420483f5a252360a1dec4ab094e432a13ac1410746050413a9131081204f46dd86190c1a377c17083bd04fe0fd46f68dd522523612204c18f030a35e21fac32b07e202146ef808900620554077913100b202ec35786b10d661ecc3da87a30d321a3c36386f307ea10246be91a702511026044803102aa03f4077913100b206b400780351ada358410182c522650fd6044803102aa03f46ee8d6b234637221dec0890062055407e802b002a007401491310cbe17bc06c82250ace160c2bf80db077a141428091d306da35a44a043bd9bbe0034306861701ee11bc1de8ded1baa3614704820308a60b1455343bd80b202141f88de31bae36946f7414181ae032c018827502aa00a40688141057f15d40fb428584da09a46ee414181ae197c0658031027a09d40aa8029044a03f40779131001a100407b924907de01646ef8141010602ec35787b30d3249246eb8d71234637ba13ac00d1b3d04f62fa80310cda19ac32f813d050a487413c82750e7e02341de83c11b7a12c2142c13d001a00c432f8285057e02341e08d9b0056055215fc2850bea36bc09e800d1b2e00c435c827504ee38146fb91311bc235fc0c78089006205540779131001a365c02c808507ea16646e48d7f058a049c36487970d6a02ec0718da8850b17d46d7813d001a00c402c865f050a14142248597011a0ef41e083c3005a00ac1938331224236646d18d91233600e41c583f9070a1cc439987370f661ed43b4872b0d1e1bdc1a4834723ee00346cb85bd0a52346c02c91671b2606b48c391b9001e080416382bf081244fa2cbc13d00620a1428284490bea36bc0068d970b2e09d413b924910f6381c2cc8de292832504187895290f700c4898800d1b2e01646c58de71bb636dc16292308b2f43bc00680591b4636446ce873f0ad20cac90c83851b1e1cdc0d482010ed21bdc0f542858bea04f400680310cbe0a1404683c1005644848e742858bea04f40068d9700621a3413a8277050a165c70842758cda09d239fc00d238904f66df80d7019600346cb80310cbe04f41fe8d9f1c0e05542cc8029044a378a0a0c3ef01ae032c02c81411b9235fc04282c5017645b48da46b9801a366a346c00d239d09d6044914f02aa007407e80d901d605f20c9c38122aa1a620a0c00d0062197c6ce8de12306055207bc18f032636248988da0801b03dc06e80e51bde09d417a800d12b503de0a080f68cef0c5c5ec41418cee38040a083ef07460fc41fb8e070d1a383a353c6a7061119de07b81411bc6098e6a38e0283df0164131414181ee062c04080590cee050413480bb0d621ed437f86d102a2003404082f510f605340a5800901e6055c1098227045608a46b88d5d1b860e8c02880c5015105060a080f781ee45ea0a0c1ef0cee00340a08dd683df19dc32f8dd71bc609c4045827f044a08840c581a7044e07ba33bc0f71bdd0506101814083df020402c80bb0d661e8c379800d040644bc0f482bd0d4d050617a8ab881ef00c40a080f71c020fbc1f883f71c1e381c33b850081ef062c700814104f2487400680810062016407b85f5237a02ec35886b30f6a1e8c39f87350d72383c280867702a2381c1958dcf03dd1ae62fa86b881ef050490e808100b203dc68f91bd01761ac43da873f0282003404081511c1e0ff409e8dcf1c0d347e2008e0e81ef050490e800d00b21ae4040865f07fe381c68f8de3065609b417a80bb18361ac42ca859b0cf21ed436886ff0e7e053407b814a9bef16646ff4df3a40a06926e7c32b23b10eb6229812881ef0eb4268800901f203dc8c282129b83000c0354d1d84d644ca0a0cd1d0bea050268ecdbf1b82062c04080590bea36bc05d86b30f461cd47088d1d1c01370600686150c1a197c06580d708020ff409e8e011bae381c2be85691a1630642cc83071bc6318c14a82209b7f17d43554dad8e661ed439f4d6f811609dc06c4d65811a0ef21fdc05901761abc3d9869900de000c1fd4d59852e03626a7c0bb22da04a268ecd1d064e0cac7038d4d8cbe351604683c09a3b0fe40188505089201641c285691bad34665ff85df17f90036924800c8963019413c80d8831b381c7088599031909d66ae8df31bc506ce36886ff0e7e06ca0c6c6150c1a197c6fd8dd6801b3804258818d04ea0ff4006865f07f2384489a868d811a197c1fe83c106620c9c01580210bea1a32377c38d071637e2346c26d010200c402c8dd71bde37dc0d6820300720e2c03786990f661a2c377800f226603d415e81371b0d12c60c6803104ea0ff42828449011a197c1e08331064e0034136818b0102016405d86b30f461cd42588e008cef023432f83c1066200841de866b04f2036407590d8896301646b4838084eb09d46fe8dff001a09d417a83a923b912a618b8be084eb09d470043a38cbe44d213ac00d04da02040c5805901761ac43da86d10dfe1cfc13a8e0703670bd4136818b0102197c25884a9075616641d78219110e085c1e185c70012) (ReplayFast.packedGroup 6 0x3f5215fc203062e392a142cf711cc2080c072914684eb13bc05d418d831a08620c9c5cf04b9063690186d4827b40fc1628f76817313ac5ac40798f661b3a006c00d00f206340d94079801a00140c98079017248741428669064600340c680852262001469891651a4a34a402d818f062e04f469180f104ea065c6a083f301761abc35987b30f461b7c36381a5024e04a415e84e30d4d09d600291311a4a016c042914f02ae068437186e50f461e5c36386b5025202ec22483ef07e614146a0413d800a34bc6988d170cd6471c07e8d2104ba448411591d11646065c58285950b3604f46a040b9801a001405c8193831a34ea05cc00d2262186430682e10cd201e419180b9031b09d40c980610cda01cc8d680c1031909d607e91e1224102e635391e3075202146ef9131017200146968d3122ca349469482c5031e0c5c05d8aa30d6646cc3d186c7237e03c4093407980f202cc076800d032645ba109c02b06dd06ce0028d3283270114044866d23cd06360be914e80f3003489886190c1a0b8403c80ed00c2022433680732276005402291e48173016c02e8d7c80f3478c04480050cbe34ec2fa8d430b3234bc13b8225005244840cb8274801b02e490e800d238a063490e8d8d030a364c1368d9501ce0c5c14080051a4e01e46ca8d9b00be0a0490e8d9322ce363c114857522f9063600680b9243a17d48e24151808a0ae203ac1b700cf0a0403282be801b19a403383230172487403280050cbe01d469d8ded1b62378433c831705ea010c0748be10a3a003470585df04262f7a05ac1b703bd01d6033917b01720a040338669064602d40c5921d050a459c032866d0cd60e8c06580c508020fec6f184ff0086102435886b30f6a1e8c36886ff0e6a0eac03a807703ee0e640db83e30ced01d627f80650ace01d434683831c0102d690e80051a620e5c006819280cf381c2fa80b90166054403382f5016a03b490e91bd04f2019432f8e110b32306c0d987b50f2a17942b3818c80cf03b490e806500ce36a20a8c0b9243a459c2fa80b3031646f40a882f50d2a197c87780bb00be22142cc8e048d2b0bd4076827900ca1ac435a87b50f2e1bfc39186950536089c10b9211034e06ac0fb8213008e16646e3469585ea03b40c5827900ca0c4c14a830d243e0af4109801723d91a361f88e00831b06340fb44ff80be380205cc0b91b3d12a604590c885e709fc2f7412f80c2011c03b40b98cd202e409791c28327001432f8d431a5e34a42cc82f5095104be33580b90cbe04bc045827f044208940dc8261003e005c6ef818b0102098c8c58193235a09fc32f808b044a06e41108227000a34b48b291b32339064e00291ad1a6104be05c812f0326001469d865f01aa034c2f780c1019a19a41918db10d1a19e20c9c65f025e035406985ef0182033405c86190c1a19a419184ff03320b840c982f305ea1a340028d2d1a6234a46928317058a2dd2346c0430425064e30c860d025e13fc0cc81928427160c03b412f817204bc6f082f5000a34ec6f6866d0cd20c8c6d883170cf203a4021851d08021404282852300c2084a28ecbd9000a34ec030866d0cd2382427884e717ae2f6c109851c8cf337846f6866b1af519de12d80ac8b2f1ad405d44ff8cd202e4191839709620fee336866b04ba05e41fd82f509fe165c2578db51aea357a2cbcbd9161e0c5c1158d4a89ff36ac6aa8df102b612bc51043fb9bba35446d48de502b60c5c2578a32872f00146978d311a5213fc17a8676825f04bc6e482f50172372c05980610cda19a419183fb1b4e03a4021831717b212bc1cb8dd880eb0e1c03a44b1808601848d6412f817202cc0308ddf0cda19a41fd80e9008604bc1cbc4010a0214142918213891a01d2097c0e900ba062c0408de305ea06b420486b10f6a1b4437f8213044e46441cb81570296051c07a812e881337bc6d98e0f01ce48d21cbc04301d2021c030866d0c1a19ac30b9191015a05dc34a83e301f60e5c8ae43fb8cd202e4191866d0c32183433583e902f20fec20085010a0a148c230819385c2064a1fdc66b04ba19b4334851f1bc60bd470784af14422fdc60a8bd9161e02540cf8d4a87eb055c0a343c1808e43c21dec04321e10eb602e922c85e703040668005227634ba0c9c66d0cd60fa46f182f50326361c1628dd68327197c5c18b7b074e2dda05cc0b30172022c32f8277044a03b40c942758cf635020c9c01f031b005c0394155a326026a0a0ca050616286209ec67905da0bcc1de40b98bea47142fa8de305ea063470040b3800a34f2033c0df22763542018c7970d7d003620083a2800b04f40068141000a019490e8285016600c420491311b3d00c632f808d001a00c405c8e051b36055401583c107fa019a05cc65f011a00c402c80b9032605546dd802b01de0f041f783fd04ea083c05d427580b21acc3d186c71b0e0eb47074193801a00c402c8d951aee459c6d180e507f202ec35987a30e6a12c46a68327066236641c583810892114c2828da0817300340188059226236548b38da301ca0fe405d86b30f461cd42588d4d00560c9c1988d990716355a059c3ff074500160a0813d001a00c402c8005016602e407b83fd0a0a35342048449064e0cc489884611b3236546cd8d910dde00e4101819300dd001609e8ddf001a00146f48d9b1ba2)) (q (ReplayFast.packedGroup 6 0x1b5e3e086668dab1ee433346d18f6e199a367c7bf0ccd1b2e3de86668c171e8430546938f36182a007c693001d1a46348800e8d1f1a3c007468b8d16003a147c0e300b20a3a364c2f5031609b418846c780b206040728203006a056414746c380ba347235fc0f500b6456a2cdc1810b351ae603291ec8d6b18fc88d43b9811a0ee2058c087016102b604380ac83eb01940fa43bb811a0eea1dfc08d077d16ce32f85b283f301940fc41f780ca07da0fdc06503f508960458224843b022c10e421f8116087a110c08b04411ace04590c68447022c11145b78cbe16da09bc063026d01ee030807a8157021c05540a9810e02a2057c087015d04ee031813a8273018c09c45b58cbe16d22dcc65f0b7116c632f85b080ef018403b414f8112053a0a9c08902a51ac61cf800c81ef062c07b46af808e43520fec06503f91aae0028d428d3b00146a04695800a34fa346c0051a7519e60028d368cef001469a45e5800a34c228ec0051a5d13fe0028d2c87f7001469542c9800a34a2142c0051a4909960028d22836b001469040bb800a349a039c073017606d47d48e672072414c7738081031609c417a81ad01ba086438287690dae418c7f1815b0b360c3479e82310562404a0dac269036a3e8471d8eaf1f4a3e4c101807f045606b410a8285051106d61348081031606d41328e611db63f74072820300660c5c0ad851d22f23cec11c900b0562415a147cd6700d50996040826905ea06b41fd82190e021bfc3d187b50d3a1c44147820304ca0b2410180e500ba07b4035803305623b2a164cf2b1d2208ac144428f84d2392c1648e1e836b020413490311cb23f5476882f501ca056c019822b036904f6031914a817701cc09e828f1f52399c81c90530102062c17a805904e206b410c86ff0e0a1ed43b486b10dc21b5c8318fe301c602ec2cd8f3d01f6038c0408063026e066427f906d02ae052c27281a28b3702040798159028d0a3e147905c8b2b1504017451d81ca05646b391a287eb1e64385428f80e604f403183f5035a0a3c71d8f9309da3c6c07d81371f5a0c5c0c280e5010609a427f81570a3a1ed437f821504520ac47ce451d8dc2068227fc0c10096021c6b180ab05620eaa276c20301ca09a438991a2851f06b4041826905ea086437f87b50e2239e40728203051e0c5c7fa428f84d20a3a1fdc269010606b417a82190e021e8c379869d0d220174079818d02b2392c0728203006a461c007806f06ea3fc21fac08304d2018c72c8fa11faa03940c582f5062e13bc79a80fb026e03040cc904b09da1ed436886ff04320fec00483f489db016435886e1017613b40d244ef82b212b616081a0881303948d142bf8be619d213ac689217501ce09e806300e63ea481c90530102062c17a8271035a086438287690dae0afc77382751fc6056c0c680f308123cf213ac08101de03ec0a3815f1e7901ce09e827500e64172204d1e1026d0eae2ed825a80e70afc7dd81ad04d201cc7768fe905930384115815b06190996164822b1dd901ce13481ad0756018c13281ff026e03048f08073072e011c0c680f31e610eae07780fb031a0e5e1cb815b02b23a421cbcec302be3caa132c269010606b417a82190dfe1ed4388826504563b0c073924084cb09a404182f504321bfc3da87110e021e8c37582891d860384132830d81060bd410c87050ed21ab40c68001012d0a26134828884cb3b0c0af8f2b056209947e542c98dfe1ed438882691fd20a26073831705110636041818b05ea06340a3427584d240c47d0808303160bd47ea80e7057e3b44115815b042e1c143b486ad0dae09d2160c0830dca1b843cb87b50e061b446e242bf8086018c8d64285a2ee1bfa0dad201042d04f609e81b51f5240e48298f7301020bd413881ad043208b638087a30d8e05320dac4b1036a08b47d28f711db603847ee831702b6062c0a69205034108b61348083035a08b47ae8e9b03160bd4070822b04321c143b486ad0dae3d840ad8275812e00040a34265807a073a116c1ad010609a41168eaf1f2603841158317042a1bfc3da8711051908b6162818f035a020c02e826905ea03d410c87010dfe1c143d187b50ed21bcc38f86d722660c340a381ff062e3f2c7618fe902be0ac479541b584d240c47d08f6d1da2020c0c582f501ea08ac10b87050ed21b5c1cb8146829b062c02e82c5242504f61429039206239647d08f6d04d2020c17a805901ca062c07a82bf027a0b2416083ab029a051c2628fd5062e05740ac8f35036a412c11687010dfe1e8c3da86c70dc235cc13281a4845b020c134821903560ac480241b581ea020c6e984ad04ea086410b81b504590fee04180870432085c0d582272332401213ac7010dfe1e8c3da86c70d6209d409443ab8316039417a808304d21b4436a87b50f2e1b843818219035640147ea8317034205641588f34857f062c072805905ea020c13492130d861b2436387b30f2e1e8c34c82bf0e061c8410b828706190afe02c80830d961da43828dc104310a161388285058a3d747b98e311ee2020410180e505ea06b410c86ff0f6a1c449208f60850b09c41428e3b1f523d740728203031e451a142c27100ba02040c5828505ea06b410c87010dfe1e8c3da86c70de61c7c899830d057e484c7b943a985623cf2142c18b04e20a14829439782b6) (q (ReplayFast.packedGroup 6 0x1a1c19040039f7600248248073000603ac03840efa42a0262038c18b04d606b417a82190e0601c48b082010295000e0c5807320920024001820101de09ac0d682f504321c0c8b0814b82964094158907c82970e5c3c280f31e9903be002826b035a020c02e82f504321c04381919722e2458492686bb029a3e041448785029603bc0798f4d00960c34189902504a247ec056827b0ba609b2186c2f5095a1b2427982bd1fee0b060cc81368513055c8fc8fcb02b23cc407d804b015202ac091825509b208d62fd86748007062c824800904d606b4001828900e309ac041805d0e02465c8d791b70d7601ac038919500660de477b400380e641240018008846717342db400384d606b4041805d05ea000c10c81570e02465c8fc91af236e1aec0f68071232a0de480f422d8b921da20c6d16322a103e600990dc801301cc00480ed1cf10026824826b00e6002471d8f93077a3abc07c8f5d031a058c39f8f1a81f30b141de8eaf1f26061407c826b035a020c02e8231042a1c048cb9171236e1aec09581f106fe3eda0c6c5e301f30f047ce4009a09209ac0d6808300ba01cc116818b0dfa0eb469c8e4b05ea063418680090582086400080f9046608d435281a30e06465c04c84c922c21aec36886a1029513b625f86ca875b09ac2f181ad09da0eb43be873f07823cc23bec3c11ed11bf6047826b035a056c1cb8e4b05ea08643809171029a1cfc7b044e584f60a6a116d04904d606b4041805d00e608b40c586fd1c3e392c17a83ad010e0b0410c8e3103461c0c8cb806322c21aec0a583ef09ca39ec0cc80d91ce609ec1fc8e7c8dfb41240d6877d031a0eb40798e9b0e7e3a42116c073209239e413581ad077a0e5c17a873f043208b474d426d8b6a258a03cc4d90ce9000e004869900d60004001818c80130bd413680790dfa1e1400482188f0b0bd40c581468eff175412f477d877a01ca0d0c1ab042a06840e84775824603fc15947738912103488f44ad830212b21c0c32907011dae188836c8ed314d42db4767a28204423b2c5c90b6d1d6e8d881a28bc708c42f1475989b2110238fc65b05d5095e12b86748e331c643684717805a0daa388c1bb03bd0526094922b02911c3e11380ac8d87450c36146f5808e4372375c5cd0ce91afe0de85528d5b158c1b646a18eba139425945e3807a06ac04b91ff04290c4619a83330c410a36026825707c202b210bc06b228a1afa0d0c6eb0e0101ce03982bd042e01740d0828d1f52414c6f58ee704da0bd40c58081035a08643808703232e455c8db9161249a1ab40f883110c663f8c0ad80df062a052c0c6830d0d7613cc00082350bc619f404c87c909861b522cdc04521b913b60af84ee851b0a3482e43a98dae1cc4286428d842e099c0d081ad0752465c38884ed1f263abc18b80df04560a32276c21700e60af40d6826703420ea438091b703d207fc381924d0b3613b47f4459b8b36038411586c9061a0c5c1cb82b11f95166e76184ed862e1b221d4c215051208ac757428f8ea604e2144c2f50431068610b8073057a12c40d08fa920a6399c13682f5035a08643808703236e45840f4820120c6404c7f1859b07510686258821700e613b47d28e6103163f7418b86c71e760af43a28f71062e03941018267034207a400181a9051e01ac80581570d421d6438b82270511068615e87451ee20c5c07282030dea44f48ac86e30d421c3c0d081ed0512055c80582270eb113b610b84b100e606b413382bd09da080c7258e3b062e0bd43648219232e1c7a276c1ad04ce0af436186f10dea465c3718219042a0bd411382291c763e4c7ce80e509da0c5c3a281851e363d7490b875981f6358c157813905621d4e32382d889df03cc0c642d785ae184c16f421780e60af47d0903120720bd413684ef1da208ac10b8703249a1b2418b8fd489df3e840c5903104da0bd481c8073057a12c472c80e51faa0c5c18884ef0e3e3cd48cb821903564014158903e89df0604277430d84da0c320aac07f02a907be13381ee8e93060c895418d84da0632087c0f3021d1d1e0c18d728e8b060c6c046b780fe1ada037c05900dd01ae02c806a80db0164036407180b201c22a8c6250aa1154e3128552828f02040a341e980ba07a204dc07f013508560418214829302040a4438380be0e0a04bc07f012d0ebe04283ae8703017c1c0438580be0e120a5c081029507c602e81f083d701740f5412d80b604b2094c05b025104ae02d812a824f016c093409980fe0262212c627084910a63138428884f189c21344238c4e108a10cc08304310ec604283b08c9f188c32746538c46194a210c6270841085e04182168aab18942aa454d8c4a15322a7c6250a9d1cfe03191748e7b1eac3c3473b8f561d6237cc7ab0df11cd63d5877c8dab1eec36a47338f761d12383c7bb0e0d1b6e3dd86da8d231e8c34846eb8f461baa35ec7a30d791ca63d98e128d171ecc34547278e521c9a386c7290e191b7639486dc8e631dd43b9472f8eea1d92396c7750eb51cae3ba87528e4b1dd43a447238eea1cf2390c7990f211c4e3cc87888e171e643a347058f321cea37fc7990efd1a4e3e386928def1f1c3c546f38f8e1e12377c7250ed51bb6392872e8dd31da437646e58f2e1d9a371c7970dc91a3e3da868e8dc31ed439646df8f6a1ba2333c7c30ccd) (ReplayFast.packedGroup 6 0xc3c3f3407d80fa1b7239fc5d31b551c66046808b0b8616fc42f822d10c11b761d087e08d77134426288b48ccf021c04585d91b1d0e96249843e8743021c04582951b2d01f603e87ec83c7021c04484db023e05ea0b4c64308d503e623b873e8127134c24387bc81233c840ad8e8880fb0ba440f8d83010e022c04486bb00fa024c04880f9104223746d684d9109621140a180951d4d03e607c82b111ba363207cc169019200940fa808b03c603e48198087011608047168e1b1c860b140ad882281f302f407c41e3817a004c04580891f3e080471c858900ed0246049807d1b060ba440f86bb0122089c012801303be03240fa80bd011602240b481cd106e21b486e88d9028636847cf4169819200940fa808b011236cc7cc409185f6208441f884f053e17140b4809105ed05a625e86230e31024e03e86731b060ba440f86bb019200940fa808d0116084404981690bea16d20b4c4bd05f6188c43888390f2e078c0868dad09b222fc2e380950cce1b740b441e3810e02246cc409380fa19c419140918286212a03ecd8305d2207c35d88bb0ffe23946dd8db50ffe214447280c9004a07d4046808700fa022c34386750ba617443cb87f91b4e4024464900b1d9240047e18f6504ce208c3e78821105a0e841d280910126060c07a81e322a536d63ff88e5019200940fa808b063619d42e887f91b4e36ce6d988c91045369e0e687dc8ff3032401281f50ff221b2472c85104221e5a428c6871a511ffe113808d0026022c0128dbd04221ffc6da8da703be08b440c47ff844e021c009802501120c6c33a85d30b92174445f883910a2077c3ff88e49b7b022c0448fa69b770ac446e87d89b6b021c044823104523aa26d5c08d010e0fa26cac5290a9d23760458d9511ba056c0af8f2491bb3654043808b1d1a056475e48c9810e022c764815b1f8522ee046800c8fff02540e68ea28ff3174c046808b0ba2172445d88d91b5623923cbc8dd10711aee04380890d76135c0bc46bb8192032c063801b01121e5c35d87f88f2f0bec04380890b8e23246da84db0ffe1e5c0ba4db78d961ea43294797821a1e5a6dac8c90b8e0bec043808902f6043408f87ff0f2f202c31184810dae1b2c39587969193021c04484bd099a13240bd811f1191362e046808b0b8217146c54db39eca0b148004db1874e12ca6d7c407084536b60118013024536ae10883a71ee20b148184da98a5208441d385a29b4f021c04580891d463e641158f9a9b4b0ac40bd4da1858a38ac1008f5a9b3336641628f0d1eb2058c74b4d9f8ade18826ccc08701123e2c78981631d49365e2ea825c9b2b021c04580891d4e3e340b18f149b1f076412f4d8d861e208a3c5c52f0b8208443c5859e9b1722fc11688ba91bb050c46e4d8989ce12d26c3c6970845361631f865c9b07008c06381369a4334842104d818c461cfa6bfc15f1d8d35f613e81bf03ed35ee6bc81b70afe077a6bcc2791ae535de02780ac9aeb07140e386209ae706dc0fb43b187e20cac1c28dad07611a2e02e81a90d1514262848e809ae308040d481ce9adb09dc10f85c90b6135ae13b82491ad306e410e4d67a186193a6b0c06308cd357e26b8487081a443245bc5290aa522a602a876a913f22a444f8343116d22a61a2833f115135768eb84b48b7316e42e683b8828f062407a81469ab31cc436b4d578b9a16ca6aac1072241353e347869a9a97016c6a74d4380aa00ba6a0c53d0c8a188269fc5650bae1764058412b830645cc0954771898e1dc4286425584aa03ac0564d3d89ba029c0be4d3b8f8a19f269cca1f06022f5269bc5270a9d34d634186749a67134c33a4d3189a610fa697c295064934b607e814e9a57183433a4b598b862d62694c5c90ce90dc62ea867486cf0d9c00c83709a4f19fc33a4d25809e0f6419883689a4718742b24d218e561b5a68fc6810ce934762738d1b897e143a68bc7a723b52dd63a6877b0a9a181c2104b59868a0f4a25dc4f109752a9e2e886749547076415c48858bba19f243dc64708dd1f1e32382da8f87103422147c18d0a148a3dfc6cf0e42168a3dec40d08811eee15082b68f730d7c2b247b78d0a19d23dac5350b611ece34483208f57139c25b47a38f5e19323d0c4070ec21d3c211479b8f4e19323ccc6870ce91dc63b787710e9a1e5e3d484230c0a19323cac11d08891e4629c8537005d059e26581668f171bdc36847898902108419e83ec8f0f0a446ac46c989821b223c2c1cb0efb047c15c4769897a19d239fd1e90c991c0e0dc821e82cf020403f8301033e059a380c5290b451bf634486748d93101c25c4007a31e001c0f546bb89ba43f406c808702f11a8602780aa8bc735946a2833121b1165606e80e51dd1148629d85b08a37135c0be44f39e0615a477b44ef808602aa256c1950206053a236c5db07d50ef629086710a350eb6083814e872f03b4024846c831f063c162812686ff077c15182b4861b150c2ca4289a14a0fdc84c426d8a8a188210cc4db0ce901ce26a83e280074174001807301c63fd2039c0731f750536206843e80e7000c039814d0432473470f80df1c95086603983bd1cf1062e18d8674829b41240d6800300e605340c583bd09de3cac06f8e90831713bc713414d872e0ef471381591c95052e0d481ed228607a2038c2a10565000e001905c8013))))) (q (q (q (ReplayFast.packedGroup 6 0x2002358c1b11e920e347a8455786f241e41c690808a1317ec22f8556865f018473f42c389c2358403180611c9239dc2848e2f089a23420d2c38705860cbc0d286b11bee0e2c1c688cb113e4242465c6b11bee0cbc0d28685071a0e2c0028387119642426fbc2c30d6237c483c8de78562379c810414b8402052a358c1a5065e0b0c0308e7500c21ac473f48438d0a232a358c0610d62210c1c383891ce21a1444f88cb8dc219d2457c021002237ea44fc021002210f4429c4d506d10de60308e6c8137099c0d4823902aa026c1bc86a9236e07aa421c0d1019a018c30b860d08d61412358c0611d01155e2fc8674865b10ec2ab41a5834a01841968e808aaf155c429468d9a9a00322abc43b1ba5117e06880610042353422dc6b10d19114673c83c71c410cb60d2806105860cbc7368451090e0cb2228c0610cb602cc28b8515070e128433a82ad08be116c6e986211ce2155c2e9889f115e0d04465428b898236ba0d2c2c300ca018c0d2833d071637bc8238f7f1fe6038c0c18271224e080442141a5865e0a2c1618df90a2e00141c38021002206946fe9074834b0b0c197828b1bf2145c6ff8515000a11c46fb8487092a10ec40086751036188c31787cd01c601940318057211a3df4822837b06ee114432687a5035e069413985f1212937de0028387003a004409182b102ae19d46e980e300ca018c7be90452036060c6fb4dff800a0e1c01080111bfa3fba6fccdf91ff537f621d8dfb86da0da42eb88529bf30e1c071806500c6007400890931f0a413c21d81830d5a048c81481571bef1d6c0f64d3b8c9a34ec3d24df180ca411a197c28b100d0b0e7a4828b100e0e1c0d8838b071a0b0c7a9832d81a2033428242cb8afe36fa161cf5301261124030826500ca018c01080111e1e3cdc7a38f510d5a374c1b485171e661f4c7968f1d01c603d40f691450e8d06c60308e28834b060c2cb91d50dc644f40c181f1057a0bac18981a4835f06c40d78692801715a4139918f231a0e14005832f065a46a416582c30c9a1a4c3d2428b8a0e0a2a6f2c50108cd378e29485bd0a9d3776329881a8ee3186c307846a85170a2c3b84853803a00448668122901b194c1c987230f5d1dc6030880d1d011d262fc823485170e1c16f806505161d240cd877110a60e2c6f3904490a70344066850121391dc61458de50ee20e2c421c2b120411dc61458749070e0b7c0cd901b05160ac46f24749851637943a4838d1086194c3d787310a220ac4032877101c601940318f83209a060c138912690871d241c6828b1bca0b7c03282b110a61dc6813820120991d2616f8de321350a2e7a483871bba019403180570042004400f838b071a3c3c79b8f471ea21dc421b884306d61d2479981df044e176c33a85fb0be63cfc7aa8f2d01ca080c133828b07f2060c3e8912c8e93019479b80631e1e0b7c1008df11e7e1f4442986530bea1ebc7aa873107f209cc3a485109be3019479b826701ca08040318f0f1e5a060c893484380ca3cdc16f835f0ac63ccc10088531086194c26490f68ee30e341c3838b1e8e019479b82df0d5a3ccc10087709bcb3d1416f8de5103612148404de5870e0b7c23884a51036194c3d787310a1a132c6f24defa0f2211e1c590748d5b008400886ac8ee3214c3b888469bdb112424d4deb9bd63e440af8ec09bd7058c0ac8eac9bd318ac33e4de784021f6a6f2c11f0fad378e242881a9bbf176c05383ec9b73136c6dc47d3819a0074866814e8257015c16282710fa604aa6eec0d1019a0184280869c9bb737647128e1502b6388a6eccdd91c32057c71b4dd982c6056470b46e1804200442e9855f06d50d2601c806d06921b8434d48398b8a20e26ebc4050c7137562c3836c9ba70084008855f06d937462ec86749b9f101421048a7a006081481b48a5914e11cc23f88a4914f229c23a88d09b9707fc6e4c2011cd50b7e40682de9b8b201c3f9847910010b7e16f90a900c63e146e2844f2139371603182df1b89371e0318dc588ce2002406c0d1019a140216fc58d1b8a195432d806500c600840088dc709161fcc3fd82df0fc6161c3ed880d06da07941a1903c9b8f033406885030cb6420a6e2c5811025370e69d876c9b83092414d4dbf90261fcc1bd88009b7b080c3ed4dbb8bb207646dacd230565365e0d4827303d5010e0218d969b67031406185ee9b530f646d3c3310771062688c81f4825b062407a812c9b43104c6ccc3390c4105260c480f502b205226cbc0e900ed363e1b280510ac9363639087629b1704e41704d8580ca07dc01280d89b071e9c3bd854c8f3f131414f81430f3d356620688e58c8e188243fc5c310fd2376022912291b3103c1b548c9892e447a45fc343117714a42a6488389ae147a43fc3410a991e363c6859c90e30d0c5ba486d82f205dc02580ac8e4b1c943c048678c8e1192430c2a502320ae242fc4bf09ce12ca427c5db014e0972109c0150425212e2e282ff039a0a1c1234845809e02c2420c5df0ad91b7603e86dd10aa219c6c180c9002600940fa884120820794441857f10fe077c0e68f67058a219a41fc4d50d121baa41cc1cd0aa920de2df8da8904717e418f4821892236123ffc61f05691fe66ac850e81f318bc07c473f89aa1cfa305c60b0fcf1cac21047e189ba0fa23e7c07d00111e5e2e38d8a8dbb) (ReplayFast.packedGroup 6 0xf841ec82351fea3f94042832b1a9e1022035c1a9040201fc06e81ed0d32458c8ac868b02520dd405b81ea8003061415f809b01e20e1c0008437013201ac0c8874705be37b2035c02100220da41e180e3006a019436290eb233e1a7c226806b1da608043568ecc800312f40c2838b057e11c401d809b070e033400e865b0002137426c814f09363ed4224814902b220ec4178653080e112a005c74d0841000615f803b030a0e2c32d8065208a060c07184bd013600d4078838701a2015c010800109b60ee424d908f089202141f8832b0e8e352c36286cd0d1e1ce40f3838480030afc01d81850716196c6fa8065208a060c0718471013602fc02b801101563bd403f8163106620ec32987af0e6214341fb84530002002c83485f521290de628b8674857f0e1c1bc8185057e0e341c59091058600142ab874920dd155e0328dbd209913f60b181591d650de61bc8185057e0e3406880cd1002114c27e90a8865f132c3b386c4857f0cbc15f88cb06f3034406680631bc90afe0c2832f07120184738809b089e04341c382bf1036200401080110126375215fc185065e026c227810d0906200404987fa84a7184430f82e0834b024c400403b86f200ec03487da822302fc010801106d602b40d28547044e1b0437481d08133008400883df0f4500ee04d806103660e1c0328011003e00ec2ab8def208207b4204901720ca1ab42b1843703be094c11a403b8d360afc3e8809b00c63de407883872282467c01a80cd00420074008809906d2069420c8eef022200ec0ab886e8133033400e83c307b23bbc04c815702be21be0a78fae8fa3026c0c280631ef203c403290410d36450434c8035070e41f4042832b0d16068c80b4657a11641fc2cc905a89d3114c40041918322114c09442bf908e06120d2c0bf00420044055836902ae22020d1c6ad0832044a04bc239012d06167f9886f09d2061415f809b01c600d41c3806500c6411c7bf906b01e2102410182670d32195c8b185070e8e069484d87d10345220620c811089d313a443782bf013601940319079208e3dfc078888106260b149034881821a22041c380cf017e0a6c2ea80610cf2196c11a84d709b61292440c0610cf20e1c06780bf0042004484d85f9071e0a6c11a908d1a7a1b8e26d836889d321bc3eb41a3830603c4071803500ae1a6434d869f22c61ca48a086e30e8e04440d184490832141c27482df093521be04d80cd003a055c0ac814f1f711e8e21b83688e5b18bc22b872d0f45214e90a840890930804808444d82c6037c04c432d8c8e0b8201dc03b02be0442161c0210022134c42942bf80c239d20d8c61b08890696226847908fa0b7c470409b81360184736809b00c239d404d81b10586196c1c3832d034a1384031884909461294217846f0c1a190c15f806500c2396c741856910250afe06880cf0bde172415f48498136069442484e10595212600e801109a6135c09181b08eb7018c0308e328137019404d875b208d1f5686784dd08891d6e04d90791bce3d2232cc2c50e89195e3ad806a865b007400884390246135c252412b8e0a206c3d6865281370e2c04d81a500c604ac40084531ef904ae1c5809b1e8e0694270844907160fdc04d82c3070e019403190751efa411432d832d094a10bc23786471fde038c095432d834a0b0c270801d0022121c09184d705971a1428f409b870e0084008809b06d61964196838705950cb60d284e100c60b0c1c380210022026c1b4842d08de184c21d836b02ab158c15c409b8cae0b0c0d284e1070e018c04d843b0cb612840aa86170c1a11ba0aac3870cae0b0c196809b80c238a40d2865902aa2124229819109aa0fdc032886f01363a4c1ec8f371e7e1f547a6409b87ee0f0c26a8849032221bc04d8f3e90df018413287489093018c78741558cb20694031815508a63c3a0aac06104ca069432c83f70cae0b0c032806303623c3c79b819102aa3a4c1ef83d907c23d3411a8f3f0fab021402b800082ab01841328387078600cc06e809b1e7e17e43ea818b00ca3cdc06780bf00ae0a6c2fa82271eaa09cc0aa47d5886e438204dc0dd0066019479b80570022007c10182670136055479982270ac6077a32cc6591e9107a60d481e88cb3018433c865705860e1c010801108760da4196c32d0d0a1962182c89b11020c1443746978d2e194a32cc19b0cb20cb232bc2c30cae10ec7a24657834a0e1c3ea82c309c2018c35688490a3e195c25086b10565212603081b31ba619d432b84a48fab01840d98387058619c421b87d5115e3d0a3eac061036619cc1c3802100220b0c21b83690ce21f4c1eb81a509c2018c7bc907d1f5e114c25786ad0566233c358c61f0c2611ba284c62f0c99112e34b8420858714240d284e11ac2155c35887d508960b0c84d838700c622941c7908d1efe10f422688c2889713843ea8d61070e018442488a5071a112c1c488c3087a39c2424c4e11ac20194031832f209a3e0c1588453204e080442447d5803a004426b84d3024514260d280610a121f5473f889f09c2112c6e3489f80c213846b080631cee227c71747d589c2358403187d51be2426c7bf906b089a23423eac4e11ac20194031838d209a3e0c83783f700ae064422987d50003039410182670e52352c34c800100d52346101884891970e1c6e2489f889a)) (q (ReplayFast.packedGroup 6 0xc660cf831891971cc4275850c9187189c69048bf8bba17f245bc04d016122be19b8d98915b16042c68c96914b16f4452489f81ae031444f48ab8a5e177c2ce48a7914e17142e18b48914f2db42e38cc2914b17042df8b44913f0a6c429489ba17e0912445c5650b120da2442c04d0155220653284d1195121ee861865290df1cac214485387fe17f2424c5c3001d1fe627587f8908716f436a483b837a153a419c47d130920be3d3875f215d206e0cf89be9027190c2be480d833e240a403c4eb19e11e5626c83610f29200e00088ac9003000444547fb800222aa38ec71d05ed1f6e06a81368faf00a4015822501ae35123e5c0d301aa1f2a3c4c4810f12194a3e9c35707c11f4601087d08e0316f438047d181a235123e6c3391a891e2626e87a70e9a1e223dfc63f08c9180639587808bff0ffc13f87ca86570cac2ff86010b46363425c432b8da21efc3ae832a8f9708943dac02d1a891aa635487ca858718ac161878e8f4311fc3d087668f57139c2758ccc8f4711ec2428c808ecf101c42f470f880e217c315870e882f105c310475b882a18823a4c4a508c91d1e2788cf88e531054099887a8e331d743b6470fa20e193a377c3ff01351ba62408428803f007c06782248dc343d432946cd86f615aa2d2c52f0bbe1692360c4eb0a1d1af60dc85648d6f01541f646b386b20fb2356c36303b61592354c7a923b51a9614a809a8d3f0d8c1f6469b8daa345a345c5290b7318ac86244bb8c4a12ea2abc1bf04fa089228bc1e52419144623f848108e6323a27ec47f08e625fa277c47b133513a62ef8c20897716f429487be88ab13ac05b41ef81ca07ba226c5bd117d112e01b8d708837102c25d43a5897e1eaa0e8c4d3074907060e081d08813065c03543e189ba377a1eec6871a5d0e4e2de88b6859b02040428d9d1b36020c6c9921d1b22351c6d186150c1a0b321bcc1530056197c8a780d51a8a00321bbc5cb0f690dd60cb8098806b15c401a43738b8e1c62197c27d0d650b7e25f84c91165093e2d383dd049e0b7c05680170032087c06b83ba8657181c25c42df8186031410f802d07750b362b4857d10290b0e3d4864e857f125432e428d891210fa0f6c1cd0b8a34da0f3c27903f5074616681f8835f06dc0fc41a58b7216ca0d1cd3905f20bf451841918982133c2668a4e831f13f46bf8f96830b134c220414f933a131447b412b99d60d1466440e981d213ba089c1b903bd0446310831101e714fc01740b78c5634ea04dc6870bf902660849120812f229c101884880d70ff428040618b9a15041db85b080af175414d403f89ae1a141b8403b81f60b3c09b40358c1e185430d911904f207da018c04f015100462e1854c801f18b42938d830c9d00162e190c48003018c0c28001000a1d6c1c68f82800b000400280631ec50016007806300c2000414281850136019401d803500220f0c01880051ede3a743a4844d10a63dd2002c06300c20a1433986710fa613641e1838700ca018c0028f6f1d3a3d7c1eb86ad00fe11340798f8100d63daa018c011070e00c404c80048063038c0318061050a0344066806500ae00147b783e107b208d47c08f75010a0fc413384090d321ca40c385011f0900461c380e3006a018c0308285017e01940108011000a3dbc1b4836b086e151c2b187491ed63dd410081a903da1a6c8cf86df006207443878e9c8077018400080631c6500c60b18096801f00040c28387000a1b840c28001000a018c030838705860a143db400b8ac6001e15082b8800b018c3ad838b1ef900060c28031001e0e2c7f78001057e0614007838b00620194822809b000a015c0c18007001641a484985f90a2a0de2000c2bf0076061400780310cb6026c01a8471021a0e1c01f84a51bba10343d784450e620004088401d89b21112005c5070136003c0c2838b057e11c4078810d07ee114c0c88801034a1b3424787fb0dde206c27a800b0ca5003e01882bf0076061404d8387001e00fc870810d019a02fc030801d0022103422284db09b21f5c0a780ab1bb100fe05b84a2801f0afc01d800f0cb6206a007c031057e11c40c2809b021a0e1c032864b001e20046df84a108a6115426984450c9a184430d87a50afa1f14442400f857e11c432987ad0e0a1e9404d810d01261fec31187cd01e20614032806100ae0e4c194803f083618ac72d81af001e43ac0c74031857e11c401d833d0cb6206c40682bf0076196c04d8031030603c41c380350256128c2528449083204a43629141022504ae1c382c3000a210a018c387004200440d181e7057e00ec32d833d08e200c4095839280630afc21b809b006206120f3c57f06d9068e15f803b0cb60cf42388185013604341c3881b1b7e204c224862d0c9a1e9c3d687af0e9a1c143988393006a04440d287fb1006052626084070841044623880f1100e129428884190a260cbc0c840b789d20b7a005c7a70982101c005406b8d4a0cac34540078306038c07884090406099c34c91af22c645643a3837b06ee001a018c387071600d4078806500ae3fbc7eb80311d8a01fc06e80b71f9a06a403581ed06e6353a05bc0dd006a0084008801f0ac6068c1b581df0d7a0f0c11386a90d6d00c60328fd7006a001405f80b71f9a068c1468031046a1a7c2048fe4816f01947eb8035000a015c10081a90222) (ReplayFast.packedGroup 6 0x333c2788cd49c6f3aa44da84f1135513f627e8e369f5f19243104fa580a63e941b44fa986160c1c5c24b8997120c3c5ea4fa585420c427d0cc0f183a30046128e2d17e13e7e63384e718dd3e666408f989f3b300c2788c049f372f642618bd2976f2f0c5d68bb7174238b45e44f998d5231246374b7986161e9c183874d16f205245bd4f9789ae347a07fc0ff0202188231bc62b0c6d2f5e5ec8d5d17ad11b626e846c9f2744840ba4f919d660ee27c6c5cf03b23e162fa825a989331246338c571c5a30e2082c10508d53e0e57681e51a213e065ed8bd90e1e2f527bdc1d90ac91aa63548de888ab32c422a8caa9ef3173c32f8f7789ae1bf27bac96b08ee25b27b9c99d08ee26a27b8c62b1ac13dbe4d2847713613d8e7b189a68bc7178c86f4f6d87d2178e2f183b321c93dae496848312513da64d28483130d3d9e241899a9ecb24bc23e89289ec7262423a89b2858311ac16084649ec314a443f4f5f89ae0d5488f840f10b219bc1f190e50779216626b85228003000442c45a3841a168a7aec3a7214d3d6e4de84c31331168e1cf85a28b3b14a42ce41258c6a04927acc58d05d53d561d38cae8dcb18ac3724f53880e101462c4f5189ae3d3624687c09e8b135c74e4f09a0e63c2411c902e9e7f130c4c54e3b9c761b4279ec2eb056518de31a863717793cee17483209abb18d4278840b1aba19f279bc0c50a093cd61a188389e670d0441c4cd3880e102c6694f3189823402796c4db088136366c690b89e5711ec4d64f258902268278ec6430c4203ce29e80f29e37174c1aa83e288b3377401741258eaa102c2788459024a0b826ffc33d1bfd3c563188c8e9e1f0d3c2224f0d80aa0dac781c02d03bd3bde30484b49deb38ac90746e58b7a07343724c8f8a5216f4647487b90f6153a779c4c715b93bbe222833d0aa93ba62de86e49dcf11ec4d4439387260e9c3bc875d096d3b2e24487bc9d93174c1f64ec7882614f46cd4d959b0e194a372c64d218636522cbc477135513d62cb86e509e93b0e56984c315cd1e06158817c8e471c8c3c04ec189161ef275ec3451d213ace26e8e9c8aa70cf42a94dc39b86143a756c4c71ae102e627380b89d53139c27589a89c07139c7014e9d8ba6349a74dc5df16513a5e294859e9d2306f445d4e8d848a1c343c14e89898e12fc66b4e8383ca15b2453cd8d0b39180621386011175229645288a69cf70d140a486010aa939e60868471084539de19f90909c6f38dc4be4e399c72260a739c41321a139ae209833a9ccf0ff46b24e6188261882253c4a70585392e1cf833d07c5390e17291149c771d7425a4e3988ea26aa71bc479133538c608d81dd057138b619f847f22160522373c6d50dcd38ae09f81769c2b06e47034c8199023852713c407074e11fc19f8421079e1c2c3a84e25867e325a5d5cbab0b8e16fc5814bab9756170457c4e23867e05225aace230b8e16fc5aa4e23994e170459e4e1f880e42e270dc017005a0da270ccc33067e30fa70ace15099212fc64f4e159942130c66a4d89880e36225b3cb670b7e17045a14b67997e171c5b34e138902120c4c1469f89ba175c051869e8d2f1a5c2124e11898e13046834c31989e12146184cfb898e130462f4c89938a262423f89a68fe732546898cfb1a220dec2ef90a28f4700043f945119c2214443d18c888dd3131c3744e119c2a384c7084e17897e337270acccf19ca11f46424e1388ee120c6464e11992a11d467d46599ef6410c73790670cb23faa644ccd308f23222707c47b090a25fa705c98308fa26aa0a5c27102951f6e3ed846e9c13132425f898e9c0f09dc10f43bb86be0cc41dd4e05a1d2031c2804b7396e616fc2e08b4a96e72dcc2e38cca878f41fc83b83c71de5380e2758c589c0317446934dff880610fa6fec4f11bd1316e2788c5a9bf71034245843e894f476c34d87a50f8a129c6614df989d611ec05b4df7827e12e26fac4c7097e336a6f8c4cb099229526f7c331077d1efe20687be9bdb012c0544de7a12642741c58e809bcb132c25f8a7495032a042e28a00900f139c40347bf89161efa6efcbc30616319a6eec6450a7e18826ecc04b01d602a26eac4f109ce33ea53fcdd51a0e131453f4dd5897e132c53b4dbd8c3618446de4dd389b2028c1b083ec9b8f371c62084c318bd371e25f84c9187d371625f89de9b7f28cc25f8a349b7b07cc2be4cf789e233da6d1c05306d50b0e16188aa9b3b188c6db4d9b8c8618826ccc5bd0b8227f25a4c5bd1691364e6c98a57099229fa6c9c4d1099633026bfcd7f0992132c5284d919b2231042688a349b2313242658a2e9b0713444f04d7f9976134453c473d8f1e1cf42b646bd8d7a087a6b8cb4d097e2d3a117c5bd045e36da352c5d50d4929766b884bf098a29726b8ccd50996296a6a7c5c11a9d359e87b86529ac316f46b388ba9a9f22ac89c8cc29a97171436a444d868611343f3c7e70f01351e2028cf49a43133c690482f905e193269dc4c1099a32ca69cc89f1ac91af629c86bc9a5f13042638d049a4313042638a6e99f301541b64cc38bbe18cc33e4c97880e230a380c34516e908be29486530f4e1dec89b854f045e1c02647c1cd2189320626084cd098e32c25a4c5c1164d2d1604a8ef291c3135428c486f90de1e02468c4cd0d9d233e293862d21891b3629785df0d99))) (q (q (ReplayFast.packedGroup 6 0x3fec11183e3073e0ecc19b8fd50cb231dc7c08fe9094a30cc7018b2518da31ac2e082c29867476c3d3875f016e3a14850909720be3ee41c582f5074a30ca63bcb2d1f3e31dc6a78c749fd33e04252886716f20c3c5c646598a021024069819902ee07dc15884a50cb13f5626e83e31fd23f5489081951fe2126c71b8ff69ff717ec33a84a50d293fde7fe831720e13fc625284669fd310247eac177056212947544f99803200ac05680c101d636cc89085fd0ce205dc15884a5210136862e880d11b4213741db83e29b4300b460980190ba214dc05680c30182031410e85010b6608b42ee8da118b73f547cc8e0318b6317a7eacfd51c6e3f7664083071f413f5671b80b69b430cdc1cf8da118923e647c0830f0e922e365c584e71719368632f8fd51b42191c7d44fd585423ea67d48fb58c56476c8598f8c9a8f39a4834838b20d5304e60980a1010e351c30e853903b23dee15c81150f4600ba6a3c5d101a23dea669d0870cf64222612ccd31a8e3372609c0d10ba214dc7bd4bd59ffe0c5c83942d585aa3e823c5c8531ac903462bf80d0884b434474d84248d2f19144c186208a173ea47da4425822a0ad216acc2509d6304a0e2c5c7048d03460688227009e010c2e881c501d617ec05683d908b643320e2c56301a2089c2e882d51a4a071426b86851f6217f20e2c0d1044e158c0e282d5809e021c1af82d4838b03446928fd5045a07142128c6f18ae2f8c63a8c770c4e131c17d85df0f1510966188d25045a158c2ac804f067a010c04391db0f4e1d347cd84a50f46043408a8fdd0d2a0bac1568425005e0724169911908061a5c4b544258c46089c19e83510622191c5ea8dc7084a0bec5aa8db6838b03447ea81c5060e25920e2c2ff1a4a08b431191db0f621c9c0e28f690b821a6c183890b2416142c4ae41c59a4a08b42b18559009e0cf402180871f3612943d1810d022a3f7434a82eb055a071401781c905a6446420183070d2e255a0e2d1db0f4e1d3419e8351062234643238c8103893f5669285630ab20344113804f0ba20834707802d05460da415c84dd03363ec41bb822101a6035c2808ff11fd230c47ea4ff199123f527f4c2ff011e476c3d387071faa3da42e08243050e2e0e183890a96f32e045c1430996f20c22707c5d104462c341bb4e0b9c1e382a23fcc31060e3fa423f8c249fd712145f34fe998ae0c1c6074fe3980a0c1c6264fdda0ce40641149058838b10a43d541a1806e08040d040d18086034402781c501d602b41ec845b0ba217ec8664fbf8c8e1d6a743c4a51b523a1a586c5b70bd60872371c115005d0716068804f010e158c0e28d2507b20b566bb80bf17d1085e3d68705060e2c1c58a8b11215a2c320e2c1c50dc6158c2ac80d1009e021c2e8800117d20b5426e83511f6217f434282171e7a3a6e15182a5005d085e000804f0086021c15e82a100e23e6c2528da9022a05b401781c905a2085a6e6ce9b016d0b566bb80c11b6617f434282d51b992fa61a98be89b9b43cc89082eb094a36a46e642d59aee00346d98043057a01c47cd816d023e066c6d48fa505aa085a4c1c2a713053ec62f98f87801a19d2743ce9b2111085e74d902f20e63a1c7df8f87006e039410282169d373a6c1838463962a177c58b445d88c611743104dcd9f623aa46e690589d373a6c5954fd795160c3c54441c58dc6158c2ac80d1009e174411080c304fe02b43dc85fd0d0a088406b827f01a6088c0e285630572066c2808da91fab42a433d90aa8dc7156406885d10cbe0ddc2db85f30bd643343714da99ed63222371c21d005a013c37147498c8e1d224c1c2a9005d03460ec80d08fe70a040fb43bb92fa12044c140d1809e021c6d487f31a4a0cc41dd80d117d13f2e2df82c297d3047c5c847f397d21fcc26d85d11f87003411a4be99b5217443f9835317d2096a7dacbe3061e2e525f4c04f010e047c00f8b908fe736a402780a717d2010c2e88fb51f861fcc00687b69f8717ec22d86748fe7013c0538369005a096c11280d301ae129402780a706d20ccc879833d1f86144428190a919023e6c08687ab08521cac3d791db1baa1fcc667c4eb19e91eae3d58cce9f8712942808867026e119a7ddcfbb18622e0c6244fbb97020c2c5db4fb998da177c6354d19a3b602dc3d783070e6234642748b93899214325c8c86105720a8c0174b83816e2e441878b8297232e4c2ef8b9097072f842ef8bde9703476c3d2830706161f145c18cc3170113a62748c229f6f19ec8424e278b7e389a6d4c04f014e2fa42e8853506ee16cc6928331043636a443090e89f0b047c15d4be98ba22fa47db8f848dc71b8c33a4fb78ba209fc179822507fe00b400683690be608627bacf7512f13e763238415055218825f4c58717d13e365f5867c9cef136c858802f022e11023dbc4d70f6d11fe23f8bf0989332046248c6e97d33e342e7865f0be617d433a8fb71869115605b8be91f3a39dc22a84e717f10cb628084fb03320cb27dbc24d1f6b05cc7cdc2bb05720a841754c3583b209825f5c30b060e2df42738b7a8fc3029c3f044259ea610925eacf9b08522f525f4cbeb09e22fa2618cc311872315c23f8c6e986330c4241848118692de65bc865298933e7c62443099712194c3d3874d02920c22754d067062e3faa66ac96912ce25ac716896e999f) (ReplayFast.packedGroup 6 0x2fc26d84dd1622135c25e866d013a0aac1588175224200ac1df857f09ca156c1758fbf094a144462d8e37172a346466a42f581a645320b7cb67166502fe26d84dd09ae174405f8db5056601c4879861f0c2612941608511210102fe04e84d709b6070426e8b110afe13940b7829b044202f406080c5017d05be04e84d709b6070426e8b110afe139406480d301ae09dc05fc50118ea05bc156811b094a0bac05f85110c8e06942098464817f135c26d84a50ba21374433857f097a069429b856506661d2405f830709d22da45c584e71fb902fe6248b95017e2e2c70182f4834b17440d2888a98eb05d46aa82b89623316458844e59b661392636c5f506ed2c4629a85d10aca17d41bb85b3066209dc1dc873b818a0a6a0e0c09d0ba21a1c0e084d70e75070604e81c10d0e174426d873b8cea185422f8b110ac9070604e873b03821a1c5884c5d8372088a588d23902f90b0e6d48c891c262c441614c5b938a308e4e889bd134e26247138998975717442f4885306ed070639d81d909ba12f439d8687038232246d48e1305860c8c588c2fb0c46072c1418c591ed22d5410890c085872eac60341c18e761a1c19084dd097a0b8c25282c303822712161c687064631642bf85f516222d9c59984e91842308c1cf82c298b335ac609c5d10a6a17d42d94bed99ea3d5467f473b8d0e02742e8873b0cea18542b2845f88be05e40be808901a203f4029800d17c70cc40174b9596ce2ccc274473b813a1a1c19085d102aa1b1c34382e30e7612942e884dd10ce12f40aa857f172a32246d4862323b63da43d385c10daa0bec5dbcbab17da120c6034bab89023faa5cacb9516ce13a45998d131982344468383a70bbe429a599c6230ca636dc3d3874d05f62d3c5a18b331c462d7a274cbf9182a13a47ae8c22972b0704588c6530f4e1d7c3118b8b061e2eac6db82fb16212e2e32987af0e622da4273850c96d3306c60c85df21552c46231830f05de2bec57e8af91c3e2c0a433c3bf0a6e1f4619885648d8f13742e8853507e6159419890f311160ee408d86c687e70fcc1bb473b8bea0c8a363c0d51f250fce2e88535161a099600b802d111507060e084e71f420c3c5db41c1983a0c3c5e1412981e204a20aac29504c102762e88087013a1a1c0aa81c10f6e117c44190d3094213e427b9103064505562e884db023e19d430b861902aa11120e0c09d008607040ea81d9009a1a1c2e883f30cea197c111851d094a1a546448da91ed2084413281b2883f2574240895684cb1a1c2e886750562158c1328677083e255a1f9c68709ba02b407583228383027439d85d10afe0274189804309ba05cc0b882b90576187c309861d05460a9415081c10aca129469287d1044e0a54160851109f60fcc7a78f4b07e2219a1f9ce370d8d0a261f9828890cf3ce47978f411e9e3d5c02e8267030e039c04291688d8f41c47428fbd1ffa1b1c82847d18ba2383c6bb85b701d636cc04d47618d0e1782231c463161e139c354473b8ba21a1c33a86150aca349400640d1805a00a489080d50d1902762e880d1013a136c08f8445088e185c20687b7094518e62f9878b1f6118265b482ff0c11126e24d88e48c1332046608c9519ca341c2e38e248a0731246408ddf06162f242738bb689373efc73942459cde419c1019042813b010c2e8809d01661eda0f7c0c11e6d033e2e088aa817f418433d905e813b304c067860903aa02fc43380d10afe17442ad809d09ba01340e58087011e0f8c1cf8d450fa2439406b83ff21d23a6c14d81150bfa0ad433481ef093631dc1228e8723b63e043d382110ebe3194636876718a9126e08a82b503de035c14d8b8083df144420a88e505d502fe304804d019e219c60980d10afe010c04385d1077e02b405f80c3018203140758db30d7a14042fe800d0ce2156c6b990d11d36045485a82b502ee188408186390a063fc424d864918b60af47dc8e0303dd18e623884670a21140e006850305d5182643380d1010e17442b2861d034b14e47188f7a819f219c60980d10afe021c04785d10cbe14d42b281cb009a30cc1cf8d4f09ba0ed40ea90cd0be60694106821d019e034c8688501162230c41228f9f1872319c6378be318ea315c2038767061e1d845ca873b0e5218e462e4245822a476c7c087a70f5e1c1c38d875f1d0e0bec12286611c560bec18782f70c1212e45c58c5f0e52232c62c4e87963e2c943878b22962304540478177027e2c441838c1d1632303c56082ff0d920a1c3b183f5047d2c4604791db0f4e1c1c1838b1105fe08fc143890a96232c44587870f16152e062528b809a9f02b406283b8986714d42e883770b6e06e45864bd585420a3a472c2a111c9140e15084a50c42191c2818b819fee19ec5ea42f585ea3ef20f7ce8520be41c40f79050851f0a3c16b486798261744068857f186611c42888c310826353c26e8da107c60ecc743846510ce183486685f318620bac6448fb717013a1e288847109c214040cc846b0c8e2e046444da18a6e00b41db8e0f0465353e6198511082630c40168c130032174406885370aca00ac2bf80ad1902030c06080c501d6087489085011a9e36cc2fe867102ee0ac47438c8905fe188c7b485c10d35353e28884710b6617744338fa8986717440218c130056034429b802d0aca15fc6d08f9909ba)) (q (ReplayFast.packedGroup 6 0x1ee62eb87b887cf016c8b543e587ce19cc1f24129830604a2401c6251a95200631286d48ff7130c36547f580a643cc09147d18ef615523d1c05306d11e860e585548ecf067c265850e8eb716cc197857c87d7021c04683ea8e7704cc235463982660b722bdc9831f7d144626084cd116905d62608c96819f202c24287f4813b187430782da803f15ec31040018ba2027400081d904c20a5c00f851106c601dc0ec85d104c217ec05990cc803f02742e8800103b2098412f86670a22033c0ba8639003e07061b28be8819f027400081d90a22174413081c109b617d42ac822b084a0ddc0678f9a8d3f37546678d068cb3359400646398a22174412f808b04c215642fd822b241219d2304c539045503360449121019a00ba288c5d104be09842b282910a7214d4112447f8c8e3982231cdb30bf9109612f826105220892199c1dd084906960be8179022a0692010c2a11a810006199800108e2008404e85d108fe14442318c888a231a143db865f1eda1462231c0010382118c618447f800207042e8847f19121a143db865f1a72003223fc0210382174428886850f6e197c23f4511800207046188c810c4636a470982ff0d36171c4c543f38bd609ec2fe424184220902000c5d100021a140e0809d07e6436486f8351113e353486643f387e6174400086850042070423fcd390ba21a147c343f38002174432f87b680030004199c021023e02740be430986a6103c22243058b8e17045ff42658bce16ca11ac5c70b82311a10bc6430eb50006010809d0ba2085c1f68000834b02240174001838200040d28234842f069400081c1042e09941a88021038202742e8856307d2351406b82c3094a08841144235846a3124611860884cb02740e080210002069410b90f30ac61564115822304ca1294114426585ea18e210bcb19060e2cb20d2c0011006008404e85d10cbe14d433a857f034a15942fd85f303ba075461983ed0b66087406180d301ae01dc32c41a58042027449d82651b42085c1b185d10cbe19d40e0839f011a3a6c25285350ba217ec2f985630b660ae46be810d11ba0694813830515c62b345758e110f422bb2182c2871b9240ea0d2cc57187231bc0d28c6684cb09941b4833118660fca132c1750ba2197c33a81dd00a60fcc15d817b0be610248708332846b08d467284c9195108d626384cd198108ae2e88264842f17441f441a59c221e82067c5d10aca014c23f40018002129406782b12101033e04e802102f900060008021013a17441f481c10ba2033c30e82a10aca0cf418440cf8ba207042bf80210002085c11a809d1c62129415c82b305d6003406785650a6e06940448178819f043419e8fa50c8e194c3d3874d190208ac27d84290f561cea000c021013a174428880010ac60fb2000c511073e070432987a7226e15fc10b85d10ece187415182a50542159434f87490ff6000406783048ecf144410b8021013a174415c811507da0cc46a280d50c7344840bc4511813a008410b8767077e00ac11a85d1094a18e46b280d507fa14423b3c5d110cd085e2bf82168e9302345f14217838200842e8865f0cea08d404e85f306ee085c1f68563094a1d2420481788e930ddc1cf833317023a1a10bc5350ba2008432f86750be616cc1bb81c10ca608d404e821703aa087406180d301ae04bc32cc4a507721964015851199a644846d242178ba2159423f833d00a638c415d817b0c3e184c20490e108ca085c199c73b0cf63c2210bc7af042e0cca23fc5d10fa2222a115c6530f4e1d346e6851108fe2c8a114c22920aa3bac1189014845308ac11482391dbd08ae767822b20191cee8168f07047241c2363c30b060e2bca288c6530f4e1d346e6847f0a070c1c587447f8292139c5a74333964a2c8419988ca88ab2ad42668ab686672c7c2638b2485ab131c28942358042070404e85d1046a0b0c16a8fc2853702f4064829a85ab17442fd86751a9a35941a883ec8587035c39d427b84ee09ec2d94235804205d632f85d1046905be13b821c817f012489140218382135c26d847f004202fc26d84d709ba12f462d40bf8586174426b84dd017e00842b1855b0382194c3d287c509b612f4336809d0c560b540b78f8d060e0a8425287a31d520ac40ba84550112126a0b7c0b70ca61e9c3af874d10020ccc0868175011204fc28182a109362f5c701816e8a0702dc5c48b8d06120c3c70c8d8917b50b5633888be80430b0c05f81c109ae137426d866d0ce2174429a8bab18660ee419b85fd0bba00842888c3111ca3ed464440218bba13741dc8021011a0e7c26b84dd09b612f433686c71892140c18382a109360b52363c4d70ca61e943e287a70ebe137426d84bd0cda18ac36380b71f1a0a8424d8e368d8f188c7c08e8705f61a6c2e38c41187e1d9c61d42c3817e136c0e0809d0ba215fc36382c309b6135c23fcc3108fe118e1838bb68587135c26e84db097a316c33884d709ba136c25e86530f4e1d3416182a10572129408685fd0bba02dc199830712ba41bc2738463050e2ae2199c33302de2f6a199c4e71fc6386437442c389ae137426d8b7917d60c245c48b8d1c320c3c2738bda832b065409c40bf89ba135c26d84bd038202fc17a83330586445408a8bd50afe35e2161c2c3094a15fc58884e5211219ec7dd44e9854a3e4a199c1c105ea) (q (ReplayFast.packedGroup 6 0x1a1c6944b11880a18bc5884f3b8d063cea7f5c5751951286650c89ef05f227b250cc2ff05f6286258cc30305fa2c627c9c3fd1f253fa600b802902453f96029876a8c030d143004fe389ee0ef222cc2a1004211627eec67f0d693f563c881d91ed93f3e02580aa9f0319cc7c08d239a460ae27e2c6851a51370e2738dc296c3171c2e18b608e33143c38c84b29f8300b410e822304fe0182722c4811b0139067e08e411c8a08047e74e41840a07fc7204fc19f8a38fc1018fc09f8700a400a81de9f7f011c8914fbd85fa36027ddc339077d3a7626c8e9c9f73174c34290ba9f6f170c2de8cb69a53197c6944fb59d360ae27d8c34500210d861b0801c9f5319c41f64cd399a62eda7d0c1d71f3f046c15c4f9985420acc3e381d7026600ba6bdc2a1176e0b8c5ed831f05b201446bd4f9386623512741c30105f22882679c4cf1485268e74189a28b2f33cc2758d0288e713bc4e289a708e626ca277c4ef0b2e267a277c48109dd3e3e4c58991090226627c6c7f30b651cf6455852f0e793e2606981f69f0f10347114f8186a60d9421e8b909ef70c0c2e3809509a2226a6d2c3551b493db62ec85649ebb184c308811f1b9a3d5e15c87a1867a1e827aac4a308813d3e17f88029c2f075c09082b89c2300bc858834f1b9933967088e1719c91f862ed87e09e97187430782d89e830f646f747158e2a3ce6185830f12a13cde338817c9b830aac6a1427784ee37026ded11903ed15e629a8564803f15e400f45a98b5235121fcc2a71b7a37721c1c3f90ad20e0a5bcc20316f13cbe26984449a870c446a14f23833204e26cfc5ad0bdd0e162b4832907f20e122b9c5731b3d384e848838b1cfd322664483bb8776384c242899e9e430acc88a8f1f80a2048a78dc9351e33171c4c94f138b8624aa628cc6909023142788cc51060e302257acaf51e132e3c1878bdc95eb0c2c1838b7e8d8f1b1c57a830f16093c1e633893a9dd7260c3e34469826a191c2344edf89ba0f8a115c02d038608ac1b74ea78afa163a1f3c0f107cd24fe0cb914e8e2b1c5449f4d87923224340cf88e89abb050c6ae4a1b86020be450d4d3382ca212a46ac2ff060227c2463c0ed00f5221e26784d1194920d62068d9a84870fd4121482d880a11dc211473f8bae231a35dc211011a021c0458089012a3b6c75383a70286221a0c7c6851a65009e0c78d868037006c04380270026009425e86bb034a20c426184bf105a1cfc41a46bb8996131435d873f11a93b3e24987c0918f13641af83ea8eff021c045877e9163124c0c245118a22231c26188b08327021c0458192914f0e9c2df88a709653aee31386e69d73176c866409181223c420afceb91f12057c7904e5f82be3aea6f5c6670535353e6f58d4e9cab023404587648b3339542cc8e5e9d7f184c15945538806181c2a98dcc9a4f175469341b189b20d7c0d887b89d5716fc26886d49d533aa426284c1143d3aa651084cf1809288e5118c1509962882511c4c5097e288a6dfcdbf0996131462f4ea587fe0ee2116c08b011a08b274bc25f1bcb03ac0554d059bca29f42628d049d2b35f401a85b29d230c0c26586d49d1f0d144054e8b87820c92392d0c30aa10f562e183d50e4a155204fc09f04c13a1e2de8e909d0712044e04e738c8a0b82730c63b1d05041608282c09c6307346f1424185f609025bacb750f3538be728838d20411c5e00b87169c4f1ae48928e2585460aca711c4d906be10fa2bdc57b005d016602c8e2281cf03940738e4c9c47016c02f8e2e9c3340841fc902a81c7038c7f24e0389ce37a2624c4db189137ce34683310019377e04984d3090e3756029843e9b9f373c20291049b63102c6d842658a7609920e7c6f10dbe073a6e6c4db08890a36206828c8a43179c2904dc982c605647524db781ba01ba6d4c27f0449369626c84469b43189c26786d49b2b36540af81591d7d365675581631f1d353e6a78e8e9a97352c7454d879d2a3c7c0ad8f2e9a9f3ca40ad8f189a973c4c0ad8f229a730ac419241fb83f607dc16991189a4b009c1b5439389860e4a690cd750439346e1bc80ba80db00cc0364b9b8c6218bc5cd4d19812a24ea688c0151a21344e04180811d4d3446015836a824f060c6f981269a0f173c7cb427d942227840f28a7a83eb06fc13e81f499eb03ec8f08136832b030c86e41038206065266ac0b519a70a8417180510569333e01a8d790ac92e062e58b809983175412d4ca9850207ea64bc4e31a35325620284771b2931de08f911498eb18b42ef867c98df0ff41dc4c67926612044964c5b983e0c3c5e24c5789b20fb2624d0b1087d30ce42985e90b61308e2f485b297d7078416c4be98bba1a925f1c41508d52f6e171911497af0bf436a4bd58c460bf4268869a976f0b8c03848bb8a521bfc39088bb0a9d2eae3438322972b188c26883011b6d2e368728464971701543a44a5d88ee29743294b89844208740e385b0970314d42d94b7981ca01ba0f8d13d03e12da626486d496cf0e7c2d84b4f8286483a599c52700092c7e0de80109623361c32648bb9176072c106825a95c7188421782b894bb1e9c3a68dce8bef17542fb82608513138414442658b920992236c0a708d916762de859c917716f474b48b589b23c6a44fc6891105222e6908a5c8d5b176c35645ff8b5a17fa405c5bd1175) (ReplayFast.packedGroup 6 0x197c1b850a98b863ef26c6c6851b19429e2e1869a9b1b135429148bb8b7a22ea646c2fb1005259e4a9830712cd1c0e38184e709e23232679c689064505ee26e817a990733cc52084cf098a320a25cc21109711c760a1840b1b1912e61d3840b02861c7425c50a5899640ca851c055203d138e23d84e29b1b363441b50a1881a3c7284ed01f088137de22290610822103c0eb81d3005d286e50d8df717a115d62ba82d884ab05f402782549ce3136c0be445188a239c284cc4452132410a84dc1d3203d426620684a291b3136c08f8e692086061402a88d88207040c0bb50978c3615f284acfe90571424e07580ae9b07072c69b406380c6360a2bdc0630af5281e0318a06822f018c08b476580c61d927dac0631f693f560318fd49f33018c7cc40f380c603ca78ec0631e393e060318f8088b3018c22c4ffb80c63fea6a1c0631a8537060318dc09717018c5c54e1180c6384234bc0630d2d1e4603187909893018c624474980c61d220d2c06303490cce03183328937018c24d4e7780c639da74dc0631d35070603181c09723018c5c8498380c6260a088c063022135be0318d6e8f0f018c3c3509180c6440a847c06321a1036603180d8805f018c017501f80c642c2271c4e3203d235646a8a2d06062c6a846c2fb1b0137de17c82fd145929162e185bd18f9230e26784c71489181646186051b011f9e2ed8d34802313341a28b750c0618143f380108f371c043cd417b814e11b40bd839f1bed422e290858e9cf317142de8b388eb714ec3ad4cf3898233ca386c70d1bc51e768888e791c8515263ce854902911e0e2ed80a704bd1c3638687829b1f0d946c78444a11302c4422804b088942160588845009a15e2841c621061b018c186507f8b9217f283ec5d321b141de1a7911c8dc7018c08d86e2a0eb03ec09c504587164112838c4d3094141b62eb82748fc7170c3fd406380c61f8a830d061057141ae08f877d0c3e3732734c11f0efa187c22047e983fe39a2032c5d30f31018e3f4806500c60b8c16b4b7996f20ae2833c62b09a240ca832c123057138d61628e34a0c70e2c7f94b798c3e06123f7c6710bf91fa63f783070fd11a668ac869916f1418630f8444a0bb047c821505b8c3e1df282bc6070aa1415605385db04c1414e2ec8f9696eb170c5ba4b1f8b86149c58f47e38fc60c3c3f444b5898212d23ffc11f0ffe3732827c10d051539762628bd6840b081472e4ecf89a63b3a825c2fb05fa280a824c05506fd2bce2d885b704fe3482502caf306062812821c4db088d057e2f68df28123057c0484ea394de13c4534415f82be058c0ac8ea28e1b1c341204195832a3efa81fc6850bf93abe03f80851d5d40f60f783bc832b06dc2c1819499cf18943138ce6a073020c03f80851db5360e85884448af711fc2bd433788163132010c337004103e65258a57149a064407c4195808e06521efc4010a0906560ca81f684d70f7c35042158992360a0d6c1ad04d6085281bc5cf0a86086c2d950338c4647aa440c881099e133452b503186062c2a817ce0b13113b66041807f1db121be266834510de3ec2814c19707fa44840158d4c80630fa401883e29ec73d8c66285c716dd3d8e2e285c316953d7e1ff8da690ff149c43f4e1389ce384a084c153095a04242374e878c4a3a1a787ca0b0b86284a648ca45098a3242775c481051534960098d2488d313e42344259810e096276ec1330215281e0648eea82830504183830f140d3b4e2068d3098a7314c2ef8c549d9b16bc310480d901a270a1e4c3c5079a3c020d0c5c70b8616fc00183c91dba38847698ecd04e20682083c10702a5115e20584f108ad3b9e26c91088e03170c38048418c662102120c5c1048136c62618db0986717246194db789263d7a683c4d91e1d01ce2e9807281cb197c68340e381ca038a036c0dd00d9330614a8cc0806700cc6db41558baa0552756c65f183514862e485209a2701fc6894ddf881a377a253c623094d03e631380f88c17189c305422f8c4608ba586c5c9161939ee2ea8424865b10041964e398b8639ea716cee71379384e2638e2c87e717241f94ddd9c723d8a6c4c5071d59322e2608d88854f0a9c6ee46ef8ba61bba381cc8b09d632421c7c27f0b5a1c0a1c4c38f1c260e341c48e70871f426c846838f1ce9045e08e811701e5238634288e083331a0c0cc4977a3ea1552406c80d12ed2dd6264834509022dd2259c4b3073e3b7a391c723215900ee245803b0d6940962ea8218a03f477c2845019837236a264bc4db05190576907815d192d08260f28208a02f18bc24084c721f1404e34488589c7713140a18e3a896b101c6d784b5021a38aa380c4cd0e014046321840d08c91a6e311869a8cb7149c73042398cb60f720dec6250a4e170c0de887e839f1a1426a851e807b07fc0d48239007a073a806c28f026d402e2de85c5165521062978840a0130c0c04a84d1217e091a802c53b0a7e0892801c1d91f3540062e38e909ecf16240004e399c7211f47b34e3992fa11dc4bf44fd89fa38e44cf4d9b8a66366a7ffc46b01f60b023dec2e500e1066617482b30c26197201dc40d0f7a10fc029836b00560cd4198846508d6066409b803b001a356224dc2a1093515e62e585788f3b0a7c3ce48218d060ba44104ffba2062eaa3b2c30d0ec93fde15086209fe3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc302516f83960cf42d147b98b823a420d8c7b90e7e06c2818c305162d06c63a881b082d740c40b5478390c21e0c7b6861d1c2d0d8630f83608023120400844578c6a115a115c1b7045507060e08e7983c639e28a9c1e322a52ce60f18b38907f197c41f4e6989b639a222fc66d08bd3abe0408eae99cf188c6734d07881e341a259c4bf09651e2626387889fab1894365403b8c7e00ea300c5c30c011cf62ef873c8e3312fc38c4dc3897e370a722c4c71c8908ae00b822a8b530ce42d448a78986229a7c8cd4d1f211e0e3338fd486670ccc7fd45a38f06168c2365031901a16f440dc8ff103625ca3bac0530ee9287e50f82fd2061287e50f82fb13e92806500830305f628a28b6c2fd13d5280658b82fd140145ae17f82f91249459e8b3830105f223ba8b3c8f105fa25420e0c1e30381458e8b18a2f06062c728b1c2ff060227ca51dd16316560c0c51d516385fe0c04500515f92ae11dc4ac4be1a2be2f8417e8a3aa2c3184484b515f86020be4514515d88fa26c28adc5d5031d45661a590d89a5f187c1568d2e86df014c1b7515588fa26b46b089b0a287190c206848905811e8e3108311086a1e8a8a0c8b103a144fe23e896c8f431e843ff513d83c6440e835914d0ef93bbe0e582b11ddd33360068f9308dd296652c84c5199934be6838360989734bc6254361854631e41b08e9aa1ff11c429184729beb301425f8c0699bf3a2466f4c4b9bea338a19bc337189543f626589909be32f7453a84c314a92f7626284d1196d29f66f88a7d09a232fa458c35d069a31e480f88b094f310fc223840f18f1274e4e989d706062a2a305c4070c1505ee19e817a944b29e41818b6493fb27f45128303162527f617d82fd13f928de51b8a2506022f72879c93505f6257a51bc2f905fa28da795cf2b137d32ee26d8cbaa1c326fc26588fe9e3b3c744d04acfa1c22b7c2648acea1bf0d546fb501186b639e608f906b1b9a077473c4e3b881613c471d4f8b8912404272fd14309a244fa4a2c9490902251207cc19101f213446e4c4c5193d221e881888721fd298e6e48a63099a29526e4c4cf09a2329a07cc6650322437c07c49e393c6134456a4d4b89121f0a67bc35d00a2111a403c80719ed2f7e5ef82ff05f22c5269dcd4b1b92397c7c54cd79a76328c2618cd6979744f487e4a5f9796297a5ddc62d17751d1e1878ab88b2f165c2738746a1e31a1424988589977047c7654c85990a43c465d4a5fa1e6297a881c88714c12ca68819141146d27fe59489ff05fa2c52594c30305f6289a51ccb2913fe0bfc51c4b2986020c0c5944bc7978e12045da49db93b616fc4f35065805a00ac00c81df20c9454e08f87ff22a30ad48a6c35d069a3a6a8a5c3450c15452617d8926820b187c0824ffb85660aec08d8e9a9e3f1b8c74d82b4974703040628ffa95a72e8c26584d1174d085610a8ad30996276a5e5c4cf099a2942581cbcb160216f45814bcb8b8217145e54b49a0162d246394d9985663c7c15a4a819b322a0278fcfc31e3d44b67018c16a12b0a8c84a4ba3941613245084a7d9be229f2506d12d17461344506512d899e13345055107a25a133c88349e593ca134456b4bbb8c5e18c45dd514789861324681511ba236096a73cc1d5203d32661b28353005d2ce626d811f061239a42208411211d2cbe64c8b2f0b7e2ce264cc5c10b8e31f259ace79166a170464c51458bb601e25d2c4d1098a2e928a1ca71098629428a0c303164d44fe2628cb289730a7c25c49d385fa0bec4e9513d85f20bfc5894f2381f63c8a88ec44300c6362626984a29ae3157488e4b5f9b1235c42608b5e87eb35f41fa513b81fe048a89cc04d00a205f289ac4150e7544ce80f843e994b329465e84cd19c144b656784d113b9441e26689da986b176461a47518a6e441a1fac1f704f2096a120c24107ea1d42895c4c509a232d2894cc79088931ae88f8c6a8a27361c28989189f1b35f47c645e98bd2369a893cc0308f6301a39dc6470e75447e480819f138127c64f885c7147d44762168620a237221412e510d8c8e1034869510ba11e14dc24d51078a7231e2882c13905b542ee85d89aca2070bfc18089fca1ff133452950fd964e0bec5ee4ca5898e13246524bdf96520bec5ef50f988f626ba87bd0ff1f393c9679289be9cef0d3473b50c98b862da250cca1921920bf41818b04a1eb00b400c81dea1e713446514d01881a11ba67bccf71a0143c62668cde97132e242da50ef85420b8c5db8cd505b143ae17183dca1c3131c2668ad2a1bf130c52d50d59162110c24484faa137385c84d50d38c4219b422050d1a03e1a5a865c30718d137a63d58de89e43005c0eb82b9009639ea16ec2b505ba3c8285fc47d122931e609090be948b31e45228c98a1930c0450c4c158982131c60a50c79d561fec52d4c79948a16fc63c4dd59baa1102769c62b097e139c87c4ddf9bbe121c1b58ed281fb03f40a947f98b8a1fe2271c4bf09c5430e1718c76a02f13ac80b50098b8e402285fc119005d42ee23b89a09e3b133c2608a70990b13242638ca285bb03ec16e4a41833e138a516ca2d09a230ba209c4131e39230e4618c85148142e617f869a8a3313842698518a16b121c7694519890e1462642c8c309963212859cc8b1a3a056414550b18606200a856c4d91a5115262038548a157) (ReplayFast.packedGroup 6 0x324a192c37f0d120c94120837f15120acc26986190bf21bf218fce27063d2a261ee824106fe134c3448a8915562ab62698522955710ec5cd82b50c322a9a552c5f11d4d2a2662c8847128127567be8f7f1c6508be55589d515122ab45578aa509a208ba62cc24106fe1a241ee8bdb075a316421d8c7d0ac63c3263ec5d32351316612082a106fe134c3448c59154e15fc306898705b131661bf83dd0d12090462c8d310c2235ea62cc24106fe12541ee8cd523ae163a4c3cd79063d195e4d984f113790eb68fc832486ff0dfc1d681990cad0eb612082bb0566186425184391a6a17e41d6437f86fe128c32bc47921010f1e27d8389130d0dfe34383dd04820dfc32e85870c1a184c87a8e9d056a04841b580b10226438c1df83890e060f1a1bfc3dd0b0e09045cd865518b213ec381869d06fe161c87a869d1d3a0efc0ef804d18ba0f1e1e385f507590f1e32b83c718f90dfe00b81bb085e0dfa62cc5871736211a23cc479205d2e6e02a843b06fd2d5e85f892094bb3a6c5ab44799c1611e2120c24112131a1c03d82990645090652e9095176e1a1c120860117360ba42508ddd18b208144844c598482297484a8b9b05d20a542fa816f04c92e6e34385c907ba0c9415985f502de2e6a52ec6870646090452e82e90bea35ac132c2651702163a52ec6870b920f7419285f514ba0ad46b58b9b8c3a16ca52ecfe900a231640ef490992160c3c48449878e06421a046c5b30b6a023418643ad85d21a0c192426b83ca34ea120c24104d6010c0aa90952396237403d82e90572030414c84a11bba0eb411189868c031ae41914205840a372c72982032029081681d8205200d1566029913a84d7180417484a11bba1a54343826b154e12f41208bb7212a15fc0fc87611a720cf42ac82b9054a04ec4a6904d204e38d41008921122a297448945598c020ba42508ddd0d2a09ac1208bb70afe34e42ac80531e0524de49b81e5124509ae34383230c020ba42508ddd0d2a1d8412082990bf2062c25e8b9b067a09ac8cd82b9020e009c48288f714ba23e28cdc2ad00a641941b64b9b8c020ba42508241176e254a4c3c027045223aa3bac05306d918061208bb70d0e0c9415982bb0eea17e42fa8e270c32184c30e810d1b6a19d430081991d4d180625e849d09aa211c30042419f7e09024becddd131226144be897b17361e6a300c601130d411e2b183888c0326144bf897d0c0225ea781c649227525364a7894d11da411c49142419756002417484a11bba1a541208bdb052a17e43cc84bd09423c0c02a89529e073c0c2508ddd0712261c47989291312411e181919a9a7312844a9c38912810906343810d056201441578d3907ba366414181cb1e06161c2508ddd0d2a0e24553898712fe25f4494898912a612f4120882c9e07158c7814e5b9cb60e3482351ed83ca31ea72cce591cb547ae5dd8d80a3cf28046ce51e5934a27244dd8e39132d3c0e781836ca3c30bf471d51df805600640914fbd9f7a0c0c49251dd85fa24928ecc9d31b0138561248e14a3af0a848eac64505b141165c5833103aa0db272cd045208d16662cc8e589eff0e2c7bf51d380a6015415d407d85c601f28e8c8dd1f7e02fc8304e6d89a6157c1a983650ac61bf48e7843b0d29211e83c88471cd90d8621d834f06c111e64e284791365473e171807d1721472e46e8fbf0575471646e8fbf017e470e15c861f08852d5e63c82b48e1b0734386421184222d5a8dfc087011a0f9286dc2b3056a014486d49e793ce0bf455f4dbb9b7607643bac775057546f61a291a0a3731e444c18d58949b32ac2628a4c894f129c56851b780e6451e87281ce9e63451c65a84bf197929be26484c309a229ba6e4c6651e62372452551b589a61f028d8c47d135946be8d784d1098627e28d7c9f3098a2d028d6d1ad09a2130c51051ad97ee131450e4cdf99be30fc2628a2ea3572c3c2608b0a9c97277c26089dc946328c42628c4c8b3b1dec89b880b1c9616728d4c5e311c1469e53d84c51a0546964f084c515cd468e6a080f30d2d415e0e58550994f0cf40e59056974b2e9450584c3141d18062028600977f28442628bbe898f329c26684c7197d15263a68548a3431dec3a6854d0c0e109a8cfc4770f3505ee1458149021a05ea8cec08b010e097a691c28b0292043419e8d229ea7133c7a9516f8a5235848b78de2a33717046ce50c78bbe3982798c5bf218d3a262df8c4299bf13442618a3281f3198407c4c0799be3a247984bf9980e1e6c5fc51998b7e2c22184c30920c20d945c8439780860e5c1304f53898228ca19bcf53066d37fe0e98fb48d2714a42a68dff0d251e26053878886c30d8415a5197867a41aa8cac4cf098223ea8c9c64b0b1237728c8c5c10b7e24aa8c7c4711671462e6778eab098a263a677c8fb0ff623d2534ca69098a33ba8c4c96b090225c2419c8331359461e47e847b11f11e0e0ec835b0f0546164c6847d12f5460e56c87fb15d1412619990488f431e847c247d38fa600028c0c533106945fe7df88dd1f35041630984a502090cce3ff81e306a60cca8bec9130f3624428bcc04311ba05f28bbc1e5108132a61a98e9a83cf079c65485fc8fc30f843a487e0a0933e1408f90490ffd31c62c18c70a2eb07345844ce389963672653cca70992338a8b9c5bf163945c630981048c0b)) (q (ReplayFast.packedGroup 6 0x15f47408e4d1cb2388429d818706da0174138807f01be0efc33d84f501fa38f42578e7c888f190c21bd0970c863ffa218cb9f061e2fba217d1ed172d0f1e32f853b078d10ae48d917d1241104e29983c687ef276c6ce43d58cd20c8a101c94d04060794480434f874e1cf2101c94d040624dc1a781e50c4640244ca434f939e07944a6415b9a9e376c1c58d951d260d3c0ad8f16878f085c209802e87273d1c1c58f4886db0fdc73a4361951e27642e38aca869f3c9c1c58f288677197c29d8834866b3dac241869b05f6255a18fc61b0c3a183c7ff82b8861300ac1b64241894a057a118cf81061106664908485123104ee2e885648223163c553843d022100f609d803d11ba01ec02180ed1e6e0c8a0c2c1f506ce349438b811f1cd2428c220413b827606140cc8587027600f40c2819905d208c40fa82e903c6047c7c28361056a3c3430c8d26833300f425084a3023e146c000804f0332047c26d817703c61a1c773834f06c234f406881df239d066600081990ec23c320ccc001023e146c027836b066a2f6c34387170c021df430c8613154a063a0c2c13b007a06640c241f589b613741b341998d0e0ba432e85870c1a184c75982b5023e0d9a0c2c13b0d0e00f40c280010332047c73481f50881066601e800102761a1c6ee83670d2a44220c2c13b007a136c26e800106cd04ee0c2813b007a066417487ff04631ecc24e41998d0e00f4250800103c6047c8358dcd1bee184430b861b227219d405a8aa4830b1a1c0af813b007a1ffc80984fd0d2a208c33a415f85c6254a09dc03d09b6135c24e813b007a161c000413b827600f426d84d709fa420209dc38905d20b8c01e84db09ba25f201ec24103320ba401e91c51b12474201ec687033201f41748241007a0ac40af813b08e211e42698185088e07d630b840f00aa06d6773836a82bf07542b181dd063d04ee0cc803d05561a1c17482410b1e04ec0da81f5052a0dc40af917a845337bc00641f5848200f409d86871e1a02cc77341b58b1e19b426c843104623c3209dc19905c625041208199007a0ac4174868700fa0b8c09d84451bee185c77386871a52100c0e581b51396189432b89d1129e25944de89050a5218dc3cf41b5914a188c315864d0f4e1ea40b0869b19de462c5ee416194023ba44fe413b83320ba412084d30369009e0138904807b00f40cc82e31281044611783c6807b09044308687033201f417482e3007a04ec238847916ae134c5bc8121055a10d4088829519820dc42f281f5236613fa088c68708f2134c6948b5708e2058455381110b1d058600683311bde43944704111867a3b9c088862922aa24ec4e5890513320734268809507a904ee01e833d04820664343807d05d204ec251843b086e39b415c8d290c3234bc37e83710b7605844cc89211276272c32b89d1120a25944de81cd02860e4a0b0c62b0c9a1e9c3d4877b02c208a48d7869b23ce35844fe42299072397c0f5c9fd0d35058631189d30d3624a46b08e5e827700f4343819904821a540b085e1027505863438ee7002e00b438b91cf087a2a9a09dc03d048221840cc807d193209040cc807d0caa1a1c34a8ee7007a211443082e90b1e159c09d8d291baa1e64220802f0bf217c41568311204e15dc102904d035207ac37886df1cfe112c111822882770664174858f04821a1c34a8ee7007a21141718673087a0ae4309861d02c210ac111813a864b179c3ad41618d723fac04d413b8afa17d410282291fad00f612081990276005c01691cf0d0e0ba41c484a30872051c694803d06e202c61df800c807b02cc09d802d0482066400b91cf071210e417484a3028e1a1c69482a3045e163c217853f0ace0c9457185730bf218a42bb8e5902c2005c058803d114a2a22118c5730d4908be2e885390ac904ee0cc807d05d2090432a813b08e234c423c413b8ec20664174813b036b128c1c4413b83320ba4120807d078e163c32a88610d0e0b8c2698d2920c204841568c7901e6051c058813b045e063c1fd8677036a088c28e823116960d045b7422f8b1e19ac2fc86210aee39640b0c9211556080c6a3414781663ee209dc62b064e1a1c2698d2902762294058822f031e0de416680bb07f619dc0da8285044603d4020805b0a3a08c40d591af0d22360436982f102c2051a117c0b10b1e03cc2b3866b0bf217c4310833b0aee00f472c839f02762754162822e878f17442b2861d0a6e0f1a4eccacb151e2b344ec84d115e70c0c34d41eb9b2e07ac1339072807b3964579803d040641a2579ce59155739440ff8d46951311c432687a90f4e188c4e98d812316460a4f3c091040234ea494c9e723051bf60cc82e90482128c21b86fc8e07134485846558c3e103c1e3cc7905710c960cc82e90482128c21c86fc807b39641c58ef9012e351c810909f007a365a18fd01f223906668e5832504820f1c5db82b30576184c30e86871a520c7c21c843d033215e42c7842b8bce15f21e3c32504821a1c69483c700aa10f421b8bdb056a1f3c30982a505463a6c32e8b8b06a6422a1e3c241064a10ac32f85c9031e128c23c83c688570904192865f0d0e3b9c2e4818f0b0e0f7487a842b0cba0e241d690e30e0624a2215c5c90cbe3b9c6948655085610e415a861d07e62bcc690897b98460ee2494c92912f62d14479437f9aba) (ReplayFast.packedGroup 6 0x272a411c8a51e56208c46790f89047270c6f187790dee25744998991106e26d20b0c8a50a2e08cc4528bbb02c247aa28bcd930a2e35fa031c1d503ba018c80f835b1ea918de0be863702ed204e4309142882f477c7f484168fff439428f47cd8bae187474d83630ac91f0e4bd82548d7f189435f479f891210348a884428f2f331468a8c2b15062f346848b6f097233f235dc61b0a820dac222463b91ce20f4444886311821aec46f429f929e259414f894f1332273c4d989a70c76149c202914a8eb7086c1d7473d8b6616d42a083b88e730fb402580a907c603143e6462d832218b444341918c4636043268a6303221e9c3d48dc88e3b0d4c63c46fd8096048a378c0a901d615da375ca191b39105e2a284168dbf0c1c66f46d38b8a27ca257c119024200bc18884ae8d7b233c44346038c0609ba35cc5270ad91a464f684cf1615184e30984cf098a2d3232ecbc1169e2ee232ad12708ee120460846438c5a18c45e34637809e111a309c9f5098227e2305c931051624b2300c933099623aa2ccc5c30b8a24aa2bbcdb3207d15ce5b08cb287ef170c2e28b1c86370c6c1fb8b2c87af0f5c1c243f786360fda2b0ce4d20c63fba2afc5d30a670d5462b4517919e3cc227ec8cf147113d68338450855b0ab448242c5858a3642217c02d085d11e68ef8774829b11c40a68478895f048489944a78982133c533449d86ca32a2228c451061e0c2c5e9445196ee0c1c5c34447888e05f2225ccb5119e32ca223c0ad0182448221bc97905f22592218cced0bbe33aa108cced0422303a10fc5411f82087a217c54104a910ae12f81730ce9104e2d6822287ef0c0450143d7851620b45b08caa870b0e142e185c516790ebe74b825a870b2d442e38ca286e73d4c518436d8f2e0dcc42e434f8b8a170c19acb09061e2be218fc5c51e310c6e18182ff14790b1e80f9140858b0c2c56942ad938a067c4bc42718cbe1baa137c625107509964b784e712e109562e48b0d0b61090688f89748467274448289b3137a25944e589990e3a24ea0a7d195029d08c672a857a843f0edc119420998520bec5b6420386060bec47741f58c323efc46e82b8806b242401a41c5875e000a0c5cffb03a6075c78f4189890e2ab20c0d04b163228aa0bfcc2b061e2f320afc5630b1d04460b08d80820f0e2c8104035801202cc01a403d8302060c05d9131050900d601a803d00fb1374032403d806a0ba40008111006a00f40fa83670316047c12a403d822200d403e803d02be041c44f415f807a00d408282e90481044601a811105d20002088c035022207d41b3811f00fa1a1c1b8817d174635da088c03502be0ba401e810519e61292082c40d1b7100d6059803480d3120c0a78334806b2eac18d82e905c600d40348563020a3b9c83684a512a504165d582e9007a01f401a82ab00d207540ee84130ac2062c25e855b0ac60764171912503960a0c082847108ba05fc1b08111148e282428b8a4882230444329898882231e9c3d687070df6081c088842f060602540e2417f9cb2275416289431246253c47685c715e5044659b81e515ed04165d5803d00fa04141de810789f213dc8484105806a0ac401e80690ac61f0c5d5856109be062a034cbab05c600d489282b106360ba401e858f052a17e42fa87991f8604147738fb9094a01a2082c2951f8617d42c78643224a47e4034857d0a7625042388f0d097a3f0c0a9815b129a0c3c47740df94a229544f98a571e2a282a034c0690c36204a034c643058100d603e82e905c600f401a8069057208c406f906d0209037e17482e3175600d4034807d04620ae414e82a30636180406f81110abe062c25e8107067a11c4141857f052a17d4422816f04ca37bc0bf818913ce253448088f7120623ec31d852f0c1505fe6ed817f040618ac32687ad0df62534104890084072a14543821f142d05fe4e983f713d1044630e813a81bf0b8c03482b922e200f2034c03517560c6c03e82e905c600f408682ad00d2425408885d720da062c2528c89052a17d406f831f067a0f5c2ac8d6d0b6a18a4445894d02fe0686187896482ff188c32687a70e9a10a44d288f7125a1ee44cf4111975600f4174807d063600d41568069022211c43fa857905c64254300810d050615fc14a82930bf217d455382990d7a159425e80af01fa14947dd826f03420d84597817f0862080c64d8ba1192618ec0f2834e840718ac32687a70f5a1d343898203218e2e646d78b9c840727fc6ce41a188e239640c48201040506264e9818903423674560830f155d09be2bc85651f7611c4228818904de18ac32687ad129a265437d820884df33245d68ccb043f07942cc418993a62b5c56c8a9115b61704253417f972e0c3c5f24111806a00f4174807d17560c6c15680690fea0b8c06fc5f9063e1592034d181022100d65d582e905c600f42c78643052617d401a82b90c3e18740c4857c806b2eac17485f50b1e00f4321831b05c60ab401a80691f723b9c2528436806b1ae401a88351fd101a65d582e905320a5405782ad0bf21e6425e85f50526163c01e864305c6112422384710872129428a909506ce4194283857d0c3614ec237821f077e04f481c817f128215f429d82ad20ca0ba41718e5901be0174138894d058e10ac10080691c3240ac137867b0e7240741c2902281bf))) (q (q (ReplayFast.packedGroup 6 0x6c2508ddd0d2a070c191810d1fd2088c7dc86530f4a1f143d3874d09f6222c34d84290f5637a47fe905f0b2620320e1c64b176e06063fa8f9a82831a1426a83630ba21bc43ff83e8819f006c52082a10c96197c29a85cb019e37741dd847f0d0a070c1f98e1b106a1f0a067c64b017e033c00d8a41176e3e6c2e585350cbe15647f486471f1a08542508204819f162400d8a41176e033c2bc8a1902823da47b585c1099e1a6a0a0c01b14822edc0678579143204ec32987a70ba205040c084cf1b3906065db862314720c1439c84d5060e248a0a0c62b1432441c28b8d80819f006c5208bb7019e06040e184cf143218ac6c0833d1472194c3d3874d060e05020c0cbb71432441c1eb40cf867a033c5208bb7143218ac2e585350036070c0c084cf1b01070e2388d8d07750606330865f176e192c32987a70e9a060447284030842244a0c0c4a1120e409c11d823d20de3c1413d921a819f29045db8a190036441c109869a803715fc2c48a410542060415c8121023215e40d88bb70c9604ec3c881c306da42d450c80cf003506065208bb7143206c40c0829f0d3506061928a41176e06c40c08307082d0f5e28b869a864b0d6c520865f054214d46ac8bb7143206c41eb8f65064a1a6c8d68307227e28b2192c5c712d20c1c19243d794320f5c14f8d9c87af105c18383d6882f25a42e3892687af2494192c5c712a90c8e5208305976e192c7cd429f8dbe46b2109c4ab0b8e2ad41838ac283870a8430787910386031c6c54141956e2acc55c804589060522007c04514820504007829f060a084c8ed87a70ef60c8c50f8925060620e41a28a1c8647476c3d3877b006a204c4ff81ed12490c1614f862b069e40cc8d6830f17490a7e31589fd1cbe40cc14f830f1602171c5d4400f93a6037c01a8661097a441c4f1828d067a204c00789e4853f2fec2e38b1281bf18ac8ed90330f4e037c40185c31521084e1878936830340c4182919882832864363814108a2171c27a417f8b920c92022c213008a3d8c0c0817f12c908560b78c1284270114484850a81bf2a6c2e38ad4808b0114520871501be08cc30e8213042a0a7c4439107141a233c18781cd0d210a7e3159033143e10cc49b421593fa297c85d8d9c84271a1c45285bb07e6218c2d985dd069e42ec2b980b709e212e45ae40df81be08cc38a40df808a290438a80350c3e0a8c8a0862b0426037c33289fd13a627fc46788df039a217206fc62b01bd084e1a78f2b0c560d3c326895f0f4e0c3c3af865d18b5037e10a9032808b01141eb80df05723cf401a890904261a1c191858311020e74238829e81bf3cf401a858301bd0c8e8e6832281bf0f5c02282b902023cf4484810d01f218ac06f86490c56197c3108525082e1a6c50f893713fa10ce4e989ff001e233c187834522e9105e1c2864f192a1e9c25c877b16ba3ec459f43d790c2011206fc64f0f4e22948198a1f13fa274c8de80de82ff05fc1878a1682ff05fc312830f177a38ec5e14045808a3cf4119c583006905865c08377043a035c6d34111a06a403c1008e62808b192415c83d71482044426f8715093e11cc09180450d2a214420b411194820f5c15c864902423cf434384330222222441182328223229410a81610c561684088883c886734a42198a5d8cbe420a520c9090e290f5e15c810d14823cf452e8123008a014c01a80f9073a11c414f862b0c9a1e9c3bd874d07ae47646ce8a1f13fa27fc3cd8b1103da2cfa52ecf3d14ab3b3c01a4a4192123cf251ec47107390cce08f84db0efa0ccc223cfc302ef05dc0be804d088d28e654685c1158d28c6188826c8387070c3c880c903ed282e0438e7a8a2f464448f4215842a35fc28b81cd235d282660083a71839156629a85590af12306116908f0af118ee460893a8037006c6ce863a873312c42c7839907d9097625883c104b9007e00f87f2940b26f41d3899893e72f6c7cd4889911224824f3c9e915b6025454f483b812e395c0ff8e6484db06ec13641c19bfe00ba056c75f226e1b540e08e1e80c7047c26d8063107605f405680c1129b44840bb40ad815a35dc4a649db96d60bec61349d98902244a4bec1ed1e0d25ee670879b197925d63188bf892a72ec43cd8ba6929b0134835483b9f8621822d0c8890c9a1e9c3af890b0b422a7454c8a91152e0e9c4a645a1a11a20ec76142f1a1e200d20e0c2f10b41018e01a811f0382136c59c848900c525065508abd0c622502199c1c106662ce473c82ab1ae1253654a90af152d250655b8abb16ea2ad2321cd9d0c8640ca49bca0505f645b2497c1e5183124a64948a770986295a494c4d1098a32e2473c8e712b9037e06f830305fa2c22431c21d1ad24252088c111039a218a491ca8b15762afc3dc89d69213162401a490185d636ea0fcc1f9035e389247bc345163d23b670b82b303a62972473c47b12b11e5e8708b8f178a284c5e08a4117711976787865d16fd12e62e285c71959058649d8797097207340b048239046237e79581cd118324cc23d892e9113246423d891490c7360442ecfbd11d520f64fe8d7f1b3920ee25f84c915a11e5e0c08e5f0f2d133e72584c5099e2b7225cc18109722a7a41bd0930bf920d66b48609043912e657589e9098a2bac57889e915ca2abc56084b915b520b65aa85c70b82052465b429f853e) (ReplayFast.packedGroup 6 0x26c149859310be0e7c5c445938c0e101c2a789f5039a27722bac9fb13c207b453d455993f2277c0f68a72847b380c11e885e87432efc26583a08a2f0cf482b43d9a34a132c6e243a1897e283a162c2c50cbe476c3d287c50f5a1c4c3d3800500ca00d425e88030d36160c1d086a50bba0f6418784f51c06308432d8aba89eb2ae432d8c18895729cc32d89de87b3476c3d287c5128e380c4a443a1a3b61e9c3a6875f0f5e1cc4002865f00ca13641d0892d23b61ebc39887a70ebe1d343158625126224cc2408eeb191634742a4815913d90e864f58aff15f62bf424082c79dd6322c0ac8d1c858b20fc002c715053e072c0028663119e199401a84ab0c4a476c3d385830741001614f81cb000a0b1412a84bd1fe20f62162c0350b06001425582c523b624443d687130b760a5434384f512861a1c14a91db0f4a1f142dd82c7066a32d227acba7197a149c45f8e60858f1eb4389852717d23982162c29f039612ac00282c722c61664162825487b30a7c0e5868b14f90b1e2a3823309560014163831f053e072c34d88cf07b10b1e14f81cb0cc6233c16344ab800a12ac8b3829f0396170c537825489bf13ac53344b98b062732255c0350b06170c14f81cb119e12745ea8960893b28541878a2688ff160c4ff4005800a1c521d0ca5317ae2ff2163cb470606294a002c29f058e00140e588cf006a160c4ca42c78ec2171449580058e2a11fc31880350b860a7c0e588cf000a193c29487a70ef615541a2849d1be2095450081d30742075c163858319d1127646780350cbe17247e28583031e12f4530825505fa302a23fc035053e160c0e5862b08fe170c00288cf0a522f3a23fc62b0cbe17240c785c3119e193c5da87a7068a1f42239cb290d350a7e239829f028211de183895e88e7003c0a0829f12e506060c08424853f0a7c007916688b718bc8cf4427868a109a228d0fd11e910ce1fb85c508530c1c584429f853e003c20bc969060e255214fc00f053e429a201c53b0d2d0ff6268825487eb284417e8b7c87b332f42658a5287af04348d043d3854245c21e7c3ff0b510eee207907682a34374023861902a10ec6322857487232ce446c43858d4a177445d4363938611ec4d84353805604547da4335917e380a14cc4930a45003e3b0800e84ab180c81942098b8621fc104400f976e003a104c4c9090a2e4c1a08f6109ce13ac1e783b10721052e3258f8e801f00d42c1800e81bf0d142aa400f81be192c01a86dd2206003a06fc14b0c56082448c89d90282037c56791db0f4e0954646894084ab2a443cd8a9281bf050456780df15360bec4a04209a3b61e9c3bd814b0282192c1048f2512fa268a104c14b23b61e9c10482550ef60a645a98c0b194a323214cc1ed15f60c3c5854255a3b61e9c380877b04aa32945a38c8d17f909560f683348413052c0a08c8504120e145a8864305f63022104c141029632148ed87a70e9a0a643218209021a0a2c1a882fb182d08260a58141190a0a6432191db0f5a1c4c15c89db0c3a0a8c1a882fb16fe307c8bb820904aa0e7c3878c1686a32c041878b12853305042b98ed318b5052e36e835109ae0b2c67982990296065c84883fd001a17e47bb43518dba192c007431f9e360c7c7894325a07a1a82191c855060e215a182c4cd0906181213dc13305b508f62ee8b6684770dec77d41818096060211ac23522e62caa117c5c70d35084e29a85cb0b6e17a45c040b9964227dc5ad80b90ecd025e04b883b1c9d0806206873b06ca0d4c8dc411d89b604740be414b89ae21b2048c0911bb6052c69d41c3931611dc4c640ed81da09820d8c4d107a5064621684871f5d05063258f6700d104ee3238101801a1882034c64b00d20a8400d86670c3a3db424e8589006a2402034c01b057224243258141036216240e18f210e2a048c080813b00360ae40e18f21028206c44848715024603ec84a8e7b0bb215fc1fa858911ba01a47b6860f05c101a68ed87a70e9a040438a810d0c960cf41ec81910336222c39d84290f5601a20e1c1410b1206c400d82b9121204342bf85d90c96197c29a85791f721ab419e819b1e7a42541dd88dd07ea08c4329888b09f61e9c3a684290f5640b48288ffd1d0a08046c3414180360ae4484857f0bb205047908715075e35f40e18fe90a7208bc2c4843d087623746f787c10426382c22d8d5884270ae446e843b087a1a541b885fb040a361c7fc41c3830239ea0a0c01b057215e42c481410fe9064622d8fb883030ebc7e780c3044905062bc80530bb2199c0d8875b0e3904ee238873b1bb9033e3a38aa88037006c3258f66803715fc2c4801a80d302dc32987ad0e2618ac6298307181a300c5f386cd1815006e5208bb71432006c067857902763da47b585c10d3601a4641413b8c96033c09d85370c1e186c2bc801b148205040c091b7094a1cec191812300962e341f241818c96033c0a08579003629045db84a1064623746c683891432230c34d81810b822c1c1838b1a83032fbc1838c36828329045db801b1432033c2bc864b0ca61e9c3a6862b0322084c5978b55067e27cc086828b1682170465b40af815e36cc41b40cf838629045db80cf0036192c0c0835106c60c8c09181010e76050425241818c960602109c82d16aa05245a085bf16c5070e5208bb71432033c32580bf067a)) (q (ReplayFast.packedGroup 6 0x254664852704dd011e1c782770a8e160c089804700aa072c27e858d000a3d8c095893b060629dc52b8a65147a38e227ec1cb04ee0e3c2a385830b1a044c669839909fa166435e825489fb151c7b1812a871f174c2c4811306b201341f283ed071e19c46b585fc8733198c27e831a84ef09dc2f585d30732162408945eb98ba17242f5811300a200540dc821d1ad605dc13f87ee8e7334345e181e515d517ae2c4827784ee0004089804d04ee31742f58001022601442c790f50a76148401a83b905863cdc61945eb98ba17242f58399022517ae000827784ee030c6b44277806a19fc0dc8277043a31742f5907e8e3711ec41742f785fa139c0a1867d0f921c6c3af8ef705ed1c8e0e58f9a8e3b189c468471786b639e21e5c6250b8e1dec38386d510720f2c123470f89263692380c9130902246236fcd251a221c5c6e04257809a095c0ef423d8f4e1e943af87c504791b7601a87148d9b23741c446c789b637da274c8dd096201ec15c80c109d10c2600a83088d6f22bc1dc46b389aa09c2350c4b101da01ea13dc19505b1048688a8647054210346ac8121223209ea34bcac9060e2b0211dcacd15de2b944f38b5704751a565248b3b0c870a1c80442d5833e0b5229bc2a10c820b9e08d91150232190c03840e3892e0b9a048cddb01c6024213dc53704f5137e27384de84f7191c4c1827b005d181632386048d230bd4161850484571744667822b03ed0476154811c890f121c7c3468d8a5e229a209c4a90b56104c70744b3867a12ca0dbc1b71f1904ae44090e704de149c095468b836e15d22c9c31b1b0e18945768593153e22243fc8ae48cbb1a1c2c189868c930a8422e839c8c730a843a946318c4a43222c9caed099627a215fc6410b261a0415f45938196031c2c985010f7d164e320859282370a8408d91150c62074c03842b7856e2b7c2608ae6856f12fc779411b8542046c31c82b71f86190e16c8d7305b6034e069813882370a840389115023602d416c46399fd218c616d82d91f1241d2309c46300f5182e488834512251816154863887270e4c71446038c4a133447b45e986821c8c43f444d8eb20dac2214405880a11d422643af9aea0eba228ca6f08a1178e47484c5122d172e26e8ff08407080c8ee88ea8b53192c24284bf1c1226043b98e2c8b43132c25f847b14cd0cce67d8332858b0d2c16244038cbe100a08ec4151db90286050811c8b270a8401180c7220915d63f98d790bf915b632f80210a41156615082b303a644548ef8f988a9315c47a544f5822a1f821a1c343068230ea263c0d301aa17ba25cc61f0af509660458258895739dc624446d8bf63ae2225c0630e29110627d8597210d0e6626e80a30d6d0d3e26e80a30d650cce62684bf189d0b162e684dd07d611b41db818a80c700d432580050d0e018c26b82f11ea234a4315889f21fe19343d3877b058a003c0e58de309550b162e98fb90bc6054625880b280c71a1c01a80050c96054423882c503c6136c08f913d0532110473880630c2e095a162c151083e0c3c4a241518d0e00d4002854702a2454c26d811f227a34a40e5862b0c9a1e9c3d2877b0f8a378c14c82c50b76170c4528cbf196e0a5419a42c583960aac08f84db03c615547778f5d067a185c6fb833285331a1c2e983550fa9054634380350c9600142a38151001e072c1cc85c90b0618ac32687a70f4a1dec3af87c508960d3c14a82c50b860a6431284b90a920cd44ba44b9861e2fda14cc2991941112e2a3854f1a6e1494303897b047a112c3cd8cd88733192c2a3800502a2003c0e58687006a18ac8ed8ee90f4a1f141cc82950baa12e42e18fb7066a32fa25cc5470c9600140a88035001e072c3158ee923b61e9c3bd8d3709710e668ed87a70ef618ac77484c70a8e229469b869b0b060e620a8c687006a13742e9827100ca433c69587cf174613d40a88695093e0e141ca8fc321ea3b7c34690e50fb513d630c82b90b3602ca255c54723c912761db834b0a8239aa23fc4dd03c6047c86f43a186aa41721cccc2d05f62dc21c2c39507c10b168ed87a50f8a18ac4a98943066a1e6c5d74299866a327a149c143191509f617588ec800b001438a40cf89aa0a6204dc4d51f8901e62ed8295070900163b0807923b61e9c3128547006a09f4002809b058a2f5c1878b028137476c3d687130f4e189404d8923140224dc8bb847e800b001403c827d006a174c8ed87a70c56189413a829305fa0e6472e8bd71b42033c1d083f59d9e184a1d0cc8f1d9e336a1ccc5bd23c50a4e8ed87ad0e26026c500830313a624dc8bb8583162909f603c91db0f4e18ac13e8293058a323418789ea858b0c3c1d04293800a00d42e9864b0a8e135413a8583073202ca13eca2913da323c4eb409ba3b61e9c315809b098a200c34d85bd162d026e5878c1b191e033a03cc035000a20fc16291db0f4a1f143d687130b0601e435285dd01360bf413e8e0315760fd432d8c2084fb13d45bd409b8c561274293856d04fa380c2558a0e80f30b14002865f0b9a1a1c03c80350b0620fc33191db0f4a1f143d3875f0e9a1dec325809b06060a4c49985590a4a18742a781cb05723c1c086860a8ab308f42038a1e8527476c002883f058a197c2e6868700f2198c01a858301360c0c498409b8f4a1f143d3875f0ef615642ba8e030bba) (q (ReplayFast.packedGroup 6 0x3d9c01885d10d0a036488d827f0bf9012633380270b1200d42e88685053615fc02485fc817302e42ee85d10d0a17f42c480351bd502e60188685017206740ed823b048e15fc2e881e704f204841154247817206442c381db0afe273c820856920f108ee342857f0b12076c05c8191033a161c4e78031004e13842b6804f06f62a9c2698515086211d483d41db817206440ce89090b0e1a142e8857f139e16242708031004e1edc2b68929047618cc02781db0a2a2a9a0edc9cf0ada0dec29181db09a610c41cb84751b9e1d5c3c8874d1a4508ee34281890afe16240188215118e0bac150864704761184170423b8c8e44d48858f9b1f4a0e2210ac2790455076e3579046833b00c40138e67001906462c48031004e399c006814103b2050401a82c30e2a0bd42ad80cb8936141205cc6850bba17442fe404f809e33fa018c5871ece073c26a80270ba21a1405c857f0cea34ac30b86150c32097c3e18f93006102e626a80270ba21a1433a825f06cd02562e0869a809f14bc3198caf17da16fc2ef878c8093032406585ee804f1a14359809503ba064404a8587002e009c2c4857f017214d42e881410aca3e34024804f06ca3d9c6ee84a104750646013809503b614d42e88565009e098204ac589224616242c38191042a174432f87b706c208b42b181cb0d0a009c2e885fd0bba161c2bf8589017206444bf86350cbe1edc10a803511aa42142a3809523b61e943e28325033a1da42cc419da3b61ec439387ad0e261bec3d4862306d230bc63d82872416091c105819d069241a21b4c4d10b8e1b2a192cdfd1661025663f8b3b149230e404a82871aa61a52116c035028217ac61c42158322076434280270ba217f42ee865f007e162405c897f0b0e05045248bf118fe13441bf41918b0e162405c819120e23f120c8c6851a52009c34285d10bfa134c26b80270b1202e41c48f5f064a0da461a842e82df266468c8904804f08b432f85d10f6e161c2c48035004e005c00a801900d22304029821515460a8428540278bea2e042c480350b0e15fc2e88e950cbe1edc63680b90a6a08b43428d6b028215941988e9b06d2134c6e887c105ea05bc238843b032200a4013828e84270b0c61940b98b1202e429a865f045a126c36e40b98b0e05042c480350a1614d42c480350ba215942c3865f0542191c6ac87a30426182480180b886fb0d7c1aa858e86cf174c2b1857f1d92013437840eb9502056c59a40318ba60fa401880eb08c50cce152908f0f990ade17d86ce83df0bf436741c99d6638041b34091880e08f2013c35b005214e4013842d0e8e188416981c9017e21140a982bd059607bc15b809112090ade16182f51add009e4228153004d05ee203817a848f0df4298856a83e30e0c2b481f10e6d07e626a8d1e836b06d467c418d83f241020b2cfbf0d4101b62e287a70f5a1ec43bd870707961bec3938839048e082c905803902ca01b20b1c4d509ae0a7a019c6c3006503be2d684a881bb166c1ce406d80da0374077412982c60634094401b86660e6411384bd056e2edc34186ef19ca018c00d8c068ddf0ba469a861905651a0e2e98c80856f32042e982b71212301a15bc4bd056e339434182e91a6a3a2c0d942b7856e0e6425e862b191e3fc4625439991160ccc6408b5f07320b8c88a807119a6074c27a43998666222c6408b5f0fc20e646728063180d0e665af8c81066612f43f3800d052a163437783991a991ffe23690548ff3415480c884e86670ccc60a8df486670c1c19946ad8c32183417287bd04f709ec0d94069a11e01a21cbc4751bad097e33685d904be0e5c2b1824d07d90e5e30c86150c1a185c2ec87c306ae0e5c059425f8c2a1ab432f87d30bb2076412f8d3f1e82003201ec03d05911f4e2c387d28fdf1f2c89047e18fa61f6e2c580348fab136c08f8df68cb334a432c86748fa3197c2e787b6863b12fc36b872f1de9046e1718bb71c2a0c72071c2e50c8200d43e8858501c6046a3e8c82100691f0e2b2866b0c411eae285844b15e907ae18f81ea8f2b188c2c491db165e47a23c8ccdd19720cfc649410b8c36187408547539fe639341c68ff88477081411d47478b12128a1ccc01907310e4624a83908e7707640a0472585ca1b7235ec4d71f8918de71790268bdb16fc45545eb860e2fc22ccc9f10d35164e01a82ea8adb326c2ef8c9c83d3099c0ff81e88a7719bc7d444e99f7e13a2233d0ed08cd13f62258645022d104e02a804f084904ae26d8f2d2086104431b4117823e045c22584db0a8e192c5ed8f9b088e192c08f812b08962f6c7cd81cb0542078c08b81d30d8e385c80f833d1e5a11c411486210a4a13f20b0c5f32201045e0b0861b0c2a18743ca81e3022e34f420944fd8e4a194a209c5470e221df20b0c161082605847fb844a88271e542c18399a24602ca1c7c5ed0af9058622585d31ba6136c6d5901f03e6185c86685f322c104ae225856d0c8a14ec72a85e702fe14ec32f90370142434205cc41302c1011e2c4858d19ce09dc023838f039608344c988ff1ef624d2023c277071e072c1068547022601540288583008e3b3c6a5858d08a204ac66983990172171412a85930b8a1894860828712f102e622886250a8e0c7c31d86cb0dae1ea439880b90a1224ea095c4510a8e00147b1893b000a189448283031136) (ReplayFast.packedGroup 6 0x197c11842118a6a1aea084c93f021105360a68c88840b015482241e98b7a45ba01bc0370d3207a20f3cf831791076e1af84d9203e44a20cec2e3064106461aa87730926033c29d903d1bd906262ed90550dfa09820aec043017e0fb2036c7a7050e01b4401412185ca190415080bf0366474c3b541118d3a019203dc497091201144d98493138a207c1ca807b09b6404408f89cb0d8e18944de893b0b8a0c7417d896480f7011424b807b024224ec2e28110824301ec24b8045120a12244d98493138a13ac23887831396170c2de899913a2136445a8ff1073e26f44bc840b033e1c6203dc045092e241424489b302421e0c4e5862500f626f2090c045092e124c53f8905091226cc4e284eb08e224ec1818589139618941d441118b12272a03dd1e112c901261e1829e808b162402284710ca61e9c024848900f623fc4af89ad0ebe2d3c4db407b8222430c03d41118092040e23b897280f701242c4894b061e257a024c049089501e617591528093040c03d88b5073e012402284710ca61e9c3af8489022201e44d890af137501e632987ad0b7a01e48b38ce30241044632987a70ef6080c0888de30b7a072c6718bb7024323c418388ee8223240c49c84cb2161040e03d83550ba6151c1a783e101b30d5426c8489227a047c05a801d0206094a03dc049008a11c432987a70ef6122403d84fd227a18ac0e58de3132e2ccc4e6407b8ca61ebc39887a70ebe1dec14f81cb1bc626c44cb89030c6205744dd4049809201142388653091201ec45a839f01b22564183896c81b31e9c3af90af0173256c183896e80f701242e4804508e2194c03d84fd082e136c3d3877b0b8644f43d0811f03963bbc2a98d370c3608f44dc40af839644f203dc7a722ce18c420b40498b92197c02284710ca61e943e287a70d0e0864315804900f60a5419a8e0912b6263c85488fa80f7151c18f8203214a18c447a40498d0e42b2022c4930092197c02284d900ca25c4027c30712b901162388493091226ac28487a70ef616244df89910b8601144b88b9511fa13f489e8d83138101164c885c3008a018a024c493009216244df4049892601242c189c08093124c4e18489135618bc238864d0f4e1dec6f181cb1016152c89b88ab073e22d489e829e808b26444ae8bd5218623f2018d0d909620e72013c685009216242c380b9006217443428159004e15fc06c81410b1204442ad8045009e24240ec80af03ba1c546f880490e523da40918d9d06da08d424d830706f23524514404f806a076451d40458242056401880d90282158c088857f009e162401385d10d0a00d40ec80af14320624022879500f602246d6815a83131984316407b8d0a009c01885890afe044406c81410ab6056401a8715054217440ec80af03aa0774024804500f61ca42bd812302a6352203dc031004e03642c48035028207640ac812114321e54022862300f618ac32981890f4e36041bd8eab0b822cfa090c0490241062606c857f006240cc2df8bfd060e31120acc5871ecd011606c81110afe161c0188f67008a292c530815914b501162c38f67006203642bf85890092011439587af23b5011602288f5067e290c5238159874e3f2a022c18902b2293c0228a3e8313291c0228a7282b316fc29785df02b2290c2418305222e1e9c89b859f05da288206cc1110afe161c2c480490062009c4e78f6703122a1c52b8a4914ca29dc06c833f0bda1e3c3a78158831306242c3857f022216240188027006a27444bc8301139e269c2df871d0e420c1c50485ec8313161c018899882b30524090c471077901ee02483bd0b12161c08884a100f6191c36e407b8222161c2c484a100f6012423784150c361ac4018804f0cf217443428883024215fc2e8803505720ad438f81d50aea0b82090c7a3024607742b2407b8222161c2c4804900621744342815900f6048444187f5055e36d203dc1590222161c2c484a108e2013c33c80490062009c2e8868508ba14e42ad8141110600d40c0899900f626f20acc1110b0e1624250804f0cf217443db84ad02b205d601a8f9a82b319e42b1855b08ba04847f38f431f56211c0ac88f282430b3c2c941118092134c16540d9950e29dc1d38a56819728144e840b98a3e41c41de407b96e60c6c4c489a7067e05d2027c589004e1744342857f118e184a024c031004e399c34280d9001a012428a8dd08093032c013857f098e174434285fd0b0e032c2bf8027098e01ec2c48049017200c427086850322273c2918111009d032e03d857f0b12161c02480b909c200c401385d10d0a0f7c0658191139e013c090811189a63094088837b213d048606c86850062009c733800d1ba104464e78c9d18fe1a3464940d9804e242403d85d10d0a1a442bf80cb098e17f2065c3df0bf901ee484807b004e012406c80310172161c27c84f70afe3d9c272819102421aac0658929004e1a140c480310c12381c272858716e63d9c18d89cf042a138434b8111042218cc75d40cb8ab6032c28541218b12231a03dc5d1004e15fc2c4857700f61a142e885fd0062009c733857f09ee17bc140800d0b0e162409081410d2e08b404b851502c1025e10280970c6e396c1c687e8824313dc0188027009213e42ad8e67001a032c38a40d989ee13e401385d10f0e03642bf857681b3161c27b84f90f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x3cec8b340b780f612aa048c58112c101b626988b114f10186030895912ca01b4013895d001e37e44b185dd06ee0e7c11a895a80db01844b2806d12ba239c4b28ed312b501b64af80910f4e1dec0368963016e2494718809a816f259404887a70ef6378c0e581630d0a1e943e2875f00c225642ea867512b613c46618db112c225542c1815d016501b6342895f00da197c2e480b70c8a042c0bf40b78b92197c342895f01221e9c3bd8961016e2494085c06112b2259433a90bd09a6255422d8956816f07b404d406d88962592030c0b701221e9c030895500da257c4b28623004e00044ae88ef20021cec49240b780da16244af4091a3b62592030c06d12be25940308963001e009c4ae406180da257c29a865f00c2255c2eb89650fda1cec0a081d50936026c10f81dd005e24f4199821723b625840db895b03ca0244820895d20da0baa030c06d12be175c4b287ed06be121c20684d90ee605344ae8653001e1e944b187c50a6a15e46c7895b1c0617745c080610372076a036c96523b61e9c3bd80b708960a840368d5f020a10343be895d067a072c007855112c6149432f88e480db259408580b723b61e9c89b877b0c5601b4492811703d2258a08bc65f021602dc036892512ae25948ed87a70ebe1d344ad84c102f600fc20f406d92ae2594085844b016e137404d91db0f4e1d343bd8e31039a3cd44b1806d04e225443448bdb12b6107c827410b816e026c4b291db0f4e1dec4aa811702162494799883903320d1465d8956822f25948ed87a70ef618ac4b18de31d1e35840e5919712ad042e05b896523b61e9c225865f12aa0a840848957023e136c70b8cbb04223562084c5c30ef613341a283d712ed02de4b291db0f4e1dec3f688ef000a0a8405b8955053e170c38181cb124a378c69b81d303ae258c1e38960816f259400287ed016e080c8b3803505c61dcc2ac40b791de25948ed87af0e621e9c3af874d016e255c6d085bd12c6197c7dc895d083e42cc4ad40b792ca0014477862b016e40cc262895a816f103432382a10fda16f42e28963124a197c70b8d5914ba046409981090215003e1328d17016e003c1678116801f003c2de873b12be476c3d287c5060e25cc01a89b70b06139c66189c684cb003c2de859104ca0abc3e9895f060e0bb2157cd17016e003c2de8159126909962df85bd23221cec4c9400f9a2e44dc3bd862b055e378c0e5830504ca45bc0078d17055e1dec18282651bc6072c3bf85290a9a0cf4283831b0faa006a18dcd17226e0abc3bd862b060a09948b78de3039614a42a6833d0c461b54835831b0022255c17c896a8637255417c896884cb0abc68b877b1bc6072c2258623176e09948b386d484cb132c13243059a2e1dec1578de30396112c05b8925176e0c1c49342af9a2e02dc32582af126a3d9c68b80b7055e24d431185070c021b544848a18855f0abc68b875f0c461cec4c984c90daa257c4db83a705de0e92157cd170c46141c39d82af11fe43845eb895e855f1cec4af85910e76345c31182af0daa0be4176c973052a1fe435242af8e76141c00d830708fe00d44b94265897e23ea05bc6230b82099417d86d5097e089c1578507044e02da132c6230f72089c28380b711dd045e49889251a2e12fc2838265022e319a132c4bf1acd045e32586230a0e11c4242863b03321dcc8c88bd7221e23aa05bc5c104ca188c3bd80b712b612fc36a82ff12a200d404d8e3121e61c5c20f8d66816f1704325862305f60c3c36a801b0b5212fc05b89470bbe26e47b38645022e26da132c62b09ce24c44ad85c105f639144ce830f128e0c1c8618264859f139c3118d17055f23ec3dc89308537074c13042799352131447c406d85fe01b20ccc03512cd026e167809b0536197c13c409b85da0b3c490809b0332246c22582af04f70a8403e82e304f62eda176c09b0c1a09e403e82ae84f30b3c490809b04f2066448d8911053617243db89190c62345a14dc199123624442e189210c56026c48f85290b7235840e5833d20d6182a04dc2ed0b020a6c267891311d209e40cc891b1242476c34d87a70b8616f43af8911123e026c48589190526245a176c29b099e244c13c819912362474167892123b61a6c3d286030b7617142de87c51222241c48f865f1f72246438082ed0d0e0a5419a891685db476c3d787310a250b3e2c682ce85370a6c167c035055f2e0c486429b85361634490429b8536178c13c81991236192c00282e323b61a6c3d785c30e6224443b98ecf122a222448c8d870d810a6e2c689210bc601ec0cc891b000a0a848ed87a70c5609e40cc891b0fba40cc40185c3120e24441dd88ec84f3066448d866304f20abc489807b053624848ed87a70ef60b1447482fd12150b1689e915320ba047c1558f56855f106433286630332246c14d89210c560abc488860b08b61e6c48a847123b61e9c3bd91a1021a0f4c4bb42af855e241c17d890a855f0a6c49081991236112c8ed87a7226e1dec31582790cc61f7448582f905fa243447482e322de062c162891e8537163413cc03504f106660138587053606642c4890e8537248432987af0e6224642c48001006a361c68e8916850318bc32688cb0f5d09e648682f91215091e1728536847710340dd84ae846b18bc38d4231899a109a116c02306a508ae2de8692842b) (ReplayFast.packedGroup 6 0x21c2ed84d9054236ac850408780b6103415080431a82191c00a813b06d6021c0448444810f0a8402d80150c8e021c044c2b105b1021e00f80430542136c25e840d1a8204ec1b58ddf00b635642928015039600d4891808701e6428404480f502b620ac183882681eb26145228a1b04dd03ce32380bb82660b82043c087110a1164876872880b7010c15085711ab1010e00a801f081a19b47df81b300b6010c158844480b70054206866d1f7e06cc1588df30889010e30a8647018a04bc0d9838f05a2333200ac0431976010c02d84890ee60a8400f840d017610fc6ea834d0452356407980150a7e282a079c01f0ee604ec1508647081a35642ea82168177010c02d8773003e191c20686730cda060202dc4890ee604ec150801f0c8e103476582031a96443479686730cda0d740f8919d2142085a021c2a1057217541508e170542010c6ac805b233a04ec0768c790a7e163a02dc2a10086356409d80ed0a7a163a021c0f30086076400f82bd08920fec33b82850082016c0ff802d064e10948e382cd017604b407a86c50d1e06a40d584ff243a14720ffc1ff0c8e34020ffd0e500190766323840d087611aa00ac40d002a468a079d19d027603b4150801f0c8e103409980f30876014c0ec831123460df41b541d9801a0cc45c6418184220602079c15d01e5041e80d81071ca103ce1508e17216a04cc8ce813b01da0a843238043006a01c42c782d101e6428416484ff07f6361c0ff857d0bea179209dc2a115460a8409d8d590bb207648ce87508277003412f85d9003e076443340ed8542007c20680ed043e0d7c10086151bde04ea100c21f0bb203b424582a11ab215748ce8200843f087c1508ec10916191c35682e50f7a0afc11d421f81da122c150801f0c8e1034339866d09b2136c21e8d590622085c15385850826113210bc54504da084600b83ae81db122c6fd8671222101de2d98ea50b6d010e02180ed00ed080e1a68d4a803f173c32f8647081a0a8470b88e50676150c2a08217012608441018133023a1024170865f1afa007c2da42178cbe103447285410a860a8419d8e170b9e046463c90e9017a031c064919d1b0a0ac480687c684231ca420682a11c2e173c3238a5d0116064c2fa808c8407381452e41f18266105400a811d0c8e24fc23740158266191c5f183950056005408c8774802b0054891841502660aa4015864703e2281c30281b31b3636f20f8c1330c8e2f8c1728027033506560ca81b283bb11743e341db80c63c920eace9f089e3bf20e1cfb10c0e08c207cc563115101a625886f504c100c601884710c9601a407c81c303aa3cac59c873b230e18ec2e08af283ab009c07c80692362053a0e1c1c300d103e603480f903870d8c8ae814f9d9e066207cc5bd00d211c407c8e0b029e476c3d3877b0589053e07c85bd00621a6c8c382fd11cd03e60348f7108e23b3c6c6819906824612034c0311ede464c85d85bd0d363dbc8c990bb0a5216f4225864b0b72072c5db8f7505f2457a018c0f903aa053c261803108e201a44cb898d0c5e070c6b041d5806211c40ea806903b636dc59c883283b700c423880691672053c261899283870cf482e414f829e11c4034862b0c9e1e9c3bd87a5006212f431189bb0456378c14e8784829f00c4034918f136d00c67b984c30386053c0ea84710c9642ec6ee85d706ae00c20a7cf6f029e10747b8414f81f23cfc7b940f983aa11c46c6406983aa11c4034864b1b1a03e2034c06903aa11c413c862f0c9e1e9c3bd814f1206378c0e58d8d053d053e262847d1d9e2602034c471029e076c0ee8a6714d6130c0348a4c83bb076c26884c5195601a467841db894e29620a7c1d508e211f40a784c51ee6076c0348ecf1309076e26284d1131d053e47d814f098623d447f806987761cfc711841100d107560ea8e0b03b611c400d89b509860e844c841db8c9612fc71641d59c6e1684534847d19221aa468285df0b06469a0dec27303e106de1cd88dd0f75067e2068ffe82ff271c47f826b129505ee4758927033e24ca0b1cff307e23fd20aec1e30fa9045e17f85c50e0e34cc40040e18b2a0384710410b82161604030410b80c225840ae811711de042c0b1817f12bd058e0bd863312b618940b184710122257403084e71b861b9c0cf85c512a208e4492411792c2045c4aa815d0ba6018433f86330122257426e895b09ce19f43e4817f12be1674694896282ff161c030417b812205ec4ae415d812225740ae817b897e256a0aec15d0eee1c9c3b7877b00c225842ee85df12c6161c4af865f022e25542e9867f012225742fe8283013607b44928eb90d4a23bc085831912a105760ae816308e20244286895c822f2584048895d00c2045c0cc858712be17a44ac816300c2122c4ab809112ba12440cc8e1312b5058e0308f3b00c22544185911312790576048895d09ce256a08bc58d00c102460308681022e25440489111061624f2048c11712a20244030868122ce135c8b590ab12c6199424a8499091e255c0cc917912b21c9420281b320a6257a08bcf3b00c10246030858d03320184013895f022e25541a080910b92258c74384cd09a2255c1c888ee812325541a0815d00c23e5c47784d1037a02420aec65f12c6256c2618e86822f018426a81170cd6057439281b2822f174c0fc80608217)) (q (ReplayFast.packedGroup 6 0x1ac89880bd01ca03a40ea80d905be031c3b6850c81d3039403f867b1dfe114c750406b8052028c040807f1d6a19ec75b40298146020403f8029032e3ac2014c0a300d6438c042807f1ab63abc8908d5506ea00a4310850100fe02140418edb01ae1004802881509e607dc76840e591260c1c43b40a381460b3433f90250036029c06c80c70e960394459889510f2231417c86270da2170c2c388d681cb19fc072887311220c3c203879d10d1039618387ea81b3013c44b40a38cfe028a063c0c7019322541838878818f1d740408085074902f6898863f0d6211bc35b80d50131028e0b890ab0145028626b80a101ca028e0518d2681633b5478585691df9028e042807f01060b340518d5100a2356a051c2cd01a2029c1078225001a035c6b240a18d02021404180a1059a47246f09029110502860198f970b1a174c05084d70e4a0aec15a82a502ed028605080a3023e135c0e440a3823e3e5c2dd84d7014245e47a280a302da02c404d80c70bf202f2063c7f1050e1f7a05ec07f1dc638741c58ee4816301fc041888d10b6243c45188a105fe0a1c121871c8147135c0bc80a11f2e1c9404080830146093c7d140a3810202147d640a18d02126442c409d90e60c2c43240518fae1fba022c379059900ce79d881c801302742c7911500a20a840118c77014202744e780331d9e002402280b50146157c6b1828e808b3b3c63b860d0c2202c43388045087d02c61b8843909f6165c2208fed21f231aa019c387222a31dc050860d0c2202744e782a1057a10f421d834d06aa02c4343865d0f323fc474583712082046c01890891cde416477885f9048a00ca058d1b50146205c47640a380922652050c2a105cd008e011802b11da3f0a04ec5370cfe4444320858d036e06cc7ee82a100e2445402880b10c36027438880a121b6137469340a18cfe44442c681b7036602c42929115021a3f7423880a3014102c615081dc814719fc888858d036e3f740908846814316344568c8710de31ea049c411081e010c050802e80f30014031864b00f1022604980a300c6430c05880a300c6476c3d380890b8a089c2a38623053e072c46782e3054233548ea89ff14a62da453d40b18146018c15e862b012602242e282270a8e02c45db803505c6334c15081cb19aa077c1c38773119e43148ea9041034e461c5368a7b0c0e14ac6fc84eb037a1cb2058c0a300c6430c04940a381261714113864b016202f48ed87a70ef6031c26d8547023e3e6c0e5817d0aaa028c19e905d01b24262063c0930162136c11385470c96047c2238f9a817b02c404982270c960bac82440b18b8a18ac1138a19206636fc1838a228127024c03182270a8e2edc5ed82e30396335408682a10162006c2e2862b23b61a6c86288cf0f4e0bec303874d0caa108c8ea8c0a8163089c2a3844b0c8e43bc049c09305fe462404982fb05fe2ac405880930ca61e9c3bd822703da160c5ef40b18036171432580b1217230c2058c01b0b8a194c3d3877b191a024c17f80b1039a1b9441c887b0a4a181c5e887a7003617144388343133e315462685cd047902c648788711589024e315801b0b8a40ca044c5c501120734181869b02ae0f62044c157000a0c0c2e282270a8e095404484cb0542024c1718cd5000a233c8ea91a68113001418185c504aa2edc04440938606171412a8089a3b61e9c3d8872707b236fc08b920a809301240e580890b86024c058830307f902c604980490396022405889e1146a0bfc14391db07961e9a058c0490396170c2648a1904a9024e04485c3012627ec31584c9143240ca049c5c30092072c26882550602249a044c089164e0c1c58940898b8e0f0c043cd7f08e5007e00f803500af005438a403ba28a007c6e8803a803f021c1ad8489002a103465d801f0046031c09b80e9103e0014408401f8b06015c0e98087069a31e476586710f3e10348a6835b003e0054044826d0c7e1784175408980ae00540e98087069a31e43cf8f590d4a122479d8089041a015c0e98087069a31e465d8773081a4504228914d03960d6c19e80150bba16ac86986290126018c32787a50f8a02c4896895c8163193c3d287c50cfa0c3c62d84e71781024e0498d0f1506342417b8c2a8127273c29385510ef21bcc35c873903ce024c05881e505ee27a2058c2f7142d024e560865b1709022602b81d3010e0d3463c879f081a45041ae802f002a02243b082ea81133b2c339834d0ee601dc24487710f7e04c463791c10b69015e043835d069a005402b8b91002a015c65d808706ba0d343b98c790112173c3ad4057817a032412c919d0f9e015a044ccbb09121dcc00a840d0112024c7e780c1027a02c417580e98c7e11aa058c015102636cc3524093811200544308489081a0b0431f815505d5021e2448015216a352c043839d0dea33d423340878b1a005404382eb011312241e982b2810f0a541468673192e1dcc244826101d20e72021c02d0b9e150c10d8076803f122400a860d081a186430a819f21a5005600f801500861dcc043834d0162005400f82a10276010c0438647081a06ec2448a3102d204cc02a834d21d23e2c09a8d590a02024c15886470ae20b62043c4890c8e103485a846521da1bd41ce405b8d0e4092021c13b008603b42c74043802a075c15086470086016c05d40438086) (q (ReplayFast.packedGroup 6 0x23742b08055855a050405a4025806a128c25281051f7e15842ad80b48047001c4238fbf00e1002e013858e800f002c2bf800b0c8a02fc00382a1004600940d987bb1fca10d42a4862080a7280c4f48a2b15061c345434025800e002c01182e50542191416880550622025c0298024812f00d42e98da31f35014e15080070016008c3be864505a20154172809d017e00d434285fb1f36066c02980971b0d027615c843d0ce900963ba82b88047191401182d1004a015630a838f1be5009601182e50562015432282a1062203e436f80a1004a13647dc85f307f2077c04e909c8047015432280bf054206cc18880f90762008c1fc8025005d027600a84a2801700d4005809d0ac6161c013800102820ab402940a180aa06d2005c00b013b163c172867f02421ad429b400781420b940588007013a163a029c0bf03361d4a003c007016202f408a82a10efa014c32280b70afe3f9205bc2a10c2e02dc73940bd817a15fc23c40bd80a619141508119086a0b8405bc645054207cc2b88749020102d6156817b0112206a003c0070163028417280b10c8a057a058c0550542158c05883090ed6081400640b18ac6028402a82b105ca02fc1508025016a00540e9808101622e2c1988d11089a051c25140b580aa0a8405a82e0816302842b1802505620a840e980b11a2200346a140b18542020417280150eb2128c0068fb8804b01540128d2503be13642ed8daa81430a84050864505b5028615082db0c82057c75f409d8282014204cc29f00a102166f18d0b16c607b45744083a28a3c72040ce17203d01ae17485810319014603580510466273a028c051176e06844a740519212272c04089990b86189408581cb1a6e1bfc02889a7099a020c15b893a810724244e580811332170c0e58d370dfe01444d387790eba042c0418085138a26f41778c8a810b042c04182fd120a24244e580811332170c0e58d370ef21bdc7bc89d1019622aa041c909139602044cc85c3039634dc37f8051134e133439a8fd480a302044cc89091396170c312810b00a2241426881ee8103042c34385d301021374695827b061e253a040c03501021dcc0d0894f176e00d415082e30c8e197416e4081937a042c48281430d0e195c187894f05c62edc5ed8e8b01fa346c7d98fb909f501fe0538fb908be41f2028c11f00a201fc01a806a80a33d9c4e5811f1332170c0288199006a0d047cd81cb01023d6c873408180a200d421b4051903e3d9c26d913d00f600cc67b827700a23f0c87a830d0b9201da03fc07b1b4900ce89e9153055600ca028c9cb013624ec0e689990c4a014403f89050c8629544bc407f85e201ae051897880a324ec02882fb021501464e2809b133213244e589d10a5216f431286cf0dfe1c2c02889a700d624ec0e68f330d7e262419e807b20ba032c0b783d080d7272c4e8899900a2269c2de8625138a1324368875d003e26cc2758db1137901464e284c90b7a189475e40339c2e1df40e980b6805300a43258061060e00ca022c33d02b900ce01991db005100ce3f889090f4e1d7c0148033176e0142019c02900660114028c06310d60c3c43e4045810201fc04182e317b6046c76b91c71f4500ce0148081010a3fc4022887d10f2018c1d28cd305c62f6c019895c808b00a401d8063061e21aa01dc687033900ce040808309ae03f41ee81131f4500a601987f1007600a43ef403b80760c2c3f2403b8076072c3de881c807720743208051060201fc04182e50542161c2c08815007617142938e8d0a9d00ee03f8083109a0a1c11f87090df22fac103402981422024013806b00a200ec46b8033112a0c042e7881d0d0200a402290ab03f2134c459809d118900ee035881d0d02014405880bd0076203c180809d2156134c3fe403b80660204042807f113200ec2e186c9068a02643b140bd898a207434080330102021403f841b0ec61c2c85584d3014622645ac88908163173c40e8029008a07e43fb406b903a1a040288081010a020c03587930e5e02f401380b1098a1b2420d84b709c200ec180832b097616fc0e788b8807720743408029008a00cc448803b112502c601980c880d7207434080b100d602f6040808511b61314364841b096e233428c88d280d70214041806a8163207404280830e5e009c058806b8b4a01aa058c029008a00cc44e88db11c60c0426286250dae170c7dc88bc8077134c01d40a180a200cc3f8803302ce031c36c409d810a01fc2e183450e3a026638581b080a300a40198825060e20a2014c81d0066028404c82e5013200a4040808500fe3bb40288fac81330264183809c8133026443940a3860e042a04cc30f10d101460b68e4280530264014816d0162390c0514029805202c402880a281630c2c92140a390d20c1c432405180fe020c1728ed68053026402885af005219fc1f9821d005a084c7c840998052026407780290132028c110822301ae1ed2051c0990b5e169c014808100fe3ac433f85fd07e6486a04cc08101063e9a035c581102900a60518029010a01fc78040298052028c035807f01063544759808300fe344c8988e991dc2354405e8ed908a60392035c029014601fc2ff80990c7e190431e881503fa01ac058913101d102662ff80d900d6355404c80510cbe3b3206cc5ff0f96197c06c865f1d65036601480a300fe) (ReplayFast.packedGroup 6 0x5c10e80d30191005e3088017037e02a40608092804b0d5426c85cd07c60fac29983b70962000415e877308320f0c1c3804b012a23240e884031afa047c6b18dd9006a34b402c8c790232069c0dc88c1176e02d47208029007200947248fd31fc200dc7e440399f8e391c7ef80371fa100961948039004a05147ca40398072010471f40958b9a14cc025835509b20f8c1f583b7010a1dcc308901f037206fc89e8d63012700d417040858c3e260c025801c80d736dc0714035a0ea04e420884448067186c25c40118ca20002003c687052a175419a8001817200d42c680850e2a01443158011000e0004647809a80030044003805100d600cc04a8093004e000438b801a806701ac7b38c16800f02bc008805123b61e9c89b877b0c5601ac39d8007136e07a44028033131e3a3c4ce40af961e02141838b228023021400880af0a062c8a057c05100d603a47b380930b92197c05740e9810a03e463240af8f6e0222049c0850201004604280f1020201ac0088093014e157c00340938022014403584fd09b6476c3d3877b01263f1465b8d0b10fe053a049c0e900d6004402891db0f4e1dec0f180af01e6024c07cc307183502be028806b09fa32c468185c310fe233c057819881e703cc1838bf681e701ac26d91db0f5e1cc43d687050f4e1ccc3bd85c3041206648a98eef227903a6008805100d613f40428c63187e0114424401180d60044756803f01e203a460b85d500d601448ed87a70e9a1dec042895d180a0f843c4833d0c0e1ba42a8810d0e4503a600880f1182e014400882a123b61e9c5fb81091809004607883070baa01ac02891db0f4e1dec0428c6118ca25ac32f803f18be004461f84dd014e11b43c48ec9194e4152042c0f301f20144031856723b61e9c3bd854700d62edc0e588cf21d602142e580e881f30144079806301f203f65db82e3006a197431c40f980d60144079806305c61ecc86184fb093e3dcc84382330b2d03ce4db815900d503c639d805081cb172432f8f9d0af6086c14d83db0ec901ae035858d01c901ae035805081cb00d400386a680d70394003858901ca476c3d3800701f203cc03580fd020224c4044880301c603c42674101982e0c1c63040fd81ca0a8400380f901e60b8c5db8687075a157c6cc40e5800a039407ac58901ad03c633080f901e618ac00291db000e1e9c0788089191e038c75480f5060e20fc1b940f981fa0a7c0e5810108a2009c72f88cf00a6160c07c410181fa01ac34d40fd81ae03cc2c480e881f344ac53940f580d629d46d08cda81e71cec079800501c903ce079864b060e0182079d0eb12dd03c61fa860081c70644387406b81e63a0c07a82fd15722f640788c1d01c601ac2c0892f16f503c607a82fd01e6305c7418bd901e243ac00240f581e23a0c07986650cc620c45198a7101ea29dc315800523b60a845ed8bb719a61e9c08681cb03a61dec86288cf1bc614945398a75078e191432f8a670c4232540408a5a81eb277c07980e300d6160450781e514e503ce74180f10e7603cc17e8a330fb629da079cbd90fb63072078c0f113f20bf458740f185f60c0c510409585f60252077d0eb23e616f44af85bd21d603b6183897281d71b4c52840e98ae62d842e28b4081cf1a942ee89bf0d52139c072cbc1061e305a070cf250112319a06cc0a70cbe0e1463e40d7806a001c38a40cd88f60a02065c40709ce12cc0a440c9865e094a063ce8918e502fe49a85c1139102f64b584c1164502de4b58f53066e1082058c4d7215502ae26286d481431b8428740838106397a04fc4df1d45027614b809e8133446c6d4801701560a6a04bc27f10a6367a03ac58d000d014e003844a80532b0455e80891515009601490fa804700a48b4400b805244ba003c1990046002c1588097004a0b947dc809900460b940508007004a002c15880270b1e025c7dc8107013a11c415080350b7617c42ea85f907f2351c029829f20d6128476386e30a22367411b832280a7008c1728050801700a400380a1012e008c058809d004a02dc1c9800b05ca0a8415e8fb90d0a063c33a84a10a2a379c2b0818700a601d42fa856f0bce39646a3878b08ba099c073828907ce2752029c025013a02dc04b802301621a1433a851505ca063c250872900160a8476384bd0f6e3ee401380a1000e17f41fc91f900a6075c01780cd02b61f62029d1f9050611c401a82c305ea0ee48a7908b01d6056c3758052816f002c01180b10142025c0128507000e0af43378673004e17c42fc83f90726351c12b80e1016e0b444ea80f10ac20c5c09340b78162001c01280a10016009c04b86730cde008c17285f107f2095c2fc8d4701c217547e1809d016e0af42be8e590c363cbc25084490a3e0e4c28392290ac227540c1874502523882005c023004a0b9400540b78c22191c79784a08163008c17281748143008c172803522fd027601182e5006a45fc003838881331edc04c409783ea02ca012c02305ca001c01a80250c2e19b404b84a3094a041400a84450562237402a82c8812f001c01182e5004a19b40a68e0c804b001c01280971f7e0e2204bc025000e025c2748388812f008c17280971912009400380351ff20ab402a829f0bb605941c44097804a001c36691c2804b008c1728007054200d425184a5020a00546ac80250572)))) (q (q (ReplayFast.packedGroup 6 0x22632580590082035c00b844b00c6012c01a807b014a00bc258854700da203416480170b0643dc24f839c810b005c872839d0e52127a03dc0590082035c00b844b00c6012c01a85db0a8e109403290d9003601b45f080ef0d3501b6875804080cb01040eb81cb23b61e9c3a6877b067a01742a885550062181c33084211349012e1508fa1014e019402587fe80cb029c26e81d30349018e02091db0f4e1dec2ed919d0396378c40c40218bb638541268ec90a760f9433685fd10a60084179405980c6016406b80410cbe3ee400b864b093e019406b80170082197c7dc864b093e112c15085db0572027406e40658b0601942ed806d049a14ec1f280970bf901b612e839c80cb0f041ce406381ae01648df804107c2005c22582a10c8e160c03183b5006a0194148878703ee04d41704065802e127401a85590c8e197c7dc82a100ca075c1588033005e04cc08e840908dd019632f82b903120eac2d780fe80c7010406b844b00b246fc2c1864707c2005c15085db07c60f940528063052247e412590950eca07dc05d40638ce2160c323865f1f72176c07285fd0c36150c18687f302660cb4237405981ae010432f8fb9002e112c19e805901fa00040318065083e0c1c8c44065a3b61e9c3a6814912d60c1c43a406386960d6400b805d09ba029c32f90d702fa062c15886e30bee40da02ec1f10246070202cc0d70cbe3ee400b84ef01ae0cf48ed87a70e9a00040a48059073e197c7dc80170f4a1f1402e85dd1bd1017606b80410a42112c1ac833d0542476c3d3877b0bb616c42da861b0a4a183c0458d7d14ba15440e582b901f60b8202cc65f1f72035c00b899f0002476c3d3875f215e266a020c04100a71a1c0ce80628093172441f80768083151c020806d23b6141c3d780890e62035c024805313da2c1458480171616120416a4053808201b4283808900a60c1c4f74053808201b428380d723b61e9c3af83070126005c4b5829300010106020805900a6345c02e862300ca402c05e86d480cb010402c80531a2e01743118065003601ea032c04100b2345c02e8623010a1b5418391aa80830164029844b23b61eb437d8d170e0e1dec02e808909ae035c150806500823d3c0558e31039a07b4143884b040e0f2c04781e105963d34663851b1e4639ca055c30708a9019604485c51f720004032880b1072017c570406581120cf40a8907c80b301bc0328059000101962a3808d011101662a38053114a476c3d4805d0c4601943f184290081014e35e80530a8e112c68b805d054202ac04480590c6224aa055c4db0efa025608f844680a71af404485c91a2e1d7c3a68053002e02540558307164902ae2a3809501c202a60008307019625aa04ac08912ba2c2c24080cb0001024e02e8089164a476c58e86310f4d01062a384d70d0a035c694871523b60a843d3877b008225ac0848ac3163a38c4623408d81ae01060f18040810b16f42e2854709ae3f1404a8b4880db021402e80d7011a005c03680930b8610ca049d1db0f4e188c055800080db035c04680170a8e01b42e180ea80db188c02e91db0f52023406b8017012601b41838a1c81270fdc0368a2e811b01742a380010126131404680a916921a6a054c4c523b61e9c02e86231e9e02ac2de8095860e2c5a049d1db0f4e0174049809510060c1c4f64095860e3aa2049c373100627ba046c65f00020174262808d0d363ee41fb408d800213148ed87a700ba3d3c34d85c30cbe0c1c7dc8b08810b02240278b2480f7210c49c4071863e1b52037c01701ad01b63fd800080d7160c06b406589da1fec5a1405f89821a6a02ec64b00c245ac8a440598542267c0848b4280ab192412988e48027035c249801700da004c0f181df053d01362e180de8083124c020403d800a3c22011c04f18d1002e011866b052a098425880230cd60a5412d921d044e0c4c2f284ff00ba099c8d9803d22ca46ec131800a809719b4335865f084a03440bc402380460f041ea402383660c4c00680230cda09443c040238cf2017c32f82270bca09a48b2804b1aca399c1f780f70045012e33680a70f01010608f905d1cd23cb40958185229a426a01bcc8b000100d60e9909480530e241ce8198804b13ec01288e112b90096470830712e1005e2c685890abe12c43b9804b09f6005c014844b008213640128035022100a60258041002e13643b984fb0d3e00a42af803700c9012e025866f019d012e26c835507d6074430f861709260eec020801704ea09f407140418e2e047c00b82990f5500e671590b6806b00d434f403789621a7201ac44b100d00a617582ad1fd9009679c8796802f005c2ed853309620d5403d839c803b198c875816a802f136400b801d0abe22d46a28589018a03540128029227a37b2014c4d9002e157c45a8589003a351406280d5004a0d5483040259f860134054811f12990076683855f081e0c9c00e8025002e01ac15e835508320f0c1c3858921ea160c038811f05c601546ec8ded0592030c06d81fb1f9a390401c8041068e1bb4351806f1c9900962c587730b0a091a00ec4b10abd005e00b83550b9a14cc014801d0096009408c808c8053005c30d8d57004b136432f8160802f0d5426c85cd07d600942228411002e0d3c70881b92279005e26c8355088a10442e683e307d614cc1db80850ee6) (ReplayFast.packedGroup 6 0x35fc34d8a25126a00143118e9111fd004e002806b000e026c325801305d620fc14f8fc3035e22dc158815302fd004e003865f1f72035c0098ecf1b31004e14f90f50136007406b80070c3a0a8c00980470091007614f81cb000a188c79c803d16022ea43218a128033001404340119a3a008a006cfa103ae0a7a003c0f501ae0064008800d000e001400b88a51cbe1a6a00cc00d000e00144fe4011801a001c00289fd000e00440028f1d0d3500460068018801f2f6c086801080130024000400d800a27242ea800d000e003c14a80d7207e160c2bb809900d2051a007c00d01220014076400d801e00144df4007800a476c3d391370002007c614800717f60e9c2f680d70b06309a003c01f000e000400e807f23b61ea40028623179600343fd805f17f601bc604401d8076007200fc01d0076001c00f803f000a00048ed87a70c46035c06c808d19ae008436a82f912d631cc62180ad0bbe31c2010c005060e031a00fc00500022f2c00f8021060e2d22010c0d7002e017c183896a803f476c3d480050c46229404687fb00be328a00ec001000a1c5400386dd1ea2476c3d3875f0e9a227c270803105e2135c25a8bb3061e3022003c01d000e43ac00281028017078c0ae84db023e0e5484e40078e2a002c0ed8715000a194c3d287c5000e316a00ec0d7003a136c89e811f002e111a00ec01923b61e9c0028623003643cc36a4019800a02fa006cc290b822c4a004c4810ca61ebc39887a70ebe1d3416340058082007400680090c36187c207801f053e00142e781d3003201da002c05323b61e9c3bd801d003e0a7c0e58de30f520004002862317c21f8a00fc0210396007a010c00523b6003402087a70ef6170c0228554803f002482d800c8013003400480790db9002600285c3001a0074020854723b600543d3877b01ae0a84010829f0396153c69b8525004a0024322801f23a90096020800d000a170c8ed87a70ef6035c010806d003a0a7c0e58555067a07442a7852b0a5a149469b838705421e943aa87c5002a0af41588eef08864354336800108e2188432282d3048226bc2cb8fd91bfa06f422b402189b644f47778c76803f0654310401981160202002c019001a00740208005003e175427e800b187a31148ed87a50f8a00840c78c411b8e0332010c65f188e00042788c748017002c02d4005800a0074020801921d625a200cc3070032197c006804122b6007400680410626015c5fa91db0f5e1cc43d3877b12ba13ac23d8767143a13f45fe852701ae057428b913c8033007400c830717fd00668ed87a70ef6003400e80411016378c19e81cb02ba0a7a006c44b00da006400680210b86476c3d486230002068c3fd402180da00344b5801d060e2fca006c01d00da00348ed87a70ef6072c02684168033476c3d3877b001a072c00c804d1bc600744cb806d001a072c02081d703a600648ed87a70ef6013400e865f007e028c32f82a123b61e9c3af8c41111e405c4b686470066297408a811d027e00da00cd1db0f4e1dec00681cb1bc601b4020896b0042198c00c899f134a01048ed87a70ef600340e5854f0c0e14942ea823d00010086036896b23b61e9c3bd800d0396378c00e8041003200844cf40198d0a02c4012400d81ae010400e806d05420ae4006810d23b61ebc39887a70e9a1dec00080350052070c00c899f0e023472014d1db0f5e1cc43d3874d02960a2c68e899e8033192c2a38041003a0a7c03682a1057200342ea8f9f005204340008035003200ac116877f23b61eb438987a70e9a1dec3d486230b86070c3fd896b133e0be4271802f005a010c1868215180500b614882a1057217542fd842b044a00b40e38c0306de0152017c02f0b0607846068841181500be2ea858300860c347c640198baa0a8415c802b00323e7c116877f04c2096c0b98e410cea00bc2ab4035a3b61e9c3a6877b0f52007431180350b86070c3fd831512d500d68ed87a70e9a052c145898a805f175418685f30b6100ae8e684b104c100661508f9f045a0ae43bf802b00861b8c3a4801880570efc6f78018805319a43368659018a4374059400d853e17543db8685001a02c4733888280431e9c318898a803b112c8ed87a7226e1dec02085db0786089c32580d705420e1c00b805900c60074016802b064e0d2c01780350396012c8ef8bdb0042097402e880d02a60b2400c83e507c647e433885fd00ce00a42248e6b0a4a058c2a881c50e821d0c8c6915707023f4c0d68fda8053005c3258031093e3fe200cc019005a0ce4014857b093d01761a5802b22b23ee46c6807323f2183424683b3207e160c1d184c71b15012e1a583e0806b0064016801705420ae427a91de805f16f42948de303960ae42d191de803b112c02091db0f4e1dec00e8de3039644dc2de852910160cf42d180d7002e425402c80630bb61094052802f09622edc3258035228e021201ac0730036459c34d401d81ae007426a8041002e112c02c8063009600d403d80a5005e176c02e83e321ca35143eb83ff00ca47e481f406589aa0eac2fd851e80bb00048ed87a70e9a010419e805d00ca00c45db8149016e00961838c0c803b010406b80170c96112c8ed87a700b2018c025807b014a023c15086db0a8e006c044805d00ca00c424f8bb7057200945f0880d021a028434d801d013d)) (q (ReplayFast.packedGroup 4 0x1a140418a370d36000403580d7001e0a7c2e4868b22b60a8400681cb23b61eb437d87a70ebe1d343d28591013642ec00b80190c1e00741458003132500760928cd080070e1c0a483c5079a1b2409f8003079e40fc1418de50416043c7624019800e1724009800f23b61e9c3a6873b0022197c8ad8001000a1a140418a370d3642ec00b87a50f8a16cc2ee8dfd1359005e2e4829f000a0924126903f0b5a005c0a483c91325005e0028f10802b004c008806b001e0a7c00385c90d0a1a2c32f915b00120a8486d82d68023003c00980090e7600146bf800523b61ebc398881b0022005479588070a1e008a008c0051036000479280108027001c2e4800f053e002406b801319a6162487a811303be150c03b40138026003c06b8589063e0062009c007001e00140138fc5097a07aa007c0070cbe3ee406b80170012476c3d887270136001400e85891e4a004c4cf8b65001e206c9058c688027001406b80170b12268400280d7002e162479291db0f5e1cc4007881b00250076004800501ae005c39d8f2521d6206c4df91db0f5e1cc4009cd1d0001002607a800515ea00240098507000a039a009c005137e004c1878090802700144a54009800a004c4df800501ae007400b801f142600245d9401f861e192c030401d863e001400991db0f4e) (q (ReplayFast.packedGroup 3 0xc004800701620034011800d0006002400385cf0002197c0588219000a028c6288ed2801b1d84004c00d01ea002400180070cbe001400f8b7f05f60c1c5c78ff100fa12f41178ba8801b03d4004800506a100260018159021600240028003000e172432f87b71e4a003426e8ff123b61e9c3af874d0152432a006c00500762f2c00385c90012476c3d380030cbe188c3db801b00e1002603780030c963d9c26d80d7012a44f2001c009002643ac00380130022035c007829f03a60024150800d0b9200541588003091a08547f1861b0a8211a48a7811d0382022c0c985f50e79000e00480130022001c32f873b000a) (ReplayFast.packedGroup 2 0x23cec00080750e29000602880090e76001c283800500163c9400780010ca61e9c3af874d000e003433880031dd6139c203810d0071002e06b8003001244f40eb81d30015003e00289a0800f0034002800f000e1a1c6344007800e00243e88002801f002400180070cbe00fc027400d800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32682 : (runProg 6 (evenMask 217) (s32682,get4 s32682 0) p32682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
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
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h31 h40 h63 h64 h76 h80 h84 h90 h93 h94 h99 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32682 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4014 u12 12) u76 76),Z7489,(R u1 Z5 1)⟩,⟨Z973,Z4933,Z973,Z973⟩,⟨(R u71 Z2023 71),(R Z5540 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2936 57),(R (R (R Z6636 u40 40) u99 99) u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4402 u93 93),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),Z5043,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,Z5663,Z2254,Z2254⟩,⟨(R u126 Z3302 126),(R (R Z6875 u40 40) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4746 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1516 62),Z5216,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5817 u109 109),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3521,(R (R Z7022 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,(R Z5426 u93 93),Z1787,Z1787⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6192,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3782,(R (R Z7278 u40 40) u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4052 u84 84),(R (R (R Z7547 u40 40) u99 99) u104 104),(R u65 Z27 65)⟩,⟨(R Z1073 u93 93),(R (R Z4971 u93 93) u109 109),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2157,(R Z5567 u93 93),Z2157,Z2157⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6726 u40 40) u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z290,Z4471,(R Z7827 u99 99),Z290⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5088 u84 84) u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2292 u76 76),Z5710,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3357,Z6916,Z3357,Z3357⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u95 95),Z5238,(R (R (R Z1655 u80 80) u94 94) u95 95),(R (R (R Z1655 u80 80) u94 94) u95 95)⟩,⟨(R (R Z2505 u80 80) u104 104),Z5956,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3609,(R Z7068 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4862 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1874,Z5452,Z1874,Z1874⟩,⟨(R Z2743 u61 61),Z6284,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3840,Z7326,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4136 u84 84) u93 93),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z1098,Z4992,Z1098,Z1098⟩,⟨(R Z2185 u122 122),Z5601,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3048 121),(R Z6780 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4548,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u31 Z1353 31),(R (R Z5113 u84 84) u93 93),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u62 Z2354 62),Z5736,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3418,(R (R Z6939 u80 80) u99 99),Z3418,Z3418⟩⟩,⟨⟨Z606,(R (R Z4801 u12 12) u76 76),Z606,Z606⟩,⟨Z1724,(R Z5260 u109 109),Z1724,Z1724⟩,⟨(R u121 Z2550 121),Z6020,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3665,Z7124,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4884 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1923 u109 109),(R Z5482 u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u62 Z2781 62),Z6380,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3878,(R Z7398 u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4240,Z7684,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1128 u94 94),Z5016,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2222,(R Z5626 u109 109),Z2222,Z2222⟩,⟨(R u62 Z3191 62),Z6823,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4666,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1393 u95 95),(R Z5153 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2401,Z5769,Z2401,Z2401⟩,⟨Z3470,Z6979,Z3470,Z3470⟩⟩,⟨⟨Z660,(R (R (R Z4821 u12 12) u76 76) u93 93),Z660,Z660⟩,⟨Z1756,(R Z5286 u109 109),Z1756,Z1756⟩,⟨(R u116 Z2599 116),Z6104,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3737,(R Z7196 u80 80),Z3737,Z3737⟩⟩,⟨⟨Z917,(R Z4914 u84 84),Z917,Z917⟩,⟨Z1969,(R Z5517 u93 93),Z1969,Z1969⟩,⟨Z2837,Z6472,Z2837,Z2837⟩,⟨(R (R Z3984 u12 12) u76 76),(R (R Z7437 u80 80) u99 99),(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4023 u12 12) u76 76),Z7501,(R u1 Z15 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z4954,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u57 Z2093 57),(R Z5545 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2947 57),Z6664,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4416 u93 93),(R Z7765 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,(R Z5058 u84 84),Z1203,Z1203⟩,⟨Z2270,Z5670,Z2270,Z2270⟩,⟨(R u126 Z3306 126),Z6887,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u31 Z1558 31),(R Z5224 u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2461,(R Z5826 u109 109),Z2461,Z2461⟩,⟨Z3530,Z7033,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4847 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,Z5433,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6224,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3789,(R Z7293 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4071,(R (R Z7558 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z1077,(R Z4975 u93 93),Z1077,Z1077⟩,⟨Z2162,(R Z5573 u93 93),Z2162,Z2162⟩,⟨Z3018,(R (R Z6743 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z294,Z4490,(R (R Z7843 u40 40) u104 104),Z294⟩,⟨(R u121 Z1277 121),(R (R Z5094 u84 84) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2304,Z5715,Z2304,Z2304⟩,⟨Z3375,Z6921,Z3375,Z3375⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4772 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1663 1),Z5242,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z5972 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R (R Z7075 u80 80) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,Z5458,Z1885,Z1885⟩,⟨Z2757,(R Z6304 u80 80),Z2757,Z2757⟩,⟨Z3860,Z7347,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4154 u84 84),(R (R Z7618 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z1103,Z5000,Z1103,Z1103⟩,⟨Z2189,Z5606,Z2189,Z2189⟩,⟨(R Z3069 u127 127),(R (R Z6786 u80 80) u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4564,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u31 Z1360 31),(R Z5125 u84 84),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R u62 Z2362 62),Z5745,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3427,Z6947,Z3427,Z3427⟩⟩,⟨⟨Z621,(R (R Z4806 u12 12) u76 76),Z621,Z621⟩,⟨Z1735,Z5264,Z1735,Z1735⟩,⟨Z2566,Z6040,Z2566,Z2566⟩,⟨Z3677,(R (R (R Z7153 u40 40) u99 99) u104 104),Z3677,Z3677⟩⟩,⟨⟨Z859,(R (R Z4890 u12 12) u76 76),Z859,Z859⟩,⟨Z1934,Z5492,Z1934,Z1934⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6404,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3882,(R (R Z7404 u80 80) u99 99),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z160,Z4319,(R (R Z7707 u40 40) u104 104),Z160⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5022,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2238,Z5632,Z2238,Z2238⟩,⟨(R u126 Z3195 126),(R (R Z6834 u40 40) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1433 90),(R (R Z5168 u84 84) u109 109),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2406,Z5779,Z2406,Z2406⟩,⟨Z3489,(R (R Z6987 u40 40) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z677,(R (R Z4827 u12 12) u76 76),Z677,Z677⟩,⟨Z1760,Z5296,Z1760,Z1760⟩,⟨Z2632,Z6120,Z2632,Z2632⟩,⟨Z3756,Z7209,Z3756,Z3756⟩⟩,⟨⟨Z938,(R Z4919 u84 84),Z938,Z938⟩,⟨(R Z1974 u104 104),(R Z5523 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2854 120),(R Z6508 u99 99),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R (R (R Z3994 u12 12) u76 76) u93 93),(R (R Z7447 u28 28) u80 80),(R (R (R Z3994 u12 12) u76 76) u93 93),(R (R (R Z3994 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4028 u12 12) u76 76),(R Z7515 u99 99),(R u65 Z19 65)⟩,⟨Z1032,Z4959,Z1032,Z1032⟩,⟨(R u121 Z2119 121),(R Z5552 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),(R (R Z6688 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z263,Z4431,(R (R Z7808 u40 40) u104 104),Z263⟩,⟨(R u120 Z1212 120),(R Z5062 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2276,(R Z5680 u109 109),Z2276,Z2276⟩,⟨Z3321,Z6895,Z3321,Z3321⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u31 Z1574 31),(R Z5228 u93 93),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5845,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3546,Z7054,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4852 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5438,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2719,Z6244,Z2719,Z2719⟩,⟨Z3806,(R (R Z7300 u80 80) u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z35,(R Z4092 u109 109),Z7572,Z35⟩,⟨Z1082,Z4981,Z1082,Z1082⟩,⟨Z2167,Z5588,Z2167,Z2167⟩,⟨(R u57 Z3022 57),Z6758,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z298,Z4516,Z298,Z298⟩,⟨(R u90 Z1328 90),(R (R Z5102 u84 84) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2313,(R Z5725 u109 109),Z2313,Z2313⟩,⟨Z3384,(R (R Z6927 u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z532,(R (R (R Z4776 u12 12) u76 76) u109 109),Z532,Z532⟩,⟨(R u65 Z1692 65),(R Z5250 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),Z5988,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3642,Z7089,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4872 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1897,Z5466,Z1897,Z1897⟩,⟨Z2766,(R Z6328 u80 80),Z2766,Z2766⟩,⟨Z3864,(R Z7358 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4176 u84 84),Z7627,(R u65 Z69 65)⟩,⟨Z1114,Z5006,Z1114,Z1114⟩,⟨Z2204,Z5611,Z2204,Z2204⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6801 u40 40) u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4594,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,(R (R Z5140 u84 84) u109 109),Z1375,Z1375⟩,⟨(R u62 Z2368 62),Z5755,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3443,Z6965,Z3443,Z3443⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z4813 u12 12) u76 76) u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1744,Z5271,Z1744,Z1744⟩,⟨(R Z2584 u52 52),Z6056,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3712,(R (R Z7163 u40 40) u104 104),Z3712,Z3712⟩⟩,⟨⟨Z887,(R (R Z4899 u12 12) u76 76),Z887,Z887⟩,⟨(R Z1948 u40 40),(R Z5509 u93 93),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6424 u99 99),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R Z3903 u84 84),(R Z7415 u80 80),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4356,Z7727,(R Z166 u12 12)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5030 u109 109),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2242,Z5638,Z2242,Z2242⟩,⟨(R u126 Z3202 126),(R (R Z6858 u40 40) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4738 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1455,(R Z5188 u84 84),Z1455,Z1455⟩,⟨(R u63 Z2413 63),(R Z5790 u109 109),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3500,(R Z6997 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z687,(R (R Z4831 u12 12) u76 76),Z687,Z687⟩,⟨Z1764,Z5303,Z1764,Z1764⟩,⟨(R u116 Z2643 116),(R (R Z6152 u40 40) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3760,Z7232,Z3760,Z3760⟩⟩,⟨⟨Z943,Z4925,Z943,Z943⟩,⟨(R u7 Z1990 7),(R Z5530 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6524,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨(R (R Z3999 u12 12) u76 76),(R (R Z7468 u80 80) u99 99),(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4036 u12 12) u76 76),(R Z7527 u28 28),(R u65 Z23 65)⟩,⟨Z1049,(R Z4966 u93 93),Z1049,Z1049⟩,⟨Z2136,(R (R Z5561 u93 93) u109 109),Z2136,Z2136⟩,⟨(R u121 Z2960 121),(R Z6716 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z269,Z4447,(R (R (R Z7818 u40 40) u99 99) u104 104),Z269⟩,⟨(R u120 Z1228 120),(R Z5066 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2285,Z5694,Z2285,Z2285⟩,⟨Z3351,Z6905,Z3351,Z3351⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5233 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2501 u104 104),Z5878,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3589,(R Z7061 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4857 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 Z1860 116),Z5444,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2735,Z6264,Z2735,Z2735⟩,⟨Z3830,Z7308,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4108,Z7582,(R u1 Z39 1)⟩,⟨Z1088,Z4986,Z1088,Z1088⟩,⟨Z2175,Z5596,Z2175,Z2175⟩,⟨(R u57 Z3032 57),Z6767,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4531,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2320 u61 61),(R Z5730 u109 109),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3390,(R Z6932 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4780 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1704 65),Z5254,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6005,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,Z7103,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u109 109),Z5475,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2771,Z6352,Z2771,Z2771⟩,⟨Z3874,(R (R (R Z7378 u40 40) u99 99) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4206,(R Z7648 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1123 u94 94),Z5012,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2212,(R Z5617 u109 109),Z2212,Z2212⟩,⟨Z3116,Z6812,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z333 71),(R Z4628 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1389 u95 95),(R Z5144 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 Z2391 126),(R Z5763 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3451,(R Z6975 u99 99),Z3451,Z3451⟩⟩,⟨⟨Z653,(R (R (R Z4817 u12 12) u76 76) u93 93),Z653,Z653⟩,⟨Z1751,(R Z5277 u109 109),Z1751,Z1751⟩,⟨(R u116 Z2589 116),(R Z6076 u99 99),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3719,(R Z7173 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u90 Z908 90),(R Z4909 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1957,(R (R Z5513 u93 93) u109 109),Z1957,Z1957⟩,⟨(R u126 Z2816 126),Z6440,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z3976 u12 12) u76 76),(R Z7420 u80 80),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4391 u93 93) u109 109),(R (R (R (R Z7749 u28 28) u40 40) u99 99) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),Z5036,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2247,Z5657,Z2247,Z2247⟩,⟨(R u63 (R u31 Z3230 31) 63),(R (R Z6869 u40 40) u104 104),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4742 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u62 Z1504 62),Z5211,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2434,Z5797,Z2434,Z2434⟩,⟨Z3510,(R (R (R Z7017 u40 40) u99 99) u104 104),Z3510,Z3510⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4836 u12 12) u76 76),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1771,(R Z5421 u93 93),Z1771,Z1771⟩,⟨Z2652,(R Z6176 u80 80),Z2652,Z2652⟩,⟨Z3775,(R (R (R Z7252 u28 28) u40 40) u104 104),Z3775,Z3775⟩⟩,⟨⟨(R Z967 u84 84),(R Z4929 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1996 7),(R Z5535 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6616,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨(R (R Z4008 u12 12) u76 76),(R (R (R Z7479 u40 40) u80 80) u104 104),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4018 u12 12) u76 76) u109 109),(R Z7494 u99 99),(R u1 Z6 1)⟩,⟨Z976,Z4935,Z976,Z976⟩,⟨Z2083,(R Z5542 u93 93),Z2083,Z2083⟩,⟨(R u57 Z2939 57),(R Z6644 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4404 u93 93),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z5045,Z1182,Z1182⟩,⟨Z2256,(R Z5664 u109 109),Z2256,Z2256⟩,⟨(R u126 Z3303 126),(R (R Z6877 u40 40) u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4747 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1520 62),Z5218,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2452 u127 127),(R Z5818 u109 109),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3522,Z7026,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4842 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,(R Z5427 u93 93),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6208 u99 99),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3783,(R (R Z7283 u40 40) u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4064,(R Z7549 u99 99),(R u65 Z28 65)⟩,⟨(R Z1074 u93 93),(R Z4972 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2159,(R Z5568 u93 93),Z2159,Z2159⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6732,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z291,Z4475,(R Z7829 u99 99),Z291⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5089 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2293 u76 76),Z5711,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3359,Z6918,Z3359,Z3359⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4769 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u95 95),(R Z5239 u109 109),(R (R (R Z1656 u80 80) u94 94) u95 95),(R (R (R Z1656 u80 80) u94 94) u95 95)⟩,⟨(R (R Z2506 u80 80) u104 104),Z5960,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3610,(R Z7069 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4863 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1876,Z5454,Z1876,Z1876⟩,⟨(R Z2744 u61 61),Z6292,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3854,(R Z7333 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4146 u84 84),(R Z7593 u28 28),(R u65 Z62 65)⟩,⟨Z1100,(R Z4994 u109 109),Z1100,Z1100⟩,⟨(R Z2186 u122 122),Z5602,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3058 121),(R Z6781 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4554,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1355,(R Z5116 u84 84),Z1355,Z1355⟩,⟨(R u62 Z2356 62),Z5739,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3422,(R Z6940 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z609,(R (R Z4802 u12 12) u76 76),Z609,Z609⟩,⟨Z1726,Z5261,Z1726,Z1726⟩,⟨(R u121 Z2551 121),Z6028,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3668,(R (R Z7130 u28 28) u99 99),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4885 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R Z5486 u109 109),Z1924,Z1924⟩,⟨(R u62 Z2789 62),(R (R Z6384 u40 40) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3879,(R Z7399 u80 80),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4248,(R Z7691 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,Z5017,Z1129,Z1129⟩,⟨Z2225,(R Z5627 u109 109),Z2225,Z2225⟩,⟨(R u62 Z3192 62),Z6828,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4679,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1421 90),(R Z5155 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2402,Z5770,Z2402,Z2402⟩,⟨Z3471,Z6984,Z3471,Z3471⟩⟩,⟨⟨Z663,(R (R (R Z4822 u12 12) u76 76) u93 93),Z663,Z663⟩,⟨Z1757,(R Z5288 u109 109),Z1757,Z1757⟩,⟨(R u116 Z2602 116),Z6108,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3738,(R (R (R Z7197 u40 40) u80 80) u104 104),Z3738,Z3738⟩⟩,⟨⟨Z919,(R Z4915 u84 84),Z919,Z919⟩,⟨(R Z1971 u104 104),(R Z5519 u93 93),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2842 63),(R (R Z6476 u40 40) u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R (R Z3990 u12 12) u76 76),(R Z7438 u80 80),(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4024 u12 12) u76 76),Z7506,(R u1 Z16 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z4955,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2095 57),(R Z5546 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6672,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4422,(R Z7767 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u56 56),(R (R Z5059 u84 84) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2271,(R Z5672 u109 109),Z2271,Z2271⟩,⟨Z3317,Z6888,Z3317,Z3317⟩⟩,⟨⟨Z436,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),Z436,Z436⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5225 u93 93),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2467,(R Z5828 u109 109),Z2467,Z2467⟩,⟨Z3531,Z7035,Z3531,Z3531⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z4849 u12 12) u76 76),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1822,(R Z5435 u109 109),Z1822,Z1822⟩,⟨(R u116 Z2706 116),Z6232,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3801,(R Z7294 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4072,(R (R Z7560 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z1079,(R Z4977 u93 93),Z1079,Z1079⟩,⟨Z2163,(R Z5575 u93 93),Z2163,Z2163⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6748,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z295,Z4498,(R (R Z7845 u40 40) u104 104),Z295⟩,⟨(R u90 Z1316 90),(R Z5096 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2306,(R Z5717 u109 109),Z2306,Z2306⟩,⟨Z3376,Z6924,Z3376,Z3376⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4773 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1672 1),Z5243,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),Z5976,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3632,(R Z7076 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4869 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,Z5460,Z1888,Z1888⟩,⟨Z2758,(R Z6308 u80 80),Z2758,Z2758⟩,⟨Z3861,(R (R Z7355 u28 28) u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4160 u84 84) u109 109),Z7620,(R u65 Z66 65)⟩,⟨Z1105,Z5002,Z1105,Z1105⟩,⟨Z2194,Z5608,Z2194,Z2194⟩,⟨Z3071,(R Z6787 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),Z4566,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1361,(R Z5127 u84 84),Z1361,Z1361⟩,⟨(R u62 Z2364 62),Z5748,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3428,Z6953,Z3428,Z3428⟩⟩,⟨⟨Z623,(R (R Z4807 u12 12) u76 76),Z623,Z623⟩,⟨Z1739,Z5266,Z1739,Z1739⟩,⟨Z2579,(R Z6044 u80 80),Z2579,Z2579⟩,⟨Z3707,(R Z7154 u99 99),Z3707,Z3707⟩⟩,⟨⟨Z864,(R (R Z4892 u12 12) u76 76),Z864,Z864⟩,⟨Z1942,Z5495,Z1942,Z1942⟩,⟨(R u126 Z2803 126),Z6408,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3883,(R Z7405 u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4347,(R (R (R Z7713 u40 40) u99 99) u104 104),(R Z162 u12 12)⟩,⟨(R u7 Z1141 7),Z5023,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2239 u99 99),Z5633,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3197 126),Z6835,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4734 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5170 u84 84) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 Z2407 63),Z5781,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3491,Z6988,Z3491,Z3491⟩⟩,⟨⟨Z678,(R (R Z4828 u12 12) u76 76),Z678,Z678⟩,⟨Z1761,Z5298,Z1761,Z1761⟩,⟨(R Z2634 u52 52),Z6124,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3757,(R (R Z7210 u40 40) u104 104),Z3757,Z3757⟩⟩,⟨⟨Z940,Z4922,Z940,Z940⟩,⟨Z1975,(R (R Z5524 u93 93) u109 109),Z1975,Z1975⟩,⟨(R u120 Z2855 120),Z6509,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R Z7449 u28 28) u80 80),(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4030 u12 12) u76 76),Z7516,(R u65 Z20 65)⟩,⟨Z1044,Z4960,Z1044,Z1044⟩,⟨(R u121 Z2123 121),(R Z5557 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),Z6708,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z266,Z4435,(R (R Z7809 u40 40) u104 104),Z266⟩,⟨(R u120 Z1217 120),(R Z5063 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2279,(R Z5685 u109 109),Z2279,Z2279⟩,⟨Z3323,(R (R Z6896 u40 40) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R (R Z4758 u12 12) u76 76) u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1606,(R Z5229 u93 93),Z1606,Z1606⟩,⟨(R (R Z2480 u40 40) u64 64),Z5848,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3547,Z7055,Z3547,Z3547⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z4853 u12 12) u76 76),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5439,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2723,Z6248,Z2723,Z2723⟩,⟨Z3808,(R Z7301 u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4094,(R (R Z7573 u40 40) u104 104),(R u1 Z36 1)⟩,⟨Z1084,(R Z4983 u109 109),Z1084,Z1084⟩,⟨Z2169,(R Z5590 u109 109),Z2169,Z2169⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6759 u40 40) u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4523 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5103 u84 84) u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2316 u61 61),(R Z5726 u109 109),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3385,Z6928,Z3385,Z3385⟩⟩,⟨⟨Z535,(R (R Z4777 u12 12) u76 76),Z535,Z535⟩,⟨(R u65 Z1694 65),Z5251,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R Z5992 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R (R Z7090 u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4874 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1898,Z5467,Z1898,Z1898⟩,⟨Z2767,(R (R (R Z6332 u40 40) u80 80) u104 104),Z2767,Z2767⟩,⟨Z3866,(R Z7359 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4182 u84 84),Z7637,(R u65 Z70 65)⟩,⟨Z1115,Z5007,Z1115,Z1115⟩,⟨Z2207,Z5612,Z2207,Z2207⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6802,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4607,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,(R Z5141 u84 84),Z1376,Z1376⟩,⟨(R u126 Z2386 126),Z5759,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,(R (R Z6966 u40 40) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4814 u12 12) u76 76) u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1746,Z5272,Z1746,Z1746⟩,⟨Z2585,Z6057,Z2585,Z2585⟩,⟨Z3713,(R (R Z7164 u40 40) u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u90 Z895 90),(R Z4904 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1949,(R Z5510 u93 93),Z1949,Z1949⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6425,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3915,(R (R Z7416 u80 80) u99 99),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4371 u93 93),Z7729,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5031 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,Z5639,Z2243,Z2243⟩,⟨(R u126 Z3207 126),(R Z6863 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4739 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u31 Z1458 31),(R Z5208 u93 93),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u63 Z2415 63),(R Z5791 u109 109),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3501,(R Z6998 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z696,(R (R Z4832 u12 12) u76 76),Z696,Z696⟩,⟨Z1767,Z5308,Z1767,Z1767⟩,⟨(R u116 Z2644 116),Z6160,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3762,Z7242,Z3762,Z3762⟩⟩,⟨⟨Z958,Z4926,Z958,Z958⟩,⟨(R u7 Z1992 7),(R Z5532 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6532,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨(R (R Z4002 u12 12) u76 76),(R (R (R (R Z7469 u40 40) u80 80) u99 99) u104 104),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4042 u12 12) u76 76),(R (R Z7541 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z1056,(R Z4967 u93 93),Z1056,Z1056⟩,⟨Z2145,(R (R Z5562 u93 93) u109 109),Z2145,Z2145⟩,⟨(R u121 Z2961 121),Z6719,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z270,Z4450,(R (R (R Z7823 u40 40) u99 99) u104 104),Z270⟩,⟨(R Z1229 u84 84),(R Z5067 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2289,Z5700,Z2289,Z2289⟩,⟨Z3352,Z6911,Z3352,Z3352⟩⟩,⟨⟨(R u90 Z483 90),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1650,Z5235,Z1650,Z1650⟩,⟨(R (R Z2502 u80 80) u104 104),Z5890,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3591,Z7062,Z3591,Z3591⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R (R Z4859 u12 12) u76 76),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨(R u116 Z1864 116),Z5445,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2738,(R Z6268 u99 99),Z2738,Z2738⟩,⟨Z3833,Z7309,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4114,Z7584,(R u1 Z40 1)⟩,⟨Z1089,Z4987,Z1089,Z1089⟩,⟨Z2177,Z5598,Z2177,Z2177⟩,⟨(R u57 Z3033 57),Z6773,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4532,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5108 u84 84) u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2321 u61 61),Z5732,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3413,(R Z6933 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4782 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1706 u99 99),Z5256,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2544 121),Z6008,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3656,Z7112,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4879 u12 12) u76 76) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1920,Z5476,Z1920,Z1920⟩,⟨Z2772,Z6356,Z2772,Z2772⟩,⟨Z3875,(R (R Z7383 u40 40) u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4207,(R Z7649 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5013 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2216,Z5618,Z2216,Z2216⟩,⟨(R u116 Z3117 116),(R (R Z6813 u40 40) u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z334,(R Z4635 u109 109),Z334,Z334⟩,⟨(R Z1390 u95 95),(R Z5146 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2393 126),(R Z5764 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3452,Z6976,Z3452,Z3452⟩⟩,⟨⟨Z654,(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109),Z654,Z654⟩,⟨Z1752,Z5278,Z1752,Z1752⟩,⟨(R u116 Z2590 116),Z6080,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3722,Z7174,Z3722,Z3722⟩⟩,⟨⟨Z909,(R Z4910 u84 84),Z909,Z909⟩,⟨Z1959,(R Z5514 u93 93),Z1959,Z1959⟩,⟨(R u126 Z2818 126),Z6448,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R Z7427 u80 80) u99 99),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4392 u93 93) u109 109),(R (R Z7750 u28 28) u99 99),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),Z5037,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,Z5658,Z2248,Z2248⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6871,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1509 62),Z5212,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5800,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3512,(R Z7018 u99 99),Z3512,Z3512⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4838 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1773,(R (R Z5423 u93 93) u109 109),Z1773,Z1773⟩,⟨Z2657,Z6180,Z2657,Z2657⟩,⟨Z3776,(R Z7253 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R Z968 u84 84),Z4930,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1997 7),(R Z5536 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6620,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨(R (R Z4010 u12 12) u76 76),(R (R (R Z7480 u40 40) u80 80) u104 104),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4020 u12 12) u76 76) u109 109),Z7495,(R u1 Z7 1)⟩,⟨Z982,(R Z4952 u93 93),Z982,Z982⟩,⟨(R u57 Z2086 57),(R (R Z5543 u93 93) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),(R Z6652 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4405 u93 93),(R (R (R Z7762 u28 28) u40 40) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1187,Z5049,Z1187,Z1187⟩,⟨Z2259,Z5665,Z2259,Z2259⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6878,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4749 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 Z1554 31),(R Z5222 u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5819 u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3524,(R (R Z7027 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z4843 u12 12) u76 76),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1791,(R Z5429 u93 93),Z1791,Z1791⟩,⟨(R u116 Z2700 116),Z6212,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3784,(R (R Z7284 u40 40) u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4067 u93 93),(R (R Z7552 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R Z1075 u93 93),(R Z4973 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2160,(R Z5570 u93 93),Z2160,Z2160⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6733 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z292,Z4478,(R (R Z7834 u40 40) u104 104),Z292⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5091 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2294 u76 76),Z5712,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3372,Z6919,Z3372,Z3372⟩⟩,⟨⟨Z493,(R (R (R Z4770 u12 12) u76 76) u93 93),Z493,Z493⟩,⟨(R (R Z1658 u80 80) u94 94),Z5240,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2507,Z5964,Z2507,Z2507⟩,⟨Z3613,(R Z7070 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4864 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1877,(R Z5456 u109 109),Z1877,Z1877⟩,⟨(R Z2745 u61 61),(R Z6296 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3858,Z7337,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4148 u84 84),(R (R Z7607 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z1101,Z4995,Z1101,Z1101⟩,⟨(R Z2187 u122 122),Z5603,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3059 121),(R Z6782 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4559 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u31 Z1358 31),(R Z5117 u84 84),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u62 Z2358 62),Z5741,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3424,(R (R (R Z6941 u40 40) u80 80) u104 104),Z3424,Z3424⟩⟩,⟨⟨Z618,(R (R Z4803 u12 12) u76 76),Z618,Z618⟩,⟨Z1729,Z5262,Z1729,Z1729⟩,⟨Z2556,Z6032,Z2556,Z2556⟩,⟨Z3672,(R (R (R Z7132 u28 28) u40 40) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4887 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1930,Z5488,Z1930,Z1930⟩,⟨(R u62 Z2790 62),Z6392,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3880,(R Z7400 u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4315 u93 93),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),Z5019,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2236 u99 99),(R Z5628 u109 109),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u62 Z3193 62),(R Z6832 u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4680,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1424 90),(R Z5163 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2403,Z5772,Z2403,Z2403⟩,⟨Z3472,(R Z6985 u99 99),Z3472,Z3472⟩⟩,⟨⟨Z667,(R (R (R Z4824 u12 12) u76 76) u93 93),Z667,Z667⟩,⟨Z1758,Z5292,Z1758,Z1758⟩,⟨(R Z2611 u122 122),(R Z6112 u80 80),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3739,Z7203,Z3739,Z3739⟩⟩,⟨⟨Z926,(R Z4916 u84 84),Z926,Z926⟩,⟨(R Z1972 u104 104),(R Z5521 u93 93),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2848 u56 56),Z6484,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R Z3991 u12 12) u76 76),(R (R (R Z7439 u40 40) u80 80) u104 104),(R (R Z3991 u12 12) u76 76),(R (R Z3991 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4026 u12 12) u76 76),Z7508,(R u1 Z17 1)⟩,⟨Z1023,Z4956,Z1023,Z1023⟩,⟨(R u121 Z2112 121),(R Z5547 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2954 121),(R (R Z6676 u40 40) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4423,(R (R (R Z7798 u40 40) u99 99) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1206 u56 56),(R Z5060 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2273,Z5673,Z2273,Z2273⟩,⟨Z3318,Z6889,Z3318,Z3318⟩⟩,⟨⟨Z440,(R (R (R Z4755 u12 12) u76 76) u84 84),Z440,Z440⟩,⟨(R u31 Z1564 31),(R Z5226 u93 93),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z5830 u109 109),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3534,Z7037,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4850 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,Z5436,Z1827,Z1827⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6236 u80 80),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3803,(R Z7295 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4080,Z7561,(R u65 Z33 65)⟩,⟨Z1080,Z4979,Z1080,Z1080⟩,⟨Z2164,(R Z5577 u93 93),Z2164,Z2164⟩,⟨(R u57 Z3020 57),Z6752,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z296,Z4506,Z296,Z296⟩,⟨(R u90 Z1317 90),(R Z5098 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2308,Z5719,Z2308,Z2308⟩,⟨Z3378,(R Z6925 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z519,(R (R Z4774 u12 12) u76 76),Z519,Z519⟩,⟨(R u1 Z1674 1),Z5245,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2516 57),Z5980,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3633,(R (R (R Z7077 u40 40) u80 80) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4870 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z5462,Z1893,Z1893⟩,⟨Z2761,(R Z6320 u80 80),Z2761,Z2761⟩,⟨Z3862,(R Z7356 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4167 u84 84),(R (R Z7623 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z1108,Z5003,Z1108,Z1108⟩,⟨Z2196,(R Z5609 u109 109),Z2196,Z2196⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R (R Z6788 u40 40) u80 80) u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4575,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,(R Z5136 u84 84),Z1369,Z1369⟩,⟨(R u62 Z2365 62),(R Z5753 u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3430,(R (R Z6954 u40 40) u104 104),Z3430,Z3430⟩⟩,⟨⟨Z625,(R (R Z4809 u12 12) u76 76),Z625,Z625⟩,⟨Z1740,(R Z5269 u109 109),Z1740,Z1740⟩,⟨(R Z2581 u52 52),Z6048,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3708,(R (R Z7158 u40 40) u104 104),Z3708,Z3708⟩⟩,⟨⟨Z877,(R (R Z4894 u12 12) u76 76),Z877,Z877⟩,⟨Z1943,Z5497,Z1943,Z1943⟩,⟨(R u126 Z2806 126),(R Z6412 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R (R Z3895 u12 12) u76 76),(R (R (R Z7406 u40 40) u80 80) u104 104),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4348,Z7720,(R Z163 u12 12)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5024,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R Z2240 u99 99),Z5634,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3198 126),(R (R (R Z6843 u28 28) u40 40) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4736 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u31 Z1449 31),(R Z5176 u84 84),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u63 Z2409 63),Z5784,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3495,(R Z6995 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z683,(R (R Z4829 u12 12) u76 76),Z683,Z683⟩,⟨Z1762,Z5299,Z1762,Z1762⟩,⟨(R Z2635 u52 52),Z6128,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3758,Z7221,Z3758,Z3758⟩⟩,⟨⟨Z941,(R Z4923 u93 93),Z941,Z941⟩,⟨(R Z1976 u104 104),(R Z5525 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 Z2857 120),Z6512,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R (R (R Z3996 u12 12) u76 76) u93 93),(R (R Z7450 u28 28) u80 80),(R (R (R Z3996 u12 12) u76 76) u93 93),(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4031 u12 12) u76 76),Z7518,(R u65 Z21 65)⟩,⟨Z1046,Z4961,Z1046,Z1046⟩,⟨(R u121 Z2125 121),(R (R Z5559 u93 93) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2958 121),Z6713,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z267,(R Z4439 u109 109),(R (R Z7811 u40 40) u104 104),Z267⟩,⟨(R u120 Z1223 120),(R Z5064 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2280,Z5691,Z2280,Z2280⟩,⟨Z3326,Z6897,Z3326,Z3326⟩⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u31 Z1609 31),(R Z5230 u93 93),(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨Z2481,Z5858,Z2481,Z2481⟩,⟨Z3548,Z7056,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4854 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 Z1858 116),Z5441,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2729,Z6252,Z2729,Z2729⟩,⟨Z3820,(R (R (R Z7302 u40 40) u80 80) u104 104),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4096,Z7577,(R u1 Z37 1)⟩,⟨Z1086,Z4984,Z1086,Z1086⟩,⟨Z2171,Z5591,Z2171,Z2171⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6760,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4524 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5104 u84 84) u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2318 u61 61),(R Z5727 u109 109),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3386,Z6929,Z3386,Z3386⟩⟩,⟨⟨Z538,(R (R Z4778 u12 12) u76 76),Z538,Z538⟩,⟨(R u65 Z1695 65),Z5252,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),Z6000,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3645,Z7101,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1900,Z5468,Z1900,Z1900⟩,⟨Z2769,(R Z6340 u80 80),Z2769,Z2769⟩,⟨Z3868,(R (R Z7372 u40 40) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4200 u93 93),Z7639,(R u65 Z71 65)⟩,⟨Z1118,Z5008,Z1118,Z1118⟩,⟨Z2209,Z5613,Z2209,Z2209⟩,⟨(R u116 Z3105 116),Z6806,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4624 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1377,(R Z5142 u84 84),Z1377,Z1377⟩,⟨(R u126 Z2388 126),(R Z5761 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,Z6968,Z3446,Z3446⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z4815 u12 12) u76 76) u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1749,Z5273,Z1749,Z1749⟩,⟨(R Z2586 u52 52),Z6060,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3716,(R (R Z7166 u40 40) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u90 Z899 90),(R Z4906 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1950 u40 40),(R Z5511 u93 93),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6428,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3939,(R Z7417 u80 80),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4384 u93 93),(R (R (R Z7743 u28 28) u40 40) u104 104),(R Z189 u76 76)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5032 u109 109),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2244,Z5645,Z2244,Z2244⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R (R Z6864 u40 40) u99 99) u104 104),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4740 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u31 Z1461 31),Z5209,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2423,(R Z5794 u109 109),Z2423,Z2423⟩,⟨Z3503,(R (R Z7011 u40 40) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4833 u12 12) u76 76),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1768,(R Z5418 u93 93),Z1768,Z1768⟩,⟨(R u116 Z2646 116),Z6168,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3763,(R (R Z7243 u40 40) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R Z964 u84 84),Z4927,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5533 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6609 u40 40) u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R (R Z4004 u12 12) u76 76),(R (R (R Z7474 u40 40) u80 80) u104 104),(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4043 u12 12) u76 76),Z7543,(R u65 Z25 65)⟩,⟨(R Z1070 u93 93),(R Z4968 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2147,(R (R Z5564 u93 93) u109 109),Z2147,Z2147⟩,⟨(R u121 Z2962 121),Z6720,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z288,Z4455,(R (R (R Z7824 u40 40) u99 99) u104 104),Z288⟩,⟨Z1235,(R Z5069 u84 84),Z1235,Z1235⟩,⟨(R Z2290 u76 76),Z5703,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3353,(R (R Z6912 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z484,(R (R (R Z4763 u12 12) u76 76) u84 84),Z484,Z484⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),Z5236,(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z1653 u80 80) u94 94) u95 95)⟩,⟨(R Z2503 u80 80),Z5898,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3595,(R (R Z7063 u40 40) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z772,(R (R (R Z4860 u12 12) u76 76) u109 109),Z772,Z772⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5446 u109 109),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2740 u61 61),Z6272,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3835,Z7314,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4116,(R Z7589 u28 28),(R u1 Z41 1)⟩,⟨Z1095,Z4989,Z1095,Z1095⟩,⟨Z2180,Z5599,Z2180,Z2180⟩,⟨(R u121 Z3046 121),Z6778,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4539,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R (R Z5109 u84 84) u93 93),Z1341,Z1341⟩,⟨Z2348,Z5733,Z2348,Z2348⟩,⟨Z3415,(R Z6934 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4799 u12 12) u76 76) u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1712,Z5258,Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R (R Z6012 u40 40) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3658,Z7122,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1921 u109 109),Z5479,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u62 Z2777 62),Z6360,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3876,Z7392,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4212,(R (R Z7673 u40 40) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u94 94),Z5014,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2219,Z5623,Z2219,Z2219⟩,⟨(R Z3120 u122 122),Z6814,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4636 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,(R (R Z5149 u84 84) u109 109),Z1391,Z1391⟩,⟨(R u126 Z2394 126),(R Z5766 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3458,(R (R Z6977 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z655,(R (R (R Z4819 u12 12) u76 76) u93 93),Z655,Z655⟩,⟨Z1753,Z5279,Z1753,Z1753⟩,⟨Z2596,(R (R Z6084 u40 40) u104 104),Z2596,Z2596⟩,⟨Z3733,Z7182,Z3733,Z3733⟩⟩,⟨⟨(R u90 Z910 90),(R Z4911 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1960,(R Z5515 u93 93),Z1960,Z1960⟩,⟨Z2825,Z6452,Z2825,Z2825⟩,⟨(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7428 u80 80),(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z194,(R Z4399 u93 93),(R (R (R Z7754 u28 28) u40 40) u104 104),Z194⟩,⟨(R u71 Z1167 71),Z5038,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,Z5659,Z2250,Z2250⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6873,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4744 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1510 62),(R Z5214 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2449 u109 109),Z5805,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3517,(R Z7019 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4839 u12 12) u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1779,(R Z5424 u93 93),Z1779,Z1779⟩,⟨(R Z2665 u99 99),Z6184,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3778,(R (R Z7267 u40 40) u104 104),Z3778,Z3778⟩⟩,⟨⟨Z969,Z4931,Z969,Z969⟩,⟨(R u71 Z2018 71),(R Z5537 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6628,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,⟨(R (R Z4011 u12 12) u76 76),(R Z7483 u80 80),(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4022 u12 12) u76 76),Z7497,(R u1 Z13 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z4953,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2089 57),(R Z5544 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),(R (R Z6656 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4408 u93 93),(R Z7763 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,Z5052,Z1193,Z1193⟩,⟨Z2269,Z5667,Z2269,Z2269⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6880,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5223 u93 93),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2454,(R Z5821 u109 109),Z2454,Z2454⟩,⟨Z3528,Z7031,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4845 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,Z5432,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6216 u40 40) u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3787,Z7289,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4068 u93 93),(R (R Z7557 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z1076,(R Z4974 u93 93),Z1076,Z1076⟩,⟨Z2161,(R Z5572 u93 93),Z2161,Z2161⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6742,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z293,Z4486,Z7839,Z293⟩,⟨(R u121 Z1276 121),(R Z5093 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2297,Z5713,Z2297,Z2297⟩,⟨Z3373,Z6920,Z3373,Z3373⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4771 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1659,Z5241,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z5968,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,(R Z7074 u80 80),Z3619,Z3619⟩⟩,⟨⟨Z811,(R (R Z4866 u12 12) u76 76),Z811,Z811⟩,⟨Z1879,Z5457,Z1879,Z1879⟩,⟨Z2755,(R Z6300 u80 80),Z2755,Z2755⟩,⟨Z3859,(R (R Z7338 u40 40) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4150 u84 84),(R (R (R Z7613 u40 40) u99 99) u104 104),(R u65 Z64 65)⟩,⟨Z1102,Z4997,Z1102,Z1102⟩,⟨(R Z2188 u122 122),Z5604,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z3060 121),(R Z6785 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4560 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u31 Z1359 31),(R Z5123 u84 84),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R u62 Z2360 62),Z5743,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,(R Z6942 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z620,(R (R (R Z4805 u12 12) u76 76) u109 109),Z620,Z620⟩,⟨Z1734,Z5263,Z1734,Z1734⟩,⟨Z2560,Z6036,Z2560,Z2560⟩,⟨Z3675,(R (R Z7147 u40 40) u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4889 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z5489,Z1931,Z1931⟩,⟨(R u62 Z2792 62),Z6400,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3881,(R Z7403 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z141,(R Z4316 u93 93),(R Z7693 u28 28),Z141⟩,⟨(R u7 Z1135 7),(R Z5021 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2237 u99 99),(R Z5630 u109 109),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6833,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4716,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,(R (R Z5165 u84 84) u109 109),Z1427,Z1427⟩,⟨(R u63 Z2404 63),Z5777,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3488,Z6986,Z3488,Z3488⟩⟩,⟨⟨Z676,(R (R Z4826 u12 12) u76 76),Z676,Z676⟩,⟨Z1759,Z5294,Z1759,Z1759⟩,⟨Z2613,Z6116,Z2613,Z2613⟩,⟨Z3754,(R Z7205 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z930,(R Z4917 u84 84),Z930,Z930⟩,⟨(R Z1973 u104 104),(R Z5522 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 Z2852 120),Z6492,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨(R (R Z3992 u12 12) u76 76),(R (R (R Z7446 u28 28) u80 80) u99 99),(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4027 u12 12) u76 76),Z7511,(R u1 Z18 1)⟩,⟨Z1027,(R Z4958 u109 109),Z1027,Z1027⟩,⟨(R u121 Z2117 121),(R Z5549 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),(R (R Z6680 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,Z4428,(R (R Z7803 u40 40) u104 104),Z247⟩,⟨(R Z1207 u56 56),(R Z5061 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2274,Z5678,Z2274,Z2274⟩,⟨Z3319,(R Z6894 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z4756 u12 12) u76 76) u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z5227 u93 93) u109 109),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2477 u64 64),Z5841,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3545,(R (R Z7048 u40 40) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1833,Z5437,Z1833,Z1833⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6240,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3805,(R Z7299 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4082,Z7563,(R u65 Z34 65)⟩,⟨Z1081,Z4980,Z1081,Z1081⟩,⟨Z2166,Z5587,Z2166,Z2166⟩,⟨(R u57 Z3021 57),(R Z6757 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z297,Z4514,Z297,Z297⟩,⟨(R u90 Z1322 90),(R Z5100 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2310,Z5723,Z2310,Z2310⟩,⟨Z3382,Z6926,Z3382,Z3382⟩⟩,⟨⟨Z531,(R (R Z4775 u12 12) u76 76),Z531,Z531⟩,⟨(R u1 Z1675 1),Z5247,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),Z5984,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3641,(R Z7078 u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4871 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1894,(R Z5465 u109 109),Z1894,Z1894⟩,⟨Z2764,(R (R Z6324 u80 80) u99 99),Z2764,Z2764⟩,⟨Z3863,(R (R (R Z7357 u28 28) u40 40) u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4168 u84 84),(R (R Z7624 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z1112,(R Z5004 u109 109),Z1112,Z1112⟩,⟨Z2198,Z5610,Z2198,Z2198⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6799 u99 99),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4590 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1370,(R Z5138 u84 84),Z1370,Z1370⟩,⟨(R u62 Z2367 62),Z5754,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3441,Z6955,Z3441,Z3441⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4811 u12 12) u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1743,Z5270,Z1743,Z1743⟩,⟨(R Z2582 u52 52),Z6052,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3710,Z7159,Z3710,Z3710⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4896 u12 12) u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1945 u40 40),Z5499,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u126 Z2807 126),Z6420,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3898,(R Z7412 u80 80),Z3898,Z3898⟩⟩⟩,⟨⟨⟨Z164,Z4350,(R (R Z7723 u40 40) u104 104),Z164⟩,⟨(R u7 Z1145 7),(R Z5029 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2241 u99 99),Z5636,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3201 126),(R Z6844 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z387,(R (R (R Z4737 u12 12) u76 76) u93 93),Z387,Z387⟩,⟨(R u31 Z1450 31),(R Z5185 u84 84),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2412,(R Z5789 u109 109),Z2412,Z2412⟩,⟨Z3498,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z685,(R (R (R Z4830 u12 12) u76 76) u109 109),Z685,Z685⟩,⟨Z1763,Z5301,Z1763,Z1763⟩,⟨(R u116 Z2640 116),Z6140,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3759,(R (R Z7222 u40 40) u104 104),Z3759,Z3759⟩⟩,⟨⟨Z942,Z4924,Z942,Z942⟩,⟨Z1977,(R Z5528 u93 93),Z1977,Z1977⟩,⟨(R Z2877 u127 127),(R (R Z6516 u40 40) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R (R Z3998 u12 12) u76 76),(R (R (R Z7463 u40 40) u80 80) u104 104),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4032 u12 12) u76 76),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z1047,Z4964,Z1047,Z1047⟩,⟨(R Z2131 u109 109),(R (R Z5560 u93 93) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2959 121),Z6715,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z268,Z4443,Z7812,Z268⟩,⟨(R u120 Z1224 120),(R (R Z5065 u84 84) u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2282,Z5693,Z2282,Z2282⟩,⟨Z3337,Z6901,Z3337,Z3337⟩⟩,⟨⟨Z473,(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),Z473,Z473⟩,⟨(R u31 Z1614 31),(R Z5231 u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2486,Z5874,Z2486,Z2486⟩,⟨Z3550,Z7060,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4855 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1859,Z5443,Z1859,Z1859⟩,⟨Z2732,(R Z6256 u28 28),Z2732,Z2732⟩,⟨Z3823,(R Z7303 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R Z7581 u99 99),(R u1 Z38 1)⟩,⟨Z1087,Z4985,Z1087,Z1087⟩,⟨Z2173,Z5594,Z2173,Z2173⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6764 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4530,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5105 u84 84) u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2319 u61 61),(R Z5728 u109 109),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3388,Z6931,Z3388,Z3388⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4779 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1703 65),Z5253,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),(R Z6004 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,(R (R Z7102 u40 40) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1903,Z5471,Z1903,Z1903⟩,⟨Z2770,(R Z6348 u80 80),Z2770,Z2770⟩,⟨Z3873,(R Z7377 u99 99),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z88,Z4204,(R Z7646 u28 28),Z88⟩,⟨Z1121,Z5010,Z1121,Z1121⟩,⟨Z2210,Z5615,Z2210,Z2210⟩,⟨(R u116 Z3114 116),(R Z6811 u99 99),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4627 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1388 u95 95),(R Z5143 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2390 126),(R Z5762 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3447,(R Z6972 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z652,(R (R (R Z4816 u12 12) u76 76) u93 93),Z652,Z652⟩,⟨Z1750,Z5275,Z1750,Z1750⟩,⟨(R u116 Z2587 116),Z6072,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3718,Z7167,Z3718,Z3718⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z4907 u84 84) u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1955,(R Z5512 u93 93),Z1955,Z1955⟩,⟨(R u126 Z2815 126),(R (R Z6432 u40 40) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z3974 u12 12) u76 76),(R (R (R Z7418 u40 40) u80 80) u104 104),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4387 u93 93),(R Z7745 u28 28),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),(R Z5034 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z5648,Z2245,Z2245⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z6865 u99 99),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4741 u12 12) u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1472 u61 61),Z5210,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2432,Z5796,Z2432,Z2432⟩,⟨Z3505,(R Z7016 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4834 u12 12) u76 76),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1770,(R Z5420 u93 93),Z1770,Z1770⟩,⟨(R u116 Z2648 116),Z6172,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3764,(R Z7251 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R Z966 u84 84),Z4928,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z5534 u93 93) u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2913 120),(R (R Z6612 u40 40) u104 104),(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨(R (R Z4007 u12 12) u76 76),(R Z7476 u80 80),(R (R Z4007 u12 12) u76 76),(R (R Z4007 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4044 u12 12) u76 76),(R Z7546 u99 99),(R u65 Z26 65)⟩,⟨Z1072,(R Z4969 u93 93),Z1072,Z1072⟩,⟨Z2151,(R Z5566 u93 93),Z2151,Z2151⟩,⟨(R u121 Z2963 121),Z6725,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z289,Z4470,(R (R (R Z7826 u40 40) u99 99) u104 104),Z289⟩,⟨(R u57 Z1248 57),(R Z5071 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2291 u76 76),(R Z5709 u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3355,Z6914,Z3355,Z3355⟩⟩,⟨⟨(R u90 Z485 90),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5237,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R (R Z2504 u80 80) u104 104),(R (R Z5934 u40 40) u104 104),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3608,Z7064,Z3608,Z3608⟩⟩,⟨⟨Z774,(R (R Z4861 u12 12) u76 76),Z774,Z774⟩,⟨Z1871,Z5450,Z1871,Z1871⟩,⟨(R Z2741 u61 61),(R (R Z6276 u40 40) u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3837,Z7320,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4132 u84 84),(R Z7591 u28 28),(R u1 Z44 1)⟩,⟨Z1097,Z4991,Z1097,Z1097⟩,⟨(R Z2183 u122 122),(R Z5600 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3047 121),(R Z6779 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4540,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u31 Z1352 31),(R (R Z5111 u84 84) u93 93),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u62 Z2351 62),Z5734,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3417,(R Z6938 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z599,(R (R Z4800 u12 12) u76 76),Z599,Z599⟩,⟨Z1723,Z5259,Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z6016,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,(R (R Z7123 u40 40) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4883 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1922 u109 109),(R Z5481 u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u62 Z2780 62),(R Z6376 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3877,Z7394,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4232,Z7682,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u94 94),Z5015,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2221,(R Z5625 u109 109),Z2221,Z2221⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6817,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4644 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1392 u95 95),(R Z5150 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2396 u109 109),Z5768,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3469,Z6978,Z3469,Z3469⟩⟩,⟨⟨Z657,(R (R (R Z4820 u12 12) u76 76) u93 93),Z657,Z657⟩,⟨Z1755,(R Z5285 u109 109),Z1755,Z1755⟩,⟨(R u116 Z2598 116),Z6092,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3735,(R (R Z7183 u40 40) u104 104),Z3735,Z3735⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4913 u84 84) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1968,(R Z5516 u93 93),Z1968,Z1968⟩,⟨(R u63 Z2836 63),(R Z6468 u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R (R Z3983 u12 12) u76 76),(R Z7436 u80 80),(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4400 u93 93),(R Z7756 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),Z5040,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2253,Z5661,Z2253,Z2253⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z6874 u40 40) u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4745 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1515 62),Z5215,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5812,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3519,(R Z7021 u99 99),Z3519,Z3519⟩⟩,⟨⟨Z705,(R (R Z4840 u12 12) u76 76),Z705,Z705⟩,⟨Z1782,(R Z5425 u93 93),Z1782,Z1782⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6188,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3780,(R (R (R Z7273 u40 40) u99 99) u104 104),Z3780,Z3780⟩⟩,⟨⟨Z971,Z4932,Z971,Z971⟩,⟨(R u71 Z2019 71),(R Z5538 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2935 57),(R Z6632 u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R Z4012 u12 12) u76 76),(R Z7485 u80 80),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32682 ok32682)
