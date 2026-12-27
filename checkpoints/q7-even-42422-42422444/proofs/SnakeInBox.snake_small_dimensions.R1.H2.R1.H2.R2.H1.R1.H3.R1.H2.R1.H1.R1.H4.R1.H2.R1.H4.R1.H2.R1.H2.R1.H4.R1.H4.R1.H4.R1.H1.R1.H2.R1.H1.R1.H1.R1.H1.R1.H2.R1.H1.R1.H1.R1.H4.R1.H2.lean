import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s37039 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 1035913683048022044) (lf 12148121765) (lf 12148121765)) (node (lf 8486466157489704943750) (lf 918839883811356736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 7969930263337716285448) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 918828888023990316) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192721) (lf 819290) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 8560289126291302236172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 105559827677195) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 116560312827956) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571222) (lf 1053958868151599188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1117028512710705334) (lf 8560262115688654241824) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 88521223397525) (lf 6641602571436743295004) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417495893667069982) (lf 112162400469046) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12986944728738332016672) (lf 720652914045222924) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3309861))) (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 6715425585324827770924) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 8634040102376557953088) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407546245347) (lf 7305577262904345001996) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 385041) (lf 1053928081825431559) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 8486466138791496826924) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898653840) (lf 136354877866086) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085498367919390896) (lf 7674755343157132083220) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 99516339626117) (lf 1106010) (lf 99516339626117) (lf 99516339626117)) (node (lf 134152566636692) (lf 8855355988668131672116) (lf 134152566636692) (lf 134152566636692)) (node (lf 136903762043093) (lf 8634085150467459645526) (lf 136903762043093) (lf 136903762043093)) (node (lf 16376496348) (lf 8191210143922015158310) (lf 16376496348) (lf 16376496348))) (node (node (lf 6375612447) (lf 7527082315773431414812) (lf 6375612447) (lf 6375612447)) (node (lf 106115624206496) (lf 9150503894947532996662) (lf 106115624206496) (lf 106115624206496)) (node (lf 7181475939) (lf 6272559592575707807752) (lf 7181475939) (lf 7181475939)) (lf 3178801))) (node (node (node (lf 10000343173) (lf 3539307) (lf 10000343173) (lf 10000343173)) (node (lf 127555161342088) (lf 7822239236948668891180) (lf 127555161342088) (lf 127555161342088)) (node (lf 130306155323533) (lf 1080969471202197568) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177933) (lf 7453178237092054122508) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695879) (lf 12080701492) (lf 1695879) (lf 1695879)) (node (lf 11216124835161333678124) (lf 1080958476085919788) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12544308436063486623764) (lf 1035940071327088716) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023651) (lf 7305658333195195957270) (lf 2023651) (lf 2023651))) (node (node (lf 117657878806662) (lf 16643981323) (lf 117657878806662) (lf 117657878806662)) (node (lf 1107986125593821334) (lf 9150548929844295155764) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305045) (lf 126450683117658) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 8191327250706466537534) (lf 3482023) (lf 3482023))) (node (node (lf 87046201075363972919820304) (lf 7822284264148849655836) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161633475) (lf 100062269751350) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 8191029983444245594120) (lf 61029942616103) (lf 61029942616103)) (lf 3522881))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 33538393350187) (lf 8486367059599694495788) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449731143) (lf 117661971955796) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090831) (lf 8191102043237306908684) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14026940557) (lf 1080962875944468532) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 8486322028001467220020) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 963886875201421396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991351) (lf 8191264178321450680342) (lf 991351) (lf 991351))) (node (node (lf 5972959241) (lf 123151745499147) (lf 5972959241) (lf 5972959241)) (node (lf 12819194011) (lf 8634112153373526245428) (lf 12819194011) (lf 12819194011)) (node (lf 6376087631) (lf 9150621011627589025888) (lf 6376087631) (lf 6376087631)) (node (lf 3326223) (lf 8781650096957661364312) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 131951865233436) (lf 11476967587) (lf 11476967587)) (node (lf 116561924366468) (lf 9150639002936354357302) (lf 116561924366468) (lf 116561924366468)) (node (lf 131407143526567) (lf 7969741112153366380552) (lf 131407143526567) (lf 131407143526567)) (lf 3391821)))) (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1008892085149630492) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 9150503900445091135552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803303) (lf 8781623031379431981064) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112710479126669) (lf 3473791) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693907620) (lf 8633995055385167888428) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396716473473078771728) (lf 16643981402) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1657386792259289136) (lf 7305586274501646270484) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14161240211) (lf 1116998268757737479) (lf 14161240211) (lf 14161240211)) (node (lf 3557187621) (lf 12080414772) (lf 3557187621) (lf 3557187621)) (node (lf 1777753) (lf 9150621005030519259220) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 8560054952304818077732) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 121506572230805) (lf 7527046286976412385308) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819292335) (lf 123157516910646) (lf 12819292335) (lf 12819292335)) (node (lf 123710025113761) (lf 5534653800828964536328) (lf 123710025113761) (lf 123710025113761)) (lf 3260711))) (node (node (node (lf 1597579) (lf 3539301) (lf 1597579) (lf 1597579)) (node (lf 15637733541) (lf 7822230229749414133804) (lf 15637733541) (lf 15637733541)) (node (lf 1495239061920104516) (lf 105559827890240) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411962059) (lf 8191020978444014092300) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385031) (lf 864785690750451719) (lf 385031) (lf 385031)) (node (lf 11879702695) (lf 1008900880974168108) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 8265096220299510841420) (lf 5704933395) (lf 5704933395)) (node (lf 958547) (lf 6272613643467817746454) (lf 958547) (lf 958547))) (node (node (lf 810733704834072708) (lf 819211) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228309015) (lf 8265096207105371308084) (lf 4228309015) (lf 4228309015)) (node (lf 1117015867454570708) (lf 1053959967663226966) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 210014640652350) (lf 8191291208715307974694) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 4228112407) (lf 8264952078723155656732) (lf 4228112407) (lf 4228112407)) (node (lf 12953452704) (lf 954863183272247350) (lf 12953452704) (lf 12953452704)) (node (lf 15504007363) (lf 7969660047360073564168) (lf 15504007363) (lf 15504007363)) (lf 3326257))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 819749696892747820) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132620) (lf 8855491103254022799424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 8781343810401557757964) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 954862082686615559) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 9150620983040286703660) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307415701) (lf 1008918473428697164) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859763) (lf 8781442895090918227990) (lf 1859763) (lf 1859763))) (node (node (lf 188437) (lf 116554273030155) (lf 188437) (lf 188437)) (node (lf 450613) (lf 1053941275965472820) (lf 450613) (lf 450613)) (node (lf 14832803997) (lf 1053968763756265562) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 8781695121958818873412) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454609) (lf 8486367050803601473564) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021443) (lf 1116992771199811638) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 7010483398720960593928) (lf 61029808136231) (lf 61029808136231)) (lf 3227973))) (node (node (node (lf 9731907717) (lf 3449251) (lf 9731907717) (lf 9731907717)) (node (lf 33538124898317) (lf 112161729380396) (lf 33538124898317) (lf 33538124898317)) (node (lf 14966989007) (lf 126458065109076) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994831) (lf 8191120057635816423436) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879587985) (lf 12214919222) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 105565196386356) (lf 3691421747) (lf 3691421747)) (node (lf 135804653084887) (lf 9150548947436481200212) (lf 135804653084887) (lf 135804653084887)) (node (lf 974951) (lf 8781623039076013375510) (lf 974951) (lf 974951))) (node (node (lf 10404098780955983101962) (lf 131950724382810) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12752076954) (lf 9150639001836842729524) (lf 12752076954) (lf 12752076954)) (node (lf 123160269340878) (lf 1053968763756265572) (lf 123160269340878) (lf 123160269340878)) (lf 3162395)) (node (node (lf 12013887651) (lf 8855355975473992138780) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 117660629778496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 7231916385199915925512) (lf 131407143297191) (lf 131407143297191)) (lf 3539277)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 1035913683048103964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206375243971) (lf 954868680830386240) (lf 129206375243971) (lf 129206375243971)) (node (lf 136355549880550) (lf 5682263784414951669772) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 112711552966797) (lf 774704900767711239) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 8265096202707324796972) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 131956428636256) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 7231862348601457147924) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3557007381) (lf 13690830859) (lf 3557007381) (lf 3557007381)) (node (lf 4094074901) (lf 136351522422836) (lf 4094074901) (lf 4094074901)) (node (lf 66526963769431) (lf 1008923970718351446) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708437720) (lf 8191237164420267802660) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 720662262378037388) (lf 774704904525938716) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356260897) (lf 131953610063926) (lf 35738356260897) (lf 35738356260897)) (node (lf 123709622460577) (lf 6493884492663606050824) (lf 123709622460577) (lf 123709622460577)) (lf 3195179))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879620745) (lf 810742497637990444) (lf 11879620745) (lf 11879620745)) (node (lf 121510062301387) (lf 1116998268757950528) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071986469458690250) (lf 7231799293808627335180) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81605370723245044590002182) (lf 11543863340) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 1116987273641672748) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8265105227498765598796) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 7674566193072293806102) (lf 811091) (lf 811091))) (node (node (lf 7822230220957683957892) (lf 15436177510) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 8855392017465150701620) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905995) (lf 8855491115348650704982) (lf 52232909905995) (lf 52232909905995)) (node (lf 3187075) (lf 8560081977201117233194) (lf 3187075) (lf 3187075))) (node (node (lf 6509830175) (lf 8855247889082935050268) (lf 6509830175) (lf 6509830175)) (node (lf 5033746499) (lf 9150539923744552026166) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264581) (lf 6272568599774962565128) (lf 57731139264581) (lf 57731139264581)) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 129204361732267) (lf 9150404810258172526636) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 117661435084876) (lf 5436465227) (lf 5436465227)) (node (lf 7584211023) (lf 6272631652368769122316) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473609) (lf 1008905281637974068) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 7084369478396991160372) (lf 12953460909) (lf 12953460909)) (node (lf 9002984002601856041108) (lf 1035940071327170636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991349) (lf 7305793441184017317910) (lf 991349) (lf 991349))) (node (node (lf 188425) (lf 1053958868151468039) (lf 188425) (lf 188425)) (node (lf 991287) (lf 8486511179185817124916) (lf 991287) (lf 991287)) (node (lf 53332690034775) (lf 1117021358502264922) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 8191327255104513048646) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453062800) (lf 112160655638556) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 11953940561512599404548) (lf 9150593966940080570422) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407277777123) (lf 8191075019440519381000) (lf 131407277777123) (lf 131407277777123)) (lf 3260743))) (node (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 11068316686594672508964) (lf 123156845821996) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16040714443) (lf 14362034262) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 8560081960708442816524) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 12886007872) (lf 1204243) (lf 1204243)) (node (lf 11289650596080848748562) (lf 864790090541957172) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 122609976631495) (lf 1053958868151517268) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 7453250302382673575962) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 123152013983755) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 7822284278442500816950) (lf 4362575917) (lf 4362575917)) (node (lf 14967029966) (lf 1117021358502264932) (lf 14967029966) (lf 14967029966)) (lf 3293467)) (node (node (lf 55528894275619) (lf 954848889621086236) (lf 55528894275619) (lf 55528894275619)) (node (lf 118211393151171) (lf 126456722931776) (lf 118211393151171) (lf 118211393151171)) (node (lf 8781695141208057757862) (lf 7453367386077380771848) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 9150620974244193681436) (lf 15503515811) (lf 15503515811)) (node (lf 1053955576194228362) (lf 9150539929242110165056) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1630363545429098570) (lf 6272559594774731063308) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7527046286980976582794) (lf 918820090991050759) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 8855392013067104190508) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670284) (lf 16107044964) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507057660081) (lf 7231889370199221420052) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46732801122309) (lf 14228217940) (lf 46732801122309) (lf 46732801122309)) (node (lf 99517816152213) (lf 8265060178308352278580) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 1080981565830021206) (lf 6510288981) (lf 6510288981)) (node (lf 25502318652) (lf 8191291207615796346916) (lf 25502318652) (lf 25502318652))) (node (node (lf 990879889489035404) (lf 9150359765465805717532) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362575921) (lf 918834385582129206) (lf 4362575921) (lf 4362575921)) (node (lf 1013431976446263456) (lf 7969624018563054534664) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391789))) (node (node (node (lf 4630585349) (lf 3391851) (lf 4630585349) (lf 4630585349)) (node (lf 96768164659336) (lf 9150395803058917769260) (lf 96768164659336) (lf 96768164659336)) (node (lf 121509793849485) (lf 8855446067257749012544) (lf 121509793849485) (lf 121509793849485)) (node (lf 1071985919098699946) (lf 8191029985643268849676) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695889) (lf 1008900880973791243) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 8855446056262632734764) (lf 16040583343) (lf 16040583343)) (node (lf 963886882651390098) (lf 8855401037858544992332) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023669) (lf 8781370837496880168982) (lf 2023669) (lf 2023669))) (node (node (lf 5838921751) (lf 16107233392) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 963869283015376948) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224275482) (lf 1035951066443415642) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260675) (lf 7969849220534656024624) (lf 3260675) (lf 3260675))) (node (node (lf 6509830173) (lf 819740900799725596) (lf 6509830173) (lf 6509830173)) (node (lf 15235326147) (lf 8634040096878999814198) (lf 15235326147) (lf 15235326147)) (node (lf 13134604253569890156580) (lf 7305586267904576503816) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3277119))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (node (lf 15772016811) (lf 7896071249239915102252) (lf 15772016811) (lf 15772016811)) (node (lf 5302214727) (lf 126457528238156) (lf 5302214727) (lf 5302214727)) (node (lf 7449960527) (lf 8191093036038052151308) (lf 7449960527) (lf 7449960527))) (node (node (lf 5436219409) (lf 1053941277911760948) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607917) (lf 7896026217641687826484) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775721031) (lf 8855491109851092566092) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040053) (lf 8781532967083465801750) (lf 2040053) (lf 2040053))) (node (node (lf 270357) (lf 117656804606038) (lf 270357) (lf 270357)) (node (lf 991297) (lf 1035926877187637300) (lf 991297) (lf 991297)) (node (lf 53332690001951) (lf 1080987063388242016) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 8191327260602071187536) (lf 3211535) (lf 3211535))) (node (node (lf 2885984291) (lf 123155772080156) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 1116992771199893558) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 6494001586253917896712) (lf 131407277777063) (lf 131407277777063)) (lf 3195211))) (node (node (node (lf 1269899) (lf 3441021) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 131952938975276) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 128657222615126) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 7674755338759085572108) (lf 1974385) (lf 1974385))) (node (node (lf 82814444134824463330082835) (lf 105559156588551) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12148170899) (lf 8633941016587685855284) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 8634085149367948017748) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130743) (lf 7969849211738563002400) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478020867438799962132) (lf 131948912345099) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094009373) (lf 8486367065097252634678) (lf 4094009373) (lf 4094009373)) (node (lf 53332287299617) (lf 9150666053121420951658) (lf 53332287299617) (lf 53332287299617)) (lf 3490077)) (node (node (lf 10773348923200854310916) (lf 9150539909450900865052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 963883583311200390) (lf 7822338327135587500096) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908841) (lf 8191246156226359771144) (lf 1908841) (lf 1908841)) (lf 3473749))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 1053928081825939484) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 8486421113790339317824) (lf 1663051) (lf 1663051)) (node (lf 1621357445551800420) (lf 8191291192222633558024) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 8265060173910305767468) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632502292496) (lf 15435874394) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1657386792662138960) (lf 8781695091172493295628) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10403111059) (lf 1053947873035026443) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 117659824472116) (lf 1466515) (lf 1466515)) (node (lf 9076770979996205891734) (lf 1080980466318475348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 8781650066171335786528) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 6715389547731715719196) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575607) (lf 116560447045686) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401054597152) (lf 999910175803162698) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162407))) (node (node (node (lf 1597575) (lf 3424613) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 7084360466799689891884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 8855401031261475225664) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407546245291) (lf 7453151215494289850380) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 253963) (lf 1053928081825431563) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 8634040091381441675308) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 131957099724906) (lf 1728595) (lf 1728595)) (node (lf 1085498367650955440) (lf 8781650059574266019860) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 117108525670533) (lf 15033491552) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 9150503893848021368884) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 8855446079352376918102) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986864223) (lf 7453376409769309945894) (lf 7986864223) (lf 7986864223))) (node (node (lf 2080595991) (lf 7822230220953321111580) (lf 2080595991) (lf 2080595991)) (node (lf 12953567408) (lf 7896161326730020814902) (lf 12953567408) (lf 12953567408)) (node (lf 7181492323) (lf 6493920521460625080328) (lf 7181492323) (lf 7181492323)) (lf 3211569))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 127555161325704) (lf 7896026213243641315372) (lf 127555161325704) (lf 127555161325704)) (node (lf 8707854109071898132676) (lf 1116998268758032448) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177901) (lf 7674539165976971395084) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695919) (lf 12080021515) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 1116987273641754668) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308434414017740820) (lf 1053954470105006156) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023635) (lf 7969741119849947774998) (lf 2023635) (lf 2023635))) (node (node (lf 963870385950048390) (lf 16644137080) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1107989974220062870) (lf 1008905279020679220) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305037) (lf 128649974808666) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 8781650082664010203198) (lf 3514795) (lf 3514795))) (node (node (lf 106113677893777) (lf 864776896402423836) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 1035927976699183158) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 8559964864919107715080) (lf 57731273252903) (lf 57731273252903)) (lf 3547567))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8633941012189639344172) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 14227816532) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090799) (lf 7305676342096147333132) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805715081) (lf 1116991671687872523) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607889) (lf 8633895980591412068404) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151126) (lf 8486466160781729382484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 8191291199919214952470) (lf 8121147495) (lf 8121147495))) (node (node (lf 729121) (lf 6711623691) (lf 729121) (lf 729121)) (node (lf 12013887643) (lf 8855473082258443518004) (lf 12013887643) (lf 12013887643)) (node (lf 6376087583) (lf 8855491120846208843872) (lf 6376087583) (lf 6376087583)) (lf 3522835)) (node (node (lf 12013838499) (lf 136349911810076) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 9150666024534118629430) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 8191102041038283653128) (lf 127008828350631) (lf 127008828350631)) (lf 3440973)))) (node (node (node (node (lf 286731) (lf 3473755) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 8634085118581622439964) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385788735498) (lf 7896161332227578953792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145191) (lf 8781650052977196253192) (lf 16175145191) (lf 16175145191))) (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 9150503889449974857772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085573325) (lf 15033204832) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192107241) (lf 7674521155976508391444) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 1116998268757737483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187605) (lf 126455917625396) (lf 3557187605) (lf 3557187605)) (node (lf 53332287348821) (lf 8855491114249139077204) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456473) (lf 8560081973902582349860) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88521223348365) (lf 7822194192156302082076) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565935550638) (lf 12214632502) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709890961617) (lf 5903588682303826657288) (lf 123709890961617) (lf 123709890961617)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 11879637129) (lf 7896017206044386557996) (lf 11879637129) (lf 11879637129)) (node (lf 1495239061920104460) (lf 1035933474257322048) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411962027) (lf 8559955859918876213260) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385055) (lf 864785690750451723) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 94564711612460) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 954875277900152908) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 7010483406417541988374) (lf 974947) (lf 974947))) (node (node (lf 954848892909928580) (lf 1138788) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691307031) (lf 954862083760619572) (lf 3691307031) (lf 3691307031)) (node (lf 136354006221012) (lf 1080981565830103126) (lf 136354006221012) (lf 136354006221012)) (node (lf 210014640521278) (lf 8560226090190170095654) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6375596055) (lf 810733701544968220) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 8486457137089800208438) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 5682272789415183171592) (lf 15504007331) (lf 15504007331)) (lf 3277107))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 8486322023603420708908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 9150639008433912496192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929895) (lf 6272613637970259607564) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473613) (lf 954862086109429812) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 8855491092258906521644) (lf 12953460911) (lf 12953460911)) (node (lf 121510330671253) (lf 8486511192379956658252) (lf 121510330671253) (lf 121510330671253)) (node (lf 1728691) (lf 7969849206241004863510) (lf 1728691) (lf 1728691))) (node (node (lf 2214780937) (lf 1008922873824018516) (lf 2214780937) (lf 2214780937)) (node (lf 8120623157) (lf 1080962874132348980) (lf 8120623157) (lf 8120623157)) (node (lf 14832738461) (lf 1080990361923141722) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 8560199086184591867974) (lf 3293449) (lf 3293449))) (node (node (lf 105563922071696) (lf 8633941003393546321948) (lf 105563922071696) (lf 105563922071696)) (node (lf 55531042086981) (lf 1008906378800791606) (lf 55531042086981) (lf 55531042086981)) (node (lf 65427854647335) (lf 7231844327605877866504) (lf 65427854647335) (lf 65427854647335)) (lf 3162439))) (node (node (node (lf 79174032212100) (lf 3473785) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538393350181) (lf 116559775957036) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040730831) (lf 128657088397396) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994799) (lf 8560054939110678544396) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14027071633) (lf 12214255627) (lf 14027071633) (lf 14027071633)) (node (lf 3557187619) (lf 7527136372163099492404) (lf 3557187619) (lf 3557187619)) (node (lf 122610110881943) (lf 1008922871206723668) (lf 122610110881943) (lf 122610110881943)) (node (lf 974935) (lf 8560289131788860375062) (lf 974935) (lf 974935))) (node (node (lf 10404368998033136959498) (lf 136347495645191) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11946770586) (lf 9150666023434607001652) (lf 11946770586) (lf 11946770586)) (node (lf 15034212566) (lf 1080990361923141732) (lf 15034212566) (lf 15034212566)) (lf 3195163)) (node (node (lf 15235113123) (lf 9150503880653881835548) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504384708614) (lf 12885639232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805189808295) (lf 7305703361494888349704) (lf 135805189808295) (lf 135805189808295)) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 1053928081826021404) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206509461699) (lf 8486457142587358347328) (lf 129206509461699) (lf 129206509461699)) (node (lf 1925227) (lf 5903624713299868942348) (lf 1925227) (lf 1925227))) (node (node (lf 6346382602072256233604) (lf 774704900767711243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 954857685714108460) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 136354475212896) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 7305649324896429572116) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5704491029) (lf 13691347020) (lf 5704491029) (lf 5704491029)) (node (lf 3557072917) (lf 7822338320538517733428) (lf 3557072917) (lf 3557072917)) (node (lf 6510288983) (lf 117654455795798) (lf 6510288983) (lf 6510288983)) (node (lf 1121531563521933528) (lf 8781532974780047196196) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 990879889489084564) (lf 8486276978811053899804) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362592305) (lf 136351656640566) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714764496) (lf 7231754255613330292744) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3244331))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 15637815461) (lf 8486313016404165951532) (lf 15637815461) (lf 15637815461)) (node (lf 130306155323595) (lf 1008911876358930496) (lf 130306155323595) (lf 130306155323595)) (node (lf 1071986469458690218) (lf 7453160222693544607756) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187979) (lf 954857684640038923) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 1008900881242652716) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 963882477154910284) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 7969714098252183502870) (lf 811059) (lf 811059))) (node (node (lf 954862087519248516) (lf 15704580202) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015642742935) (lf 9150539922645040398388) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 9150639020528540401750) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 7674755355251759988778) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293663) (lf 9150395794262824747036) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 963870381855916086) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 6493929528659879837704) (lf 57731139018789) (lf 57731139018789)) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234467) (lf 105564659515436) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 13690945612) (lf 5436465223) (lf 5436465223)) (node (lf 7584210991) (lf 7231862344203410636812) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957257) (lf 1008905279020367883) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 100067638165556) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 1053954470105088076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958565) (lf 7453367393773962166294) (lf 958565) (lf 958565))) (node (node (lf 5972877321) (lf 1053958870097805396) (lf 5972877321) (lf 5972877321)) (node (lf 532533) (lf 8634085131775761973300) (lf 532533) (lf 532533)) (node (lf 6510338139) (lf 1117024657037197402) (lf 6510338139) (lf 6510338139)) (node (lf 3244301) (lf 8781650087062056714310) (lf 3244301) (lf 3244301))) (node (node (lf 123158188531856) (lf 116558702215196) (lf 123158188531856) (lf 123158188531856)) (node (lf 117111747289283) (lf 1035927976699265078) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643271) (lf 8560009900915381501960) (lf 128108608643271) (lf 128108608643271)) (lf 3293511))) (node (node (node (lf 352267) (lf 3375485) (lf 352267) (lf 352267)) (node (lf 11068316684945203691532) (lf 11543543852) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14966972615) (lf 123159664394326) (lf 14966972615) (lf 14966972615)) (node (lf 1080995317913600174) (lf 7453340366678639755276) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 3422724115) (lf 12885426187) (lf 3422724115) (lf 3422724115)) (node (lf 12282405043) (lf 8265006135112823734324) (lf 12282405043) (lf 12282405043)) (node (lf 122609976631447) (lf 1080980466318393428) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 8191327230915257237530) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025429) (lf 1053965467167572064) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362575901) (lf 864791190053584950) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 1117024657037197412) (lf 1843297) (lf 1843297)) (lf 3326235)) (node (node (lf 55528894341157) (lf 8486457122796149047324) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486173379) (lf 128655746220096) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076843046387410583718) (lf 7674728314962298044424) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 12282355879) (lf 8855491083462813499420) (lf 12282355879) (lf 12282355879)) (node (lf 1053954476615417994) (lf 963875879414054976) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1630363545429098538) (lf 6493920523659648335884) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046286980775231620) (lf 918820090991050763) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 9150539918246993887276) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 16643981412) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132506789224625) (lf 7453250299084138692628) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99516339626131) (lf 14362402902) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566751396) (lf 918833286741590068) (lf 134152566751396) (lf 134152566751396)) (node (lf 8120901717) (lf 1117010363385856086) (lf 8120901717) (lf 8120901717)) (node (lf 2007277) (lf 8560289139485441769508) (lf 2007277) (lf 2007277))) (node (node (lf 2214846491) (lf 6715425576528734748700) (lf 2214846491) (lf 2214846491)) (node (lf 4362477601) (lf 8265060179407863906358) (lf 4362477601) (lf 4362477601)) (node (lf 1013430876934635680) (lf 5534689829625983565832) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3457325))) (node (node (node (lf 4630618117) (lf 3441003) (lf 4630618117) (lf 4630618117)) (node (lf 127555161342116) (lf 7084369473998944649260) (lf 127555161342116) (lf 127555161342116)) (node (lf 121510062301381) (lf 9150593972437638709312) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177963) (lf 5903651734897633214476) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433739) (lf 94564711235595) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 9150593961442522431532) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9150548943038434689100) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 7969732112650693017622) (lf 2007267) (lf 2007267))) (node (node (lf 84023517546408279781031942) (lf 16107044875) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855784546461073558) (lf 8486466143189543338036) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558297154224209946) (lf 1053965465221333082) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3318163) (lf 8191327243009885143088) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293661) (lf 8486322014807327686684) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 8855401025763917086774) (lf 13624729795) (lf 13624729795)) (node (lf 13134604255219358924836) (lf 7453160220494521352200) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3309887))) (node (node (node (lf 319495) (lf 3473779) (lf 319495) (lf 319495)) (node (lf 8633859947400709554314) (lf 864785692495446060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 128656551526476) (lf 6375989323) (lf 6375989323)) (node (lf 7449960495) (lf 8560027917512914272268) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731940489) (lf 1053941275965161483) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 819754094268170292) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 9150639015030982262860) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007253) (lf 7969885235038023893014) (lf 2007253) (lf 2007253))) (node (node (lf 172041) (lf 1053959969609433174) (lf 172041) (lf 172041)) (node (lf 1405189058732671028) (lf 1053941275965554740) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 6510338127) (lf 1117015860944076896) (lf 6510338127) (lf 6510338127)) (node (lf 3244303) (lf 8781650092559614853200) (lf 3244303) (lf 3244303))) (node (node (lf 2886000675) (lf 10469802012) (lf 2886000675) (lf 2886000675)) (node (lf 112163408068740) (lf 8634112154473037873206) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805324288199) (lf 7231871349203642138632) (lf 135805324288199) (lf 135805324288199)) (lf 3244363))) (node (node (node (lf 1400971) (lf 3473789) (lf 1400971) (lf 1400971)) (node (lf 130304007577771) (lf 136350985551916) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 131955757547606) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 8191264172823892541452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 105559156588555) (lf 10134659219) (lf 10134659219)) (node (lf 1499315) (lf 8855301945472603127860) (lf 1499315) (lf 1499315)) (node (lf 135804116066455) (lf 8855446078252865290324) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 8191237162221244547104) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478020867438799962124) (lf 136348770959460) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564735) (lf 8633941017687197483062) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 666609718516678668) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522845)) (node (node (lf 10773348927598900822020) (lf 9150548916650155622428) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035941177349128326) (lf 7896125303430559924288) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243941) (lf 8781541966586139164680) (lf 62129454243941) (lf 62129454243941)) (lf 3490133))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 286725) (lf 286725)) (node (lf 12148056197) (lf 1080949679992815644) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 8633995066380284166208) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361843598311524) (lf 8191327221019652587528) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 918828888695078956) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226540220432) (lf 15704342618) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1657386792662138928) (lf 5903633724897170210836) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013723795) (lf 1080969471201902599) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 12080332852) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 1117009263874310228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147481) (lf 7231889378995314442276) (lf 8121147481) (lf 8121147481))) (node (node (lf 121506840682651) (lf 7084324429206577840156) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575599) (lf 117659958689846) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179345) (lf 1103512765488545886) (lf 123710025179345) (lf 123710025179345)) (lf 3211559))) (node (node (node (lf 1204363) (lf 3457381) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 98967589650476) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 9150548936441364922432) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900334283) (lf 7674512144379207122956) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 385035) (lf 1116978477548142603) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 8855401020266358947884) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 136355146301546) (lf 5839167571) (lf 5839167571)) (node (lf 1085497268139327664) (lf 5903651740395191353366) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 117110136348821) (lf 15033171979) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309043) (lf 7896161325630509187124) (lf 4228309043) (lf 4228309043)) (node (lf 136904298930389) (lf 9150593984532266614870) (lf 136904298930389) (lf 136904298930389)) (node (lf 7449862207) (lf 8560199068592405823526) (lf 7449862207) (lf 7449862207))) (node (node (lf 4228112411) (lf 7896017197248293535772) (lf 4228112411) (lf 4228112411)) (node (lf 12953567392) (lf 954863182601158710) (lf 12953567392) (lf 12953567392)) (node (lf 7181459491) (lf 7231790284410349322248) (lf 7181459491) (lf 7181459491)) (lf 3244337))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 819749696221659180) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 8855473088855513284672) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 8191048000041778364428) (lf 15906480301) (lf 15906480301))) (node (node (lf 927837190414745734) (lf 918833285130780679) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11216124835161333678096) (lf 8634112148975479734316) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12544308436063486509076) (lf 1080976068271882316) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023603) (lf 8191102048734865047574) (lf 2023603) (lf 2023603))) (node (node (lf 117659959222406) (lf 112156897542155) (lf 117659959222406) (lf 117659959222406)) (node (lf 9076653868811560468630) (lf 98962758123572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 131948912345178) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 7969930296323065118788) (lf 3178761) (lf 3178761))) (node (node (lf 123705863938193) (lf 8265006121918684200988) (lf 123705863938193) (lf 123705863938193)) (node (lf 8338874188302428700867) (lf 1053942375477100598) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 8781325793804024987656) (lf 56631493189671) (lf 56631493189671)) (lf 3178821))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 33538124898341) (lf 8855301941074556616748) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448523) (lf 123159530176596) (lf 14027448523) (lf 14027448523)) (node (lf 132507192058063) (lf 7453250294686092181516) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456905) (lf 1116991672963498036) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 8855256909476329340980) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610110882003) (lf 8634040113371674230868) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147479) (lf 8191327228716233981974) (lf 8121147479) (lf 8121147479))) (node (node (lf 729097) (lf 128649974726667) (lf 729097) (lf 729097)) (node (lf 12752142506) (lf 9150620987438333214772) (lf 12752142506) (lf 12752142506)) (node (lf 105784551419033653416149022) (lf 9150639026026098540640) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227927)) (node (node (lf 15235063971) (lf 918820091930968092) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 112163071557696) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941383) (lf 8781397851398063046664) (lf 135805726941383) (lf 135805726941383)) (lf 3457357)))) (node (node (node (node (lf 548875) (lf 3490139) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 8855446047466539712540) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455107) (lf 954868680159297600) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712016103) (lf 8781695088973470040072) (lf 16712016103) (lf 16712016103))) (node (node (lf 95118293049477) (lf 3539327) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 7896161321232462676012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178595533) (lf 126458870415456) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107217) (lf 7969669061156398088212) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 1116998270033264704) (lf 1220629) (lf 1220629)) (node (lf 33538661834773) (lf 128654940913716) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426882133) (lf 9150639019429028773972) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521933528) (lf 7305793448880598712356) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 121506840682645) (lf 774704903854850076) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 126456051843126) (lf 1581121) (lf 1581121)) (node (lf 123709890961569) (lf 6124949611188743929864) (lf 123709890961569) (lf 123709890961569)) (lf 3326247))) (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 15637815463) (lf 810742496966901804) (lf 15637815463) (lf 15637815463)) (node (lf 1495237412451287052) (lf 1053947873035239488) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411765419) (lf 8781316788803793485836) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647199) (lf 11543830572) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 1053936877918961708) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 9150539935839179931724) (lf 5839151123) (lf 5839151123)) (node (lf 974931) (lf 7305631311597431685142) (lf 974931) (lf 974931))) (node (node (lf 954862087519248530) (lf 15436144742) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638307581975) (lf 8486457135990288580660) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007638) (lf 1117010363385938006) (lf 136354476007638) (lf 136354476007638)) (node (lf 210014103650366) (lf 8191327237512327004198) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 6375858207) (lf 8486313007608072929308) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 8634031089679745056822) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 5903633718300100444168) (lf 15772442819) (lf 15772442819)) (lf 3309875))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 8633895976193365557292) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8707854109071898083468) (lf 9150666030031676768320) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211051) (lf 7453205258689818394636) (lf 7584211051) (lf 7584211051))) (node (node (lf 5435957261) (lf 963869285364187188) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 9150638997438796218412) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834406084) (lf 8634085144969901506636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1108019663920054450) (lf 8191210135125922136086) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 270359) (lf 1008922871206674443) (lf 270359) (lf 270359)) (node (lf 532535) (lf 1116991671688183860) (lf 532535) (lf 532535)) (node (lf 1008927826794610844) (lf 1117019159478976602) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3326217) (lf 8781560015069509140550) (lf 3326217) (lf 3326217))) (node (node (lf 123156108116112) (lf 8855301932278463594524) (lf 123156108116112) (lf 123156108116112)) (node (lf 55531042021381) (lf 8634085132875273601078) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118798918) (lf 7674566185375712411656) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211591))) (node (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 117659287601196) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 131955623329876) (lf 13893198023) (lf 13893198023)) (node (lf 1080995317913796814) (lf 8781415867995595816972) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14027202705) (lf 1035927978913873974) (lf 14027202705) (lf 14027202705)) (node (lf 3557187603) (lf 7822284277342989189172) (lf 3557187603) (lf 3557187603)) (node (lf 135804250415303) (lf 116554944168020) (lf 135804250415303) (lf 135804250415303)) (node (lf 974903) (lf 8781650060673777647638) (lf 974903) (lf 974903))) (node (node (lf 10537361555) (lf 136348502523994) (lf 10537361555) (lf 10537361555)) (node (lf 104465551409306) (lf 105565330604086) (lf 104465551409306) (lf 104465551409306)) (node (lf 15034212558) (lf 1117019159478976612) (lf 15034212558) (lf 15034212558)) (lf 3244315)) (node (node (lf 8338730055520019054755) (lf 954848888949997596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504854511622) (lf 123158187999296) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076870068535266394310) (lf 7674638242969750470664) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 1080949679992897564) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 927853687049044106) (lf 8634031095177303195712) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076801099) (lf 6051198665889813790732) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7526974222789667537028) (lf 810733698323546119) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 8486457131592242069548) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 15435874404) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 7674584206371291693076) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5704687637) (lf 14228185172) (lf 5704687637) (lf 5704687637)) (node (lf 33538661720085) (lf 7896125296833490157620) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901719) (lf 1035945568885227606) (lf 8120901719) (lf 8120901719)) (node (lf 136905574121688) (lf 7969903257133114802212) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 990879889489084556) (lf 8633850931400998748188) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592289) (lf 7822338321638029361206) (lf 4362592289) (lf 4362592289)) (node (lf 1013431976714764448) (lf 7453115184498247565320) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309867))) (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 15637717129) (lf 8633886968994110799916) (lf 15637717129) (lf 15637717129)) (node (lf 114912724082829) (lf 8486511185782886891584) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986469458493610) (lf 7674521151578461880332) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187975) (lf 94564040146951) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 8486511174787770613804) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 8486466156383682871372) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 8191075027137100775446) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 15704342539) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 963869282344288308) (lf 135802505322663) (lf 135802505322663)) (node (lf 50033349713947) (lf 9150666042126304673878) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227907) (lf 8191264189316566958122) (lf 3227907) (lf 3227907))) (node (node (lf 2214830097) (lf 7084369465202851627036) (lf 2214830097) (lf 2214830097)) (node (lf 13624713411) (lf 8265105215404137693238) (lf 13624713411) (lf 13624713411)) (node (lf 13134604255219359170628) (lf 7010438362724686807048) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3227961))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 7527136367765052981292) (lf 15772000427) (lf 15772000427)) (node (lf 6376005711) (lf 123158993305676) (lf 6376005711) (lf 6376005711)) (node (lf 7449960551) (lf 7453223273088327909388) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288604689) (lf 98962757812235) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 7527091336166825705524) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834291348) (lf 1117004865827799116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 958549) (lf 7674728322658879438870) (lf 958549) (lf 958549))) (node (node (lf 729111) (lf 1053958868151468043) (lf 729111) (lf 729111)) (node (lf 8120705077) (lf 8855446060660679245876) (lf 8120705077) (lf 8120705077)) (node (lf 53332690034719) (lf 1035951066443448416) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293453) (lf 8781695123058330501190) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 117658213859356) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1053942375477182518) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726957799) (lf 8191093033839028895752) (lf 135805726957799) (lf 135805726957799)) (lf 3342663))) (node (node (node (lf 614411) (lf 3391869) (lf 614411) (lf 614411)) (node (lf 11068316686594672459788) (lf 126455380754476) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16040714439) (lf 14362116182) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317645164718) (lf 7453367388276404027404) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812127763) (lf 918839886160166976) (lf 1812127763) (lf 1812127763)) (node (lf 1482931) (lf 864790091213045812) (lf 1482931) (lf 1482931)) (node (lf 118211661586583) (lf 1117009263874228308) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 7453250305681208459296) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537051025421) (lf 1117015860944044043) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074925) (lf 8265006136212335362102) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018385) (lf 9150639029324633423974) (lf 53332690018385) (lf 53332690018385)) (lf 3375389)) (node (node (lf 55528894275589) (lf 8634031075386093895708) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023044291) (lf 131954281152576) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266164902) (lf 7969876220142187741192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 9150638988642703196188) (lf 15503581351) (lf 15503581351)) (node (lf 1053955576127045770) (lf 8265105220901695832128) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1630363545428901930) (lf 7010429357724455305228) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 139275) (lf 954848888546885643) (lf 139275) (lf 139275)) (node (lf 4228243499) (lf 963864884297777196) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360118928) (lf 128658296356966) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1085498367919587536) (lf 7231916391796985692180) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117108525670547) (lf 14362001419) (lf 117108525670547) (lf 117108525670547)) (node (lf 134152566751380) (lf 8486421107193269551156) (lf 134152566751380) (lf 134152566751380)) (node (lf 8120967257) (lf 1008923970986836054) (lf 8120967257) (lf 8120967257)) (node (lf 2007261) (lf 8781650068370359042084) (lf 2007261) (lf 2007261))) (node (node (lf 2214846487) (lf 7084360458003596869660) (lf 2214846487) (lf 2214846487)) (node (lf 11806208975238779502624) (lf 918834386253217846) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1859683) (lf 5903624711100845686792) (lf 1859683) (lf 1859683)) (lf 3506477))) (node (node (node (lf 4630814725) (lf 3457387) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881714614408) (lf 100067101294636) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 130306155323589) (lf 1035933474257403968) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 6272586616372495335436) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695883) (lf 1053936880133685292) (lf 1695883) (lf 1695883)) (node (lf 62126769446957) (lf 1035922479141126188) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 1008918473160212556) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 8191093041535610290198) (lf 2007251) (lf 2007251))) (node (node (lf 118209782145171) (lf 16107266160) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161190) (lf 8634040095779488186420) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558295504352788506) (lf 1080987063388209242) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 8781650074967428808752) (lf 3350935) (lf 3350935))) (node (node (lf 6509830161) (lf 8855256896282189807644) (lf 6509830161) (lf 6509830161)) (node (lf 14161600707) (lf 9150548930943806783542) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 7674521149379438624776) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 581639) (lf 3506547) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 8265006130714777223212) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 131955086458956) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 6272640659568023879692) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 1053941278180196404) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 8264961099116549947444) (lf 12953460881) (lf 12953460881)) (node (lf 52232641470535) (lf 963886874530332756) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007221) (lf 8191246163922941165590) (lf 2007221) (lf 2007221))) (node (node (lf 729109) (lf 1117010364392734806) (lf 729109) (lf 729109)) (node (lf 12819259563) (lf 1080962874132430900) (lf 12819259563) (lf 12819259563)) (node (lf 6510338079) (lf 8634112177562782056544) (lf 6510338079) (lf 6510338079)) (node (lf 3260687) (lf 8781695128555888640080) (lf 3260687) (lf 3260687))) (node (node (lf 3422904355) (lf 126454307012636) (lf 3422904355) (lf 3422904355)) (node (lf 116561454579844) (lf 9150620988537844842550) (lf 116561454579844) (lf 116561454579844)) (node (lf 128108608413863) (lf 7305658325498614562824) (lf 128108608413863) (lf 128108608413863)) (lf 3342667))) (node (node (node (lf 1663115) (lf 3506557) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 7822338316140471222316) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 136353804124246) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 8560199054298754662412) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 105559827677191) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 9150449850652492824628) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 9150593983432754987092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 8191291205416773091360) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478020865789331144716) (lf 1117021359509012586) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592311) (lf 8855301946572114755638) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315872) (lf 1103463281961631756) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277089)) (node (node (lf 11611185315) (lf 1008892084881145884) (lf 11611185315) (lf 11611185315)) (node (lf 1035945575395639430) (lf 918839883140268096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755045) (lf 7674755336560062316552) (lf 66527500755045) (lf 66527500755045)) (lf 3359063))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (node (lf 810742502000967812) (lf 1116978477548650524) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99739700883462732043010058) (lf 8855355995265201438784) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1621361844068098150) (lf 8560262102494514708488) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 8486421102795223040044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461298487312) (lf 16107044954) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1657386792661942320) (lf 6124994653782087483412) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161207443) (lf 1080969472745799744) (lf 14161207443) (lf 14161207443)) (node (lf 4094074931) (lf 123157382692916) (lf 4094074931) (lf 4094074931)) (node (lf 9076798001593970114710) (lf 8855473099850629562452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121032793) (lf 7453250307880231714852) (lf 8121032793) (lf 8121032793))) (node (node (lf 86322065875085) (lf 94568469331996) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 12214550582) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025179297) (lf 5460866824533992112136) (lf 123710025179297) (lf 123710025179297)) (lf 3227943))) (node (node (node (lf 1335435) (lf 3506533) (lf 1335435) (lf 1335435)) (node (lf 11208532105) (lf 7527082324569524437036) (lf 11208532105) (lf 11208532105)) (node (lf 44535388872717) (lf 1008911876090445888) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900137643) (lf 7969660049559096819724) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 647179) (lf 810742499986800684) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 9150548925446248644652) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 136355548954736) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 6125039690877872898070) (lf 974965) (lf 974965))) (node (node (lf 117110136283269) (lf 1106020) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309031) (lf 954862083089530932) (lf 4228309031) (lf 4228309031)) (node (lf 123159866687700) (lf 1035945568885309526) (lf 123159866687700) (lf 123159866687700)) (node (lf 210014640652382) (lf 8781559997477323096102) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6375596059) (lf 810733700873879580) (lf 6375596059) (lf 6375596059)) (node (lf 106115624206496) (lf 8265096208204882935862) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772475619) (lf 7674512142180183867400) (lf 15772475619) (lf 15772475619)) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 58827026571307) (lf 8264961094718503436332) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707800064226900869260) (lf 9150620994035402981440) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994218401956012) (lf 8559982881516640485388) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1187857) (lf 918833285130780683) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333661712) (lf 8855473077860397006892) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 121510599237781) (lf 1117004865827717196) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859795) (lf 8781397859094644441110) (lf 1859795) (lf 1859795))) (node (node (lf 2214780949) (lf 1080976068271767559) (lf 2214780949) (lf 2214780949)) (node (lf 4362526773) (lf 1035926877187555380) (lf 4362526773) (lf 4362526773)) (node (lf 14832804045) (lf 136347495727194) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 8191327254005001420868) (lf 3211529) (lf 3211529))) (node (node (lf 123708011454621) (lf 864776897073512476) (lf 123708011454621) (lf 123708011454621)) (node (lf 1613893) (lf 1080963973643976758) (lf 1613893) (lf 1613893)) (node (lf 65428391780423) (lf 6125039683181291503624) (lf 65428391780423) (lf 65428391780423)) (lf 3195205))) (node (node (node (lf 1188959098322862084) (lf 3424633) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 9150449846254446313516) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 14227898452) (lf 14027448519) (lf 14027448519)) (node (lf 132507192058031) (lf 7674611223571009454092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940553) (lf 12214255623) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 9150404814656219037748) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 8855401042256591503444) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147447) (lf 8560262110191096102934) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 131950455947354) (lf 1269787) (lf 1269787)) (node (lf 12752142490) (lf 8855491096656953032756) (lf 12752142490) (lf 12752142490)) (node (lf 123710025162959) (lf 9150666047623862812768) (lf 123710025162959) (lf 123710025162959)) (lf 3277079)) (node (node (lf 11476983971) (lf 8633995046589074866204) (lf 11476983971) (lf 11476983971)) (node (lf 12027664488512300269574) (lf 116561118134336) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805726941351) (lf 7453250292487068925960) (lf 135805726941351) (lf 135805726941351)) (lf 3490125)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 9150593952646429409308) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129206509478091) (lf 8265096213702441074752) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081641) (lf 5534689831825006821388) (lf 16712081641) (lf 16712081641))) (node (node (lf 112710479093893) (lf 1105931) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693858444) (lf 954857685043019820) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353743) (lf 128657893703776) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107185) (lf 8781325800401094754324) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801122323) (lf 13691314252) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094074917) (lf 131953475846196) (lf 4094074917) (lf 4094074917)) (node (lf 5973401685) (lf 9150666041026793046100) (lf 5973401685) (lf 5973401685)) (node (lf 136905708437736) (lf 7674728330355460833316) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 121506572181645) (lf 8264916049926136627228) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592317) (lf 128655075131446) (lf 4362592317) (lf 4362592317)) (node (lf 123709890896033) (lf 6272523563778688778248) (lf 123709890896033) (lf 123709890896033)) (lf 3162411))) (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 15637733513) (lf 8264952087519248678956) (lf 15637733513) (lf 15637733513)) (node (lf 114912724082885) (lf 1080969471202115648) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207851638955) (lf 5903633720499123699724) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647215) (lf 11543085067) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 1080958476085837868) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 963882476483821644) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 7453205264187376533526) (lf 974899) (lf 974899))) (node (node (lf 954862087049461892) (lf 15435874315) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642841239) (lf 8634031088580233429044) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007636) (lf 9150621006130030886998) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162371) (lf 8560262118987189125158) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 8633886960198017777692) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 8855392018564662329398) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 6124994647185017716744) (lf 15772442787) (lf 15772442787)) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 8855256905078282829868) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 116561923440716) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 8191075021639542636556) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731785) (lf 98965106933812) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607919) (lf 9150666019036560490540) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002018649834406036) (lf 9150593979034708475980) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 8781505945485701529622) (lf 2007157) (lf 2007157))) (node (node (lf 5972959255) (lf 116554944118795) (lf 5972959255) (lf 5972959255)) (node (lf 8120705079) (lf 1008905279289163828) (lf 8120705079) (lf 8120705079)) (node (lf 1826911) (lf 1080992560946430042) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 8191291226307494019142) (lf 3178765) (lf 3178765))) (node (node (lf 123158188531868) (lf 9150449837458353291292) (lf 123158188531868) (lf 123158188531868)) (node (lf 11953868503918561476612) (lf 8855446061760190873654) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 108203214782563847118798886) (lf 7969714090555602108424) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227975))) (node (node (node (lf 106507) (lf 3187075) (lf 106507) (lf 106507)) (node (lf 33538124849165) (lf 11543461932) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972619) (lf 136353669906516) (lf 14966972619) (lf 14966972619)) (node (lf 1080995317913796782) (lf 7453277316283856453644) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7674638256168252833928) (lf 1080963975187660854) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691405331) (lf 7896071253637961613364) (lf 3691405331) (lf 3691405331)) (node (lf 119311441649815) (lf 1035944469373599828) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 7969732114849716273178) (lf 7986798679) (lf 7986798679))) (node (node (lf 85772310036618) (lf 136347495645195) (lf 85772310036618) (lf 85772310036618)) (node (lf 4362575925) (lf 7527136373262611120182) (lf 4362575925) (lf 4362575925)) (node (lf 123160269340878) (lf 1080992560946430052) (lf 123160269340878) (lf 123160269340878)) (lf 3277083)) (node (node (lf 1351717) (lf 8265096193911231774748) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 12885721152) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394278) (lf 8781442887394336833544) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1116978477548732444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634004080183119200394) (lf 8855392024062220468288) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076604459) (lf 6124985642184786214924) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046280383705464964) (lf 819740897712504843) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 8634031084182186917932) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 15704342628) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856689) (lf 8191093040436098662420) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46732801187861) (lf 14227767307) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 918833286070501428) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769429) (lf 1053959967663145046) (lf 66526963769429) (lf 66526963769429)) (node (lf 958525) (lf 7969930278730879074340) (lf 958525) (lf 958525))) (node (node (lf 990878240020267148) (lf 8855211860285916020764) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356162593) (lf 7896125297933001785398) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714698912) (lf 7674476113383164837896) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375405))) (node (node (node (lf 2483101701) (lf 3359083) (lf 2483101701) (lf 2483101701)) (node (lf 15637815433) (lf 8855247897879028072492) (lf 15637815433) (lf 15637815433)) (node (lf 121509793849541) (lf 8634085138372831739968) (lf 121509793849541) (lf 121509793849541)) (node (lf 1062978719843958954) (lf 7969669056758351577100) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433745) (lf 94564040146955) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 8634085127377715462188) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 8634040108973627719756) (lf 14430134419) (lf 14430134419)) (node (lf 13651122103079349665842) (lf 8560009908611962896406) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3691241495) (lf 15704612970) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322647) (lf 8265105214304626065460) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275530) (lf 123152013983834) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3252619) (lf 8191327239711350259754) (lf 3252619) (lf 3252619))) (node (node (lf 4362346525) (lf 100066027552796) (lf 4362346525) (lf 4362346525)) (node (lf 14161584323) (lf 963870382527004726) (lf 14161584323) (lf 14161584323)) (node (lf 13134604255219359170596) (lf 7231799291609604079624) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3244351))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (node (lf 11745452195) (lf 7822284272944942678060) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 13691027532) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833871) (lf 7969732107153134878732) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5436088337) (lf 98965375451188) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 7822239241346715402292) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 9150621000632472748108) (lf 1761367) (lf 1761367)) (node (lf 958517) (lf 8191237156723686408214) (lf 958517) (lf 958517))) (node (node (lf 2214764553) (lf 1117009263874179083) (lf 2214764553) (lf 2214764553)) (node (lf 991285) (lf 9150593965840568942644) (lf 991285) (lf 991285)) (node (lf 6510338135) (lf 1053965465221365856) (lf 6510338135) (lf 6510338135)) (node (lf 3162383) (lf 8781695125257353756746) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 10469720092) (lf 2617548835) (lf 2617548835)) (node (lf 116561924366530) (lf 1080963973644058678) (lf 116561924366530) (lf 116561924366530)) (node (lf 131407277777095) (lf 6272640657369000624136) (lf 131407277777095) (lf 131407277777095)) (lf 3162443))) (node (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 128654404042796) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 126458199326806) (lf 16040845519) (lf 16040845519)) (node (lf 1076488969238724782) (lf 7453376395475658784780) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3422773267) (lf 954868683179196480) (lf 3422773267) (lf 3422773267)) (node (lf 12148170915) (lf 8486367063997741006900) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 8486511196778003169364) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 7969786161343779700768) (lf 16712130775) (lf 16712130775))) (node (node (lf 10477894764999764770828) (lf 128649974808587) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4094074909) (lf 864791190724673590) (lf 4094074909) (lf 4094074909)) (node (lf 53332689952801) (lf 9150666050922397696102) (lf 53332689952801) (lf 53332689952801)) (lf 3473693)) (node (node (lf 10773132750418740527108) (lf 8855392004271011168284) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023109831) (lf 136352327729216) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 7969885227341442498568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 9150666010240467468316) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 963875880085143616) (lf 1679437) (lf 1679437)) (node (lf 1630361895557480490) (lf 7231790286609372577804) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253969) (lf 85768618082315) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 8265105209906579554348) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670224) (lf 131956831289446) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919587504) (lf 8191237155624174780436) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117110136283283) (lf 14362435670) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 8633995059783214399540) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622509781) (lf 8486511197877514797142) (lf 123709622509781) (lf 123709622509781)) (node (lf 1941725) (lf 7969849215037097885734) (lf 1941725) (lf 1941725))) (node (node (lf 4228128799) (lf 98966515908636) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 8633995060882726027318) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 6124985639985762959368) (lf 6913040483) (lf 6913040483)) (lf 3522861))) (node (node (node (lf 9463472261) (lf 3506539) (lf 9463472261) (lf 9463472261)) (node (lf 127554490237064) (lf 7527091331768779194412) (lf 127554490237064) (lf 127554490237064)) (node (lf 121510062301325) (lf 1053947873035321408) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726061) (lf 7231817308207136849932) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433735) (lf 864790093830291508) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 1053936877919043628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308436063486623812) (lf 112156897656908) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007219) (lf 7231871356900223533078) (lf 2007219) (lf 2007219))) (node (node (lf 100065692762246) (lf 16644104312) (lf 100065692762246) (lf 100065692762246)) (node (lf 1107989974220161174) (lf 8855401024664405458996) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12765570287405265141786) (lf 1117015860944044122) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3416479) (lf 8191246185913173721150) (lf 3416479) (lf 3416479))) (node (node (lf 6510092321) (lf 105563585773596) (lf 6510092321) (lf 6510092321)) (node (lf 15235342531) (lf 1008906378532306998) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 7969669054559328321544) (lf 61029942616135) (lf 61029942616135)) (lf 3408193))) (node (node (node (lf 1122439) (lf 3539315) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 864785693166534700) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 136353133035596) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090855) (lf 7453232280287582666764) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456909) (lf 1080962874132037643) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 819754094939258932) (lf 16174817457) (lf 16174817457)) (node (lf 52232641372183) (lf 8265105231896812109908) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 7674755344256643710998) (lf 2023543) (lf 2023543))) (node (node (lf 270345) (lf 123154362794074) (lf 270345) (lf 270345)) (node (lf 12819259547) (lf 1116991671688265780) (lf 12819259547) (lf 12819259547)) (node (lf 6376087639) (lf 8855473106447699329120) (lf 6376087639) (lf 6376087639)) (node (lf 3293455) (lf 8560289168072744091736) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 128653330300956) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 8855491097756464660534) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526599) (lf 7674593206973476683784) (lf 131407143526599) (lf 131407143526599)) (lf 3375437))) (node (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 7896125292435443646508) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 15033172058) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 8781559983183671934988) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 105562176782400) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 112162266251316) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 1035944469373681748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 8191327234213792120864) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478020867438799912972) (lf 1117021358502264843) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362592287) (lf 9150449851752004452406) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457250336) (lf 1103466580496564236) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195173)) (node (node (lf 12148056227) (lf 85768618590236) (lf 12148056227) (lf 12148056227)) (node (lf 1035945575865442438) (lf 8265060184905422045248) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66528037642343) (lf 7969903241739952013320) (lf 66528037642343) (lf 66528037642343)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p37039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c01683faa06b164424f47b78b0e0732200c06508011e1e150805b034a0e0481a878710c21eda868c55715391f763de87dc8ed321bc3b450cf945a2ac41aa8a5aa08f411c12650cd808a3e4a865c6ed1f09432615986768a6b14d47c2475d80863e4a058c75d0161431e0768467018943162558f8aa18703b4860c46901891d3e3a7808680d7031400b806aa17f19fc24250bd8b0e140a85dd04b0e8942e602b80750e76417285bc76b0f9942ae02b90aaa09f413c05850b5853640d2859c0ed21611f6643887d8a16301ec15380c4883301f420c4fd781d203123abc05701621d5c437874500ce001481b42db85b603123e5cfd70f950f6628f83d8883b01f420e50af80c60aa406250ad8c2a3e12855c2c51fb240d282ec45100ae4172854c05707d11d6e3ad80b0a14f02c43ab886f0fd6121281fd03f0161429624a80c48eb71d6c3a480668ec31d84058473780ae1cda851c75701614286058875710de1e8484fc39b058940de81b821090af21dc42b86b6a13b0e5c162509b8aee1222827d04f04291ee642387b88f2b20443ca509980c213ac0a047bb834a01c43dd47c990c21f223eac7bd0fa91eee1c081690f7620443b8474f8e9e02c23acc7590161425e156869ca12b12ac2a88538849301cc12447558f2a20443aa505f80ee037c13f905ea127044408a89f4a12306bc1d2504580c241123a1c7430ff5423e442880790ee201a433c86910cd1d7e3af80b0a11b200c40e888a8feb21dc3fa478f8f1e3f5c15f508b8dd6155c3955089854e0e8a843c03f01b63eaa816c0dd2059220644188812041421623580c4a10711dc2b650478162411c3c8508190de1e3a83fc38d058941f60ed85c9042d41ee43087868e9321843a4476580b202c43b2813aa0f303ac2c881d2a0ef0ed422650758f22415c1615073869229323a8c8710ea141c681882c29f0b1adc38c8f8510a941be834872aa0db1b44835d02120d31c647c28880a0cf3dd440f50659f8e16da43cc8790e31417e0248092a0a321c43c8504fa0a21e1a563c1c707511e2e02d905e8f0702c4042874f8eae21bc3a7473d8c9a2b1a39dc7d501621cf43b047318f061e2c398873b0e8a1f4c82747cf8eb602c239bc0b10eae1d6c39887370e8a1f3c827d04f00cd418e43087cea0c31e2c40887d2a0bf076c108505d87620fa282dc3b109be0fba82cc0411f59415e43887a2a0ab01f4829c46501891d963b2905190c21d6a3d3c73b0f4d413e00383e8a05b01dc0c5902c8edf211c3b75043a0861e0a826c86f0f051dae438876aa09721bc3e5504981621dac823c8710eb140fe81f875ea08b03ec09f47678ece211c3c4504390de1d12820c0d520653f0603e8fc0a07f083c81ec73b0f1540ee15a8340a073221441cc877107140de3c580b10e761d7a81ac1db041d40ce15f903181621e844378756a05f08cc1d4502d808e024a428c8890d0a1d063a08850a0571b8439490299eee1c22813c4730b251c4636d85210e213fc62a58ff08e871d0c43650258db61c827e2c2df1f89408e0dc857ca0431b84395501f8e121b4439f88648f5f21dc3d748758dba21d27e2c1af075121ce439871890eb0bcc18e457f8e3215fc7e28874a03b1be4805501b837e40662be9017902e1cfe39f88750e311c3636c870c83cb07940185015837e144c2be50118db212bc2909010a0271bb43955011824a133a807c57b201b1fd47e2c877102d1ec638c8fc50f61402e36c871090b3216435b4805892a1a823fbc8690fed1dd640288830ee9402636c86090dea1c3a803c7f3200b220c4025003900a220c431470d8c121c32800c1c70b353ffe35b880910d221627fec7f30ffb220c3fe4ffb86ce0da4180825a9ff321a43d84ff7874e3fd617182cf01893fce0f582b304b53fc60e1808903293fbe37985131fdb04e42714feb8d763e327f4c2af04b53f9e39386831102220c42644a190ce21a440c4499893202e425041e383c607841b54fe586ce0dac7f1c07b03c20ac412d44f189ee13c40854fe18a8207327efc543039914161dd85049fbb01f423683bb08390c6e36e831a9fb70b0c7ecc7831faf21bc3d04fd5817207327e9c7d11fa3211c3b34fcf8ba6176c3664fcd85ea0c6a7e5c0bd018200c27e4c6d30b763f1e38c88231f8b21a443c41e583c607943664fc380ca11b41fc4fc188de10727dfc6f70ad53ef602f80eb00d53eee34e86a5055a3ee623b80c49f6f150c2244fb58d821b1c2804fb38dea1c4a243c451090d3ec62a9857e9f5f038c0e64fad81c63eae02f806a9f5303ec0954fa78a8611327d2c6450e411c5636c87149f4716247d0c469093d141603e846d082913fe28286c309fd163e2c787209f3f140427f86fb1f393e4603e83b51f213e762338f9b80ca0ecc1fd4f9988ce127a7cbc58908d215b27cac05f08ce0fea7c9c05f01ce01aa7c8c42f08ca10527c7c46707f13e362a587209f1710147c4c5371f0f1c644028f85910621ca7c1c865104321dc4104f8184e23dfe38c879b10a621ea7bec6bd0c8a3dee2a187209ef3101429e4f7790c63dd644188809ee704240b74f71982e0dc454c4f6f86e60de45324f6d939a0dc44cb4f6b896212cc0184f43857a1a2279fcf431e7e17247904f6983ce0abc1114f678aa212ac29b4f65970a14445c44f63857a09c2384c6d10e11) (ReplayFast.packedGroup 6 0x46e637f833ea36f0b7c34f44d1895e13427bfcf7f04e546d642a91b3906e187a8d8c4af099d46be41a8796a35b1b7439051ab84aa0daa8d4c5090b25469e326861ca34b071c1d251a3906a1f7a8d0c5530a75467e253919d9012466e3fb84c0a3330b7c1d451978ef61c623f6c7c70fd946561009128a327189c39051918246134a8c7c83510e5463628b84c1097e04341e3918b833211340d7847b0b050b6e16482da838b07140625189824a0c7a8c3c11702f946163cf8272a3071454384518185b20ea28bfc2550c6545f612a8364a2f70bd41b2517985b21a828bbc1e104b545be03a806f22dd45d603a807322d145ce433883aa2e30b441d1516f88fe10aa8b6c817212215f28b5c469092e03128b4c5a10c3d459e09284cea2cb18fc3905163894e14f23bbc07100ea01bc0bb842b0fca1dda8b0c05b0fa6418c81e87cf001608428afc07508ba20728aec07701ba03127d3c419083a0ed47d347518ea21f328adc3b122b30fa485dd0bb00cd455e07590c0a2ab00e48a9c0d100cd45462d38630a29f15140cc514d9cfe172473b514b807e02528a4c103027d451e322844aa28b02e405b90e50b4e19ca8a1c67b0b7e19728a0c2e50d2608fa043c0cd0076109c043513f8e0e181a86cc25f03b241d281fc07100b60a840d2903e8bcb16bc86c45df8bbe179436650258a8e409289ec5490e4144ee27b8140a2730aac17243bd877e0ef4366513786b22fca89ac7d507cd411e039829d208d44ce072887aa087410c108513188ce0fea897c12f0a920652896c8090a6d44ae23a83faa1f343e4109512985e60c6a3d8c7b1062d449e3a687f10911449631e8636a2470c9c85a512180c2031234cc6990e41447e2c481d2a23b151c390511b87160bec1b551198556430a88bc12b026603fc18d51158cea19cc2d38636a2270eb41f351118cc20312887c4d7028144362de83faa217050401683f8a2131d140335107876e0f72882c13f00323eaa881c21100220fa2880c47721c943fe1d983f8a1fb0c8c10a432f866e0cbc36650fb852a170433e865c9f730ae47dc50f9a0c20fb287bc5a70be543d631d8636a1e713dc1fc50f188ce126a877c6950e4143b601783daa1d720743b087450faa019c00383e6a1d31b643904fdb852a170433e8fdb0421439e26f813aa1cb0ae433a50e3823607fc01850e18c6e16bc103475587661002041c7550105437e0158206a18f1f0438c50b9857242ae23a80c4a0eb0a4c83a824aa1530ae41c550a38056041418e8206a13b0ecc1ee509b8c7e0a2a3c7c07304be07643c7507d81d607321dbc3b9076e1b32142c2850e41416e8348726a09f03ac24d5037a07a1d2c0334fe18fce216a7efc0431f553dbe83d90b48687050437f833c86770cec36283429edb08547b1d06107d1220e3a480668f1f0a4c3c7474f80de1d3a43fc05b206d21f602d904e90f701047d5487788b242e2438c29521551cc602e873090df115484d4869852e4272430c05d20f9217e22d905a90bb152c7ef48598a923f82429c065218d212e22990a880cf015c03345b98da616e20b4c07102d1083e02d820e810f01bc043424b80e6092a0b5c07102d50fae02e83ea87d301741f4408380de020a204c07508110f9e02e83e687df01741f743ed80ba0fb2109c05b0425085e02d82168423016c108421580b6085209dc0590275101e03a8406810b01bc04243178dae0c5a262c6d50989130e36a84c289831b54260424d80e60932205c075081512fe36a84be90933dbc7b6484386e23d8a2ddc6d30b7516d636985b48b6f1b4c2db483d90d22162416c869105920064348800904721a441147e190ee1f823ccc8770f311cd643087349063218441847b590c21ed240ec86f21451cbe437872e8faf21bc42147c390de1f5a07cc7c301f11f063e187c08f671f0c3d9479f8f861e7a3bdc7c30ef5206e40e881a901b20744064803903a200a3fdc81d0ff51f9e40e87e68ef320743bc483790a620f2417c853105d1f9642987e4904b214c412476391061d8a41ac883106d20ae441882a8f7b1ef442548138f7a20d2408c7bd10251fc63de87f08e73204439c484790222122419c81110651e06408878085e3211c178480f908e203a3bec8470ef91cce43887328f8f21c43e3477f90e21dfa38cc87f0e31216e43e871890ab21ec38c46b790be1ada3d6c85d0d6d1eae42d86b68ec7215435b42f18f560bc239cc7ad05e103e63b180f880271ce400947358e6a004a399c73300251cbe3978012a16b016c85a50118a924042388c6f70e213fce03d8ff29fd301ec7f44fb38db23eca7c7c0651f1d3e660738f989f4703ac7d1441580fa105204dc0770135025e03b8096863f1b7418f441780fa105a20dc07d0835088e031822284b701ec12d44cf8db6133a1fdc06507f505160308144812b01dc04a409380ee024a04cc0770131050e0308142828301840a044d58db61352268c6db09a1133636d84cc89a71b6c269431d8dba0c72190c6dd06411c3e36c870e8e271b643894f7380f23dca0b7c07902dd0ff603283fc87ff01941ff43f980ca0fe2386c6f50e193f3636e8fcc9f870eec7e150dd808a3eb27b4c0631ed1436e15c90848f1f1e3c12550d98b5a00c286bc63d0e411e6e429879a827f018409f5057864e1e1a3c8d0570f2143560218faca1a7)) (q (ReplayFast.packedGroup 6 0x367e476806300c23b7426b8d9f1d8205447758ebe9d8300e4069806500c601840a88ec100ce114c1d692fb8e8a412c1f34d9f80c6017c0328061003e00546ee8daf08a605240a68d9f1b8e04ac0c581711b1a03347758ddb075a00ec21383e70ea20212775c023002a0f7276ec5271c0537e697e806500c6018447492fb0e1e1bd46fc892d1d8a3b742e18eeaa5f704e448d8f298dee1c3a701ce032016018403284ff018202fc37a87150c1e19d448d8f291272193c49652f38df24bea7adc6f71ea7019403084af0a0537e606086f70add3736032806100be38146e084db1bf123b66e688ed20153ca603280611ec23d4c26d8eec91db373470180c1016a1bd437c87150c1e127c79492f311d9380e06091c90add36b60aa8dac9b9b380c6e64ee39d0a3b8c0ac8f4f829a366a771c0611d0a017c6cecdad02923672742c15f02b605447424767842e1d9c09d4e03818215b26e6cdcd0db2030405a8e030936447406080b5093e190424d4e0380c2017c7014dcd80be1b6403085270dee1c3c6e68e03016a030424f849b10ba43ba6e6c5270dee1c3c06080b51b9a183c24f4e039dc605447014f298b7a030405f80b500ca018c24f86751e523d3c2e48f5aa5e7018c03092f2a5ff47dc40a52fd8df21c3a97dc06300c20bcc1a052f9865623a2758c83d10313736030805f1d6236f40a68dcc9d63057c0a88eb0a5ef23c497ac35311814bce794832b1dc53ff625292f31ffa3fba979c11523dd07ee0eb87cd0fa61dfc81e883303f6084c1a58604a5e318b431785eca5df0a5443f47318e620842976c2fb06cd4bae2778140a5d3075c973c2a304214b96241888391061fba971cfcb07f54b861da8414a5bf0e4c16252dd81263e3404b52db8a6605aa96cc05903561d7a96bc0dd0306024a96ac4b525a70f0c36652d18536085a967c6dd1f494b360e484930b2d4b2e8ae8fa6a593124c0e292b8a58f215441b8618a58b20dc40552c3a586044408a89f0a58726ac0898b2aa58301840a0802501894afe3718708a57b12bc37f86cca57716842da52b98a8a165a900c55324021ac4356861920721c9a900c55324024ac295bc6e10e1112f635884bd0b714ad63f38826a5671bfc27e51d58c9a16848ea8618a563154c29b52af8c8a0244145404b8096026a956c3a325570aec34252a99f8e47c2953d04300cd4a962c4849aa5471fcc3fe84e29d9f15447304ec79d9e0c9c7634ed5822649ea71ac10d098138c676a8e35084238c276ac423084a3b52790c6f50e1d3b36766832b1e413a96752815f1b55398609c8eb502be370271cce3906563982950d1cb24fd4a7e29191c8a51301f403b8029002e18f4944529d879616d294dc3cb25331eb494bc7fb097d4a563fd87aca5271ff47f752918a961122947c54f20d94a3631b86390c7619d2945c6490e514a261ee844aa4e701dc03d82d924e54a0603b807925014a1e0868196a50b150428f91b082fb1c643bd817ca50716842db52818a8a071c0ca527f8a3249f625384c0a4f7129428784c0a4f31bcc09c850f0226138c7fe84c0a25f01dc012801700f244bc0c852778a9e14e22e8c5d10d9949d642a87410d0549ce321828aa4e3215441285b4a4df20dc30d515b88b2456a936d0690e5149ae42a87410d0d49a625392678aa63e2a932c2310751498e2a985388e871d0c2605261907a221a92fc4a724bb466c43c525ba39612fa92cc04b012d495e32a873f110a48fa0f4c1e903d61b3292ac6cd03d60daa929cf670a221544928c807249f205c2be524d80e60a4c3af524b88ee19d2924c05b03ae1cba923c45d076217241f752458b920fb2921c07508b62072920c2a1035a1f3a0fbc1d703ed09e606f8279012d48fe3748728a47b11d41ff523b8c02327a91cc5ff0bfa3262440c88110c5459e2a2851f095e459a91bc5a10b7148d67b4823ca4674874062807906d548c621184211c3d48be342922d8e8221aa915c7f7107548a671381531c1d489e8478538a44b03ac06e8e24a177114c85d83eca447185c86c5221809a04ba90fc5e9044503d60d180f502d1487603d82b10189486e7ee8505243318f431952179b8a185c6dd521580a200c2909c1d904ce0922908c5a90dfa1b3216bc2d70c8a483e045828a84970a4c0ec825f0495483623085bf07d1482e33f82c4a413040c0a1520789ce11cc1ff51d988da4762902c61b24070dec1228364a4032034445880b106e193430c91ff8d561c9a141c28323fb037c04b51fb87060bec1b245618ac219643934f779eee1caa8fcc54b012206628fad1f5075147de7ba8726a1230dec84851f5a232166a8b6d1e90a16155c8f7837b0fea45b28f9c3291d8547c62cf85b6a3df129428584c0a3db167c32785b70b9e20ac40f51e9894a47a28f5c57d1036222a8f4c50b211613043fb8886a3cf150439041338a821332096c133003204b28f2c64d0e51478e1bd908aa3c303f40b751df906e469a8eec2b10715476e31d8720a3b30eec1fd51d78d86402a8eac5b523a7208c41d43e183de0c6a1ebc3d7003a0f828e8c8550e821a228e7c8410f3e210a8e6c0e1012d472e3fd885aa3931bdc80551c78fca10aa8e2c5530af9470e17a836aa3831fd441085b50d6212fa29fc55f0a7d462e048918aa37f0bd418e51bd8c921c9a30ec873106a18728ddc6ff0a0d) (q (ReplayFast.packedGroup 6 0x39cc7378e4d074e0e5c44f88aa92c301bc03a860b0d1624bc32a8e7e92af3fa4488841f012e006c01f804904b60a9c4a7c6d700ea01cc11e89498c16247449749419186244420f846f083124762d191b492071b5c48888a51202107c32349018c8625e48c79174914b0dd444bc8af0fd3190c49d4177918605dc480453b88fe15ea0bbc177118614ec31f854f00e201d41ba88970fd21f7a44bc897114a18fc488807500de10b448183cb116514ee46181770a9e1b5c0388075123a3e1c29d491d91861b5c7f088c3122201d4037842d120625044a4490380ea01bc488842b08f610b41e3916f124a18fc38f807100e624742cd84d5026640b49878e410c4e38f23f4d0050a7622da0bbc8c302ee1fa2480c89712691fa648886d700ea01bc3f489010c7e245c42a91c7122e1b5c4818854922f0dbc1ba88aa9207249438f847b0b262474488807500de1f9421689171282240c4794941879624a2481c35512ad240644b87e9124a244436b871f00e201d4037896512060dbc42a885b0fca2034215916308f6255448e85928fd3225c488916f0fbe1f9480289010c7e1fa2480c6d712060dbc42a489f83e624020bbc8c302ee249444b891122de1f943ef900500e201d43f4863f234225923f4c89f06ea1fa244fc07100ea468445b47e98dae21523f1c6c506c91e7615d83a68ef70b441d347778dae21540bdc37706ea224a0bbc8c3112e244438f807100ea01bc3f185930b2a11ec0d780eb038e10ac3f4877b0eee1e740bb88a306ee05ea0bbc07500de244423d842b0fd21e7c3bd841f0e3e01c4039863f013225040868177113e224c1ba894d83e609ca4a0c07100ea01bc26784d51ee63e447204777883e230c25d812d0eee18fc04c811500ea01bc0398e190c4e388a3bbc8a321261dda3f1c897123a1e743f18928914b229445d47e38a12244436b807500de0f2c21687e30fca208c3fb84c5097e12f418a88548f3b244438f807100ea01bc03989550c7e22cc4a7837503e609cc3ce87790fce10ac23d8597035e071c0bd889c923b142444b85250a3e2534494863f12c2250448e88af0dca0dd480f49618c0225024a6c35712fd229631f8976912f244438f807100ea01bc9a6837706de4d1c41d883f10ce1f9c406916f085a10ac1e3847b112e4d441e588f3114a25344b784cd094614f44b0496f8a124d244b78974914b1c7c2cb8593038e142448b88a512df180495b4897a69a0dbc9a3883f101a01c403a854f112e14ec47d48978a9e24449a6837700e201d4037883f106e1f9c406888922de10b4215853b08f61934492854f0e3e1c9c48786ed12de4d2480e859b038e225a9a8c89f120225c49a7c1c725714d3603a8073234e4d2e36b918ea693249448bc52512520f2c48b4945a38e2152488c9110dae251432286410c7a22ec4bc897706ea463c9a3c07500e6469a420d17503e60dd48c2884092234d1c457864512214d1e36b806f00e607cc1ba8f7ea68b0bec19e5343822a49ea9a0c30f0b6d4cfe3758726a67b1834790533b8bf21c3a99cc81d001a0f9a397c72f04254cde36485f2a66b0bd41b35333875a0faa998c0e101314cbe23882b30c5a19c2398c72f0e614b460ed92d0a65b0f2c91b532b86ee0de451c53298a82133a6cdc15d1b354c9e327864d19394c961b582771fc94c8e1ac835715d147a608b91e8a6431bfc27b8340a63f17ec3008ca0a473326c91c8c94a63b075c150820ea297036c8a5531b95660f2c54853198d9a0edc98bc5ab006140a637090290e4d4c5628b901e880f0ebc2108406a627175c89541c5838a159c0a04fe983ce3fa2988c2a1064e21f2987c1811ee50f4601e85b307a14c36237856ca61718f42d684110c6106160c2816ea6131514701466f83be088a336c66d018619ba746c255051136a66d481511d191f1e213803b019a114c1d6930922261f3483187c70fde0f3c28c8482a613109c01d80cd0a1e144c1e787ed09054c1e2878513260b145467e530380e2017426c81a70e76444a980c0451f554bde1b792e785d23e12925c5c925cd45662a58198a02f151c26940bf818202fc34586729dd7129c25f4ee383ae4bba76ed0170b053b662c587209daf09243ca924c9cbf01bc03a8e5e9da314bc2968547095e134a760c1d7041d3afe32785cc9d63076c43f478b85361e2a701c6430e4137f600f80150dba1b6c0974d979bfa10946cb4df98ec6218a6cfc6c70d82140a499c6dd1f1917d62fa86c10be12456709819d1c1d243e370872691db1914048844c8b77008c00a864107b512a60f985ba80ab12a402a92f325ed1cbe008800522b11bc62cf85b48953018c030805505df0e0c19d420d80c2017c771420b8dd641ba02ac20b1c0601542908df911da23a448d813911d2248c06080bf016a01840ad815f0692183430788c1125a24e423f890f0a8e46b431e86711266192c75c8e8f024a0732105ce0300aa1484474891b0272380c29080c100c2017c2b78dc080ab37e46cf80550c1a23a4496860f017e0194030805f065637046dc924b0b92371202ac8ed01a637e46cf8e030a12223c49188e9122a249c306860f125a24e4378820d0416167c23e8ebf0daa015401c83c900ce1d1440e872f03620bbc2548eb10af93afe011801507ba054405f806500c23b5c768860d0c1e24b492585c91db1) (ReplayFast.packedGroup 6 0x272c8f48c20a30b0d546085173822e497271ec3551c7945366259143868e2f82871c355184142ee50e91e91a65428e4d8837315f5411e3268b5ca087422c59e502d91121ca27f9c34f15bd3afe75f8c149fc3193c91f4f73938a3566725885523be3562783cf07138b0ddc1b789c49eb735941aa8c369e6b2d3c4d48b5315e61b4c2d0837323693c1e7838d5b1e670d546194f078dae392a77ac34b17953bc628487129d7f0d546864e9b8e7e219495b4e8da2e64afa73fd1d30b6d39f62d0861f1076208c2db89e30c02278273dc6d50a2e326c5fb8e7986de392a73bc36f137d39d61bb836f139539ce43287089cdf1fd441c84bf0d62187a736caf506e626aa4e0ce6d06ee0dbc4e04e6d93460dcc5764e6996562cbc733c6d31c9539964d7837315f1398e0dd8f029cbf0d2c5bb4e5d8a162fa272ac2d90745394628b850b18f9393657d8ae5069e2daa725c5a1236939061aa8a1c82fb1b541bb811702f938f61a58b7a9bcf0acc3394d8fa34e26c24bfc5170a162d024bcd18f234d25de57e8af915ea4adc2d091730c3d25d606992e492e30814871496f834a411a4b1c0fb214525862fd91ec92af117c981494f8dd23afa4a4c29725bd251606c920a9283016c920493b81a642ea49ac461228524a6073887a90ef034c43b487181a221c248bc63f1d19244632692009207069c96d49018db64af20fbc03703ed23b62309244917717f491d48b985563f5a459c4a524f114fe255853e913f0a74124486f81ae21ba434c0d510d1218614f886090bf017442f440788a2101a3f4c54b11d91f7e2a192888eef17ec8f845f1856e487a11ec37d202505ee2908f5a82ef18ac7f940db8c8618ec32080db017217c206dc63b0c82106201fc03f0c7605dc49d406d8092081a01fc177127600fc038806f00ea05ec72080731cca08f473d86431fd2397c03683611ce61fa403a806f0d16199423a8e7d125e170c73b406d847a00fc0bd88b300de01d4461893512221ddc06d806d08f610ac0ab87de81b701bc03980751cca190c7f480711c8202dc12d81e106c23954170889f0386245c06d48b38c8601c403780751c8201cc7328e7b005e096c1b082b31ce61fa63928e7e8eef00fc0bd806f00ea190c461891111661fa423d842b0fca1dda459c06f007e01cc03a817b1cca190c0388e41016e22be12d802b02dd1fa603a806f00e2390403680a3805a05ba036c06f00ea39e40518e7700ca01bc03980751cca01b43f490b10d451fa630583fa814701bc03980751cca190c7f48e5f1186027400680a7014602941f187e91caa078412d82070566010c8a68d9522c2212a3f4c643115d01b6037807500e6399403688aa82f7230c0bb8911083e1fa40bd8646914b0ed4269417b918605dc11e87e9007e244420f871f013a0034005800100de01cc0bd88a511661194238846d1cda398c45c8e511202363c033874520964134906924b1cd608a472e48b980de01cc73380711c7a39a41898e190302392c2cb8577117207cc4b848b39186244420f8418914b1064061825b005e106a0bdc8c302ee1fa40bd88c312221b5c03a806f114a22cc23d89449167230c01f8177047a01bc0398e691222107c73388bb003a105c4598d8f0086010472883131c3122ee01f806f00e6399c4618177047a1fa40388e3d1cd2244420f88bb08e222cc6c789011ca20c4c70c80fd0251240611a82310d4522ce04e80011166019a45dc06f00e6230c20b802f040e3944457c92903e622ba459c09d014e01bc039874d0fe2122443785731faa392a452c8c302ee1fa449a8911083e1c7c38d807500de01cc7f488b308f61a3487784650856105c3ef83bb114922ce46181770fd23fa449a8911083e22ec06182b3082e0eec45948bb9fd2244420f825b005e105c238846d116722cc03a80730d2e17d4497934b112d22ce35186d700ea01cc4a448a58bea20d449788978b46187a420c5c90e6100fe4618177047a244420f88970fd2191c01f80e10e3e03742cb80df126a1fa403a806f00e6229479a8f331dea15dc45c884112e1229605b89351fd2096c01781e1114a036a0abc07100ea01cc802883522ea187c4b186b10a7900fe49a87e91222107c3238911083e025c02392590e3e01c403a803f06ea22ec8ba88b7107e203429e91630946134c459403f883e025c023803f013201c403a807312023bc46f38e9b0306055c77a4901883e025c00d8fe904b60a9c20f8097007e01244a74897918605dc488841f112e02e420c48979222107c3f485f1812e007420d423d926a230c0bb88a50dae01bc0398941047a17c40f78719230a225a2f8c07300ea3c1c0378e650dae2444480841f1206026c02385f0920701d403980711de201bc73281870be30c4c74d423d9282230c0bb89030dae22944808fe90be202dc12d802f03c20b8406dc0b900e201d403780db1cbe390472a8361113e038c11e860b0d1624bc1fd914c81b7036c4a745f191861b5c4888177114a24047f489411206107c00580a500ea01bc4ab8e5f0be239bc4b781e112c2081c12d8e7d008601441598d951cea39fc8aa85c1208517c603780751fd2397c34b868f054e39f473f825b0b8200840f5892f216211cc2f8496f80de01d472a806d12c208f402f896f0d4611a490e92a5113d25be23b88ab8566031244fc07500de)))) (q (q (ReplayFast.packedGroup 6 0xddc4fc89f1234e1684300883b10464d02464c6b90d9e2734464897913aa466c253934b234d2756284850d09fa2752464c377022e23248da8a1310f1273635c86cf23da0ddc5038a17094e469c326883b1b0a1fdc2af89fb09fa1424260936d1cf922561228895139a477c1bb89f6939b09144ef89cd142a281437085a1094e187c41d883f107a20341749163137a28260b389f587064bb24efc377022e392c4648d45094e13043fc87fb106e21b444b92b71ad617e42f6495b88e219ca464c5090a1a13f48e34895943e0ddc8f646538ca60d5c68646539efa194c44a89df1efa150c1bb81171192129c43c88730fee401426091630a1214340b3859309fa256c1b3849309164872464d1b30a12143427e8d16912b354450e84a706ee045c43c88730fee401426085370a12157c27e8d328ca7353c50d8d79094e194c26087f3200a458c0b3835506960d9c624838317bd194e284850d09fa34c22b0c3071efa09743299047112a2c9c4d188c916622ccc5958373234e19343708601106e20e4444884f121e158439486830d0a158c50648959efa09744fa8a09134e22544d989ab1b1e129c300864d0dc220fc41b8839101a222442791630a6e158439486830d0a0e3c0d38a0d81b20a5c8194a099efa282450691a70c9a1b8441f8837101a22248b18e4f0e5128365a2919f0a12143427e8b3494132d3425391a7107620fc3fb880d22c614dc0b9855f098227b45a049f5969626c45ae84a70b42187c41d883f0fee20348b1853702e6157c2608b3f13db142427e465396d22d6c5b38b49135e2cbc3708601094e194c905870910ca1fd440391968ca7142428684fd16790c1e77d86d713ea27b436b86531ab20ddc5078a09141a27f48d386e10b42129c41d83071079194e3298e411ee6145c488919aa69720ec915c7f723d30c44260519ba33e27fa7b9c911140d390636b8377022e47b48da88790a2e284e358919a8ca7194c9b08a148ca71b5c1bb811723da392c28b86531a8927d636b8a131a1633e46868cf113ea34041bb860110e63a6c80285090a224ac4672834b09464acc5d64a138dae284c6b28d571416358c30083770a363a6a509cf7323d2280c50e8e41142547a636b8377022e467428b925f236747a46a1519da71635427b9cd4f143635e479ad35f094e145c8ce4efb9df63cd49c28b269e6b3cd45a78b5716aa146c8cf4f359e6a3dcc28b919f12222d128cfc5a10c02187c41d8867256d465e8b1817309813dce4888b4c9e6b2d2c5ae8efda3664d7a77dcb6916b62d9c5a48b53165e390637085170c024d2a4e6c6d7142a39e44e649cb9c82272a734d22b0981393e1bd8c9982ce0d9a4a8d19702fd1d3e2cf85fb24e1194e8cf935e89030914240936f0dae194c4e091de8ca74dbc32986d726ee25e464c46538dae3dca240c1d1048a097473486d71e6a342c67c8cf113ea30544a8855303763bf47818efb1c9e1204329867f00761d3c1bf92589e6b09147348c8f1cea1b5c9c04e699e6a39947348b490daa4e2e7c3935ea71309f49b4538785ce0d9a9c1c6e90c9e1c9a9b4c6d90e42150c122840326d24e0a9c2cb3112222ca29b4d3850dae27b436b93690dae3264488897906ee275a64cd361193127be1bb91de93db477c1bb89ed13dd4d8636b85a11c96187c1bb883f26c228129c2cb07161e2444582538388061b643908543161a323c63586d713be0ddc9c0c85b101a4dfe9af8c84a6fb142480e537b86e62bc29bcc6f50bd94dde1bb8e76a6df3cd473486d515d24dbc1b99046a6eb0dbc8ef537386ee0dbc4e64a1b9436045c685537195d20df45694c9f8c9a195464f536f934e24444d8536d8dae4b0c18a8e4aa6d71c3c38a86f70a4d4da66ac837713b127b64f6891113ed4d9e32686551a0d4d961e0802d0db21bdc28392d505f604fa9b1c64d0caa2d8a13ed35504f94d2e38484a726954d86406935f894e4ac29aec4a72562145c80192b69e7f157c79f4e63991631d464a89db0aae1954731535b80620c0c9acc4b70d994d56238848d26a94d5e0e58596a6ab0b543505245894e49148b1535396922d4c5b484a70a2e4ac4922d007097d463e2d092450b69347e2af8d1ea17703ec1a04b3b8a322c4437087092056219432a880716763d9c5a34ebf9d7e463c7ad8355217546ee25b813d23754d361aa8d50a31f463c61b52c980a20f7213ec07d083a008c16d871d259209f497281cf04fa1074011824f00fa4d340624f3f86fa3cfa9a8c6c506cd4d3624a80ef046a1a92964c41d0046093c03e92c9051d4d2e80192b0a57b1c8490e92bca4a72d245a98b6924a62cf29a4c0d9214d028e051841ca68f0d5460a530f982a392c608530393462ca45998b250376494a734c9c11cd14b962488fa6a5b746cc8d051879866271c6088c2923421dd63ba9186a36716848d9880a8e3b093c03e82d9254a107401183c107860ed496d92df0e3a10c435086a51caa0d7436685d521914b7e852844ca5b70b64952807d2593022c06252bd8d7e0d9a952c48d251311c4350527985624b2490e525986de431e863839ca48b474c30f5185a30a3412920c64d0c0240a2823ce4b208e187291dd3271945487e284900aa4172d9c5ad873f0c0239ca900c64d205547b672589791ae547a63008e9aa3bf392c4bc8d02a38f392c4bc8d2aa31f) (ReplayFast.packedGroup 6 0x4e1460e46bd88060274016841d091a11c42408ebf0d7a0dbc3bac2d50daa0a2435181ef0bf2182c1838e628d7b1af41bb89cf1b0a270a35ec6d505aa0a2414586a303de01fc2fc8307230d120636a848115e626a45ab8b43166e0dcc37093808903494c16a84808ca7154c83744818d4617e43058b3a850b0b64144828b254a10e4142841d0d7e00b41b1c16f06d50c1e2d0906481470b6c05182b90d4109f674d8afc84a7168496340a385b6483c062409d814639ec04e40a3813a09f4122824f119628544b2897312a9027603e824f013a008c051846509260312037c07100de259446d88a312aa39943ba9162814702747ee824f04fa100c051825312b63dec35e86bf0901094e04e80230a864d5495e808b1f4d028e04e8fdd04a6093c13e840306c64d2c051830712b612062a190e9048a3dec36786b90d76164c28484810ca6225446489ef1139194e47188df233e2352240c65311b50c1e04e80230a86093c2cb93552595028e1e081091f96107204ec27d00e201bc04e8431086a028c6bf87208147027423280a2813b1f24127830712b61b64240936904fa01c40378721087202747218e490cf6391c30693268f9312049b4827d0cf202749aa9395083a022c83b409d813a003400080a700e201bc20f8439086e390c7228e3f090a1fbc3e483cf025a073c7088e3b0aee04544694481a6d2093c13e80a70806107c9b6939512b64e5c21c843709010c1e7ee824508060c1a9cbcfdd048a100c39086d9060d4e56011824f00fa4d5406253698806091438e8fdd26d20c1a9c9c6fb0bed474e8e98776a72301f47b584cd099e0ed408e8030a71f34645e385571cc1494e9298af8a71b157c29b53898c022c3a9c2c6eb2703157c837537b8c1a1c4a9bac41d08ca11329b7c35117bd229603e80310252229273ac51d191512862be84a10e11399673a8e6483a307449b6c16f017200b420e53618aae344a929cb53135e06ec929534b803205ba8c8c54707aa46429a0d19d1ac9254e1aa918b186d09f613e89531cf5397e1aa8e5ea61f0d2c5b951b3a2d23fce1aa8c289cf739ec1ab88ca9cf739ec46586d7049e152c0118245080646cc7f9937521d230627f9c54b080643a47f98d0f19ea244467e52ed894a20f273cc6d71a8e39e461851b39cf609142a590e908064bb48d9861f0b42469c6b952ed8a9643a4644519786922f2273dc8cb06ae39ea011c023232d4756168828e9cf7232c2a58e7b23aa43a468651d5849e152c8ea90e923f30d4c62551d5894e152c20190e912fa3fcc8fc51c7896a00c273dc54b21d23542720c4c5097e0c4c25e495384fa232c127824512a628567208357200e152c87486d7080628546828e791831285680391c70dae100c8d98a1522d2152c87484031ada39ec6ad84910c161a7273dc4a70aa64d7c40488070fee205c73d91d49c83093c8e3824506ae3902803d1c705b2401c9528023083939062a590e90dae100c6a3896d1c96401c1b78c3092a709f412791c70a9643a44658245080639044b98d0d12a6401c976836f18294bb636b8355261d25ce8e380910a96100c253897325ca124420687e90b260f1c28484bf07ba1fcc0279005032e4b7e0b3916292e7152c87480910806482c8c58973200e3d6a905c4a70a9643a420191f99aca154c9588809100e1fdc40b851923ab15f426081af021a47e2720c54b21d2390446548d9869e2bda465c24f048a100c46588d924164b7c97688392366213c5958b31166618048ea52ed8c3e16848d38b5ca5bf2d145a68b4b0c02469c8ea88351099482e2a590e8a367129c048854b080620ec41f87f7101a458c0b38197021a130c1e387e908ca46ca8eac64d23aa1a0c1e3847b0fd1414e376837d0e5123662a5840311b243a45b4902d208e3fce2a5807d038e4b3482992b89cdf3fcc57a48d1869e2b6a467c12f032d232e127854b1fba091420190e9161a471c4678b2b164e232c59985a1200e187c576883b107e20dc411880d1112234459484910fd21a741e385f9257523462a991a1204208f40b3837b25da2b5a467c54b21d2100c46784910fd21a742c983c70bf214247378865256e2c42467c54b21d2024420188cf1dfa462c468900706b22bca77ecb5f1dfa2d5a467c54b21d2100c4678b45169a2d0c80385a10a2e2bc430f883b10ce4adc1a785f90bfa47b656d8b4723bf087c2fa51c780fa11c420e8023076a42943f451b3883a065c8cdc02d003a04ba8cbc0c1083940b65a4902d165d46361ac8af4a317129c2a5935f1012201c3fb88172319411e1ac8af8a05b2da42a58b5326a6145c9af8f35078e201c08688172315401e048854b00fa0b648bc92a5085e4b7a7bec54321d1148e2918f738dee13f277dc34b178939f63fd88269c830d5c6a84d8f9f0e458a6c2c4a70a2e4d7c91588089ad726b41b98af69ab34dec4d34c9186aa30b250dc517192128563748655112e285441b837b2059285625385a30dd2225c41d883f107a20341738c9922c5284e32785ff20552816081816e93f70df457149f986962df24fbcf67200e47ba4f8c0eb093d277e253883b107e1fdc40691968ac30d3c572427da71209f41278fdd0806256c2b049d586ee0dbc4e749cd8c021a124bcc9b306e62bf22b0c245060e150c7be87210d9e1afc35c86bb0ac2194c44a88c923be)) (q (ReplayFast.packedGroup 6 0x2552736c17502e605c4051940102ea39ec0b9495596161824588417382e23f7403e84030832106c061846508e200b400e83c302de04c40b9917913ea3fec1bd928a82e705c420c80b90836007404a83b5005a030c36a840302e639b420d802d0832030c7ee840303a209144aa417582e2100c0ba918f01464ffc9fe89df86f2289241fc379145a20fc4ef880d0a124fec2a193bea7fb168436a8e4b10f221cc12290050dc24ff458292dfa5be0daaa02cf852807059c173836aa7ff05c40ba918f01464ffca00c37914614ffe0ba918f1cf71b542018e7aa31f106416f89789c8f0f2c722417582e21b542018b0902ea028c96382530c922ba436a8e47160e150c24885930d3a14248c753fd8daa0b9c41e84a716094fee516935f145d05d60b884030832106c06180b9005a00741da8095026205ce0b9824503a105ce0b891691cce20fc6ac8373101a458c575817302ea0f2c70f41d182de074273dc87910e61fdc8028e7aa7f34b2c5a3935f16a139ee0b88b45094e4d7c5a785430922164c28492c3098127b636a8873106a2d142538f8b2596157c5ac8b390df627b473d41d183a20da2215c79b0fca20dc13a842b0c320aec23d86490d454fde1aa8a3aa74b09148b44cd386ee334a9d1c377022e4e8c9d2521390661f4a721c24523f510a6721882681070f2c36a825310aa392c32d88250fca4cb4216842903ea484c0668082a7eb0b7c35153f385f647ec1c186f91fd20cf23f3c3cb107620fc41187e7265a09bc2164d8f8daa19044d083791b1d4ebe36a8b59275e26aa9f8c371218d4fbe3218a24a7db155c39353eb8df20cf2367c6410d9e477a51dc34b14754fa60f991aea7cf3c8433b53e587064f8e16f83a2a12f425c35253e185f64f7e37e8340a7bb0ca427153db8c92182434e525b8daa496a9e8c6d527a2216a9eccb5721162d029ebc37b20dd4f568fd83831db946be2d092370b6e0f1c2fc844d0d3a1a9403f8649057618648d78274919f022446753d3a78635c29e8c7fb26854f3e16f86a0a79b43a453d53cb97b24b2c8048bd2a79312442cb53c79fea0ea28d4c49123514f1643c8ff90fee4e041aa8a5293f727ec57c53c38df24e629e0d0e927794efe2488592a77b19545b253bb89221a729dcc2e1059a03129aac6fd26a93b767f493449c8f0dcc36a851703763a6c7238edc99a7020466953b7868e2e7a9dac34717a94ece23d86490d394ec6510834f14454ebe1bc939ca75b208c99d85b6a757012404d53a98a121c329d3c2e92195468e362870e9c7f26844d583cb0b42431c1b8899d1c7e17e416f91b70d4a192423d8619234610a271fc9a113560f2c2d088a30b6a09a471f50c787961b5442d88791c961f9c411842d04ce4cb23d8c11706ee1b543678403274a1ec40408c9719a71b541e590c68f63334c66d87b10db20bec37c91bb082e4b4e1e092d2a74b1b545448abf159a0f2c42d87fb098a130c28484a3094a3dcc55148e399a61ec48fd88e2a747045c1bb86d515122afc1e5885b06961fec52684c50986142428684a325662a8a9d0d2cb15914e7e66b939d90aa20dc965539b8e1e182464a53998c1e1c3a9cbd33b060d4db636a936ca72b143428b8d1ca7031b540f98307062e1ad49bcc70709814dde1aa8a5ca6db0f2c9b652cb8b46195430c528b8daa4a2c2d08aff07964db41bc932b14421bb496586490caa237c519528b96be28c456f837924ae1bb439f8b59110a4a2c46f536d8b42216c43c82530fce208c32484291c8e16d29b4d0e926554d56304870ea69717e4981d28b0d394b2e39490390c314b1e1bc837314454afe1b7837514ad4af62848714a56b208c99652898696260a3d8ca89173e07cc17487b092ab18748da8e4b0c9216744aa88df16bd494e1c1920f8dfa4d128e5c1f32659461e51a8379230d46ee2328471233f183c34e4f7f81023dfa8c3c6d5230d463e2fc8e9aa30f28d45ad8b1f07960204863c85b0fce10b283bc5f90d4541ae024809488732ccc21c8c18a00707bc16a82889d7f17f495f44fda56613f273dce9b0bf2398e16a869e89fb13f43f1c38b0fc5392632a8af69c8f11ec2fc869c9c8b16d47c192b69c871fec2624e3fa56a10b271dc6fd0a5e13f26c7cb1b163a35fe32a82529677302450ac347174127be1a58b6e938b2bac1a78ad4923b0dbc48e497988ca4a224b9c383074525968048b1c92b70dec1d1495596b624745ac48e386aa301246fc60926f1236e6aa850b1a4d235616a86a491a7143463c48cba3961312464c4a524b9228e4d089ab0796463a44ec2fb242122562ab90188d9f0eec236841688730d1c5d8427d868e2f22051c09d014610e416a828a83a305bc88d40a3813a0a14011807d080643a40e884910b2e164c39081af0a121b3c35f836b06ca059c1bd80a308e21a8434e82bb0bf222544e0827d24b23a6c60c4895912a4ddc92c8d8f17d5225613e89791ab24adc3e4d00322c509f6863827c8eeb192412946bd9ffe4d7a0e8c09d03a20dac35f872089031b843748d6c83a343a404e82851fba100c0b3816f03a200b4181841d06ca030c1bd838b237612044e086bd0eea33ac67e8cdf0abe41b23bac6d70eea0d5467a8ce90aa6082a3bacc0d1832154c83546bd964e4c0c5764481805a1074238848d013a100c36a84810d7a27147ad8775184e) (q (ReplayFast.packedGroup 6 0x3bd61e591c095671b54803842d15660dd4439900522c6059c4fa8ef4a00f1b54555837510e620d41a592cb178235043d8c383043e483a21ac6d5080610d45af8b4d16ae3bf42d084a726be154c1228809101a47ec4458ae720261bb41bd87b1107910d6201918f086a2c145839003894e168437086d526be154c404880b101a20f441b888b05ce45a490190209e0f168495b8865104220e42db826522d110d6370840313562d145a7935f0aa64d748c5880d0bf210d444591bd0d39391e5a18b170a2e391a74ac3751e0d391608b86d51fba100c7228e952006401c5338c3b23530dd49c55007894e1b5437090070b4210b452e8375259a0c2c7c2442d8daa10b2803c6d5085a30ca801c4a70daa0dbc1aa92e50b42094c7338873048a401429b91630e46501274ac6d51d2a296c6188c2906ea07cc37085a1259a21e4411830b1e6b12f47c24e959fba100c1b786d506aa2ac497281f304a60c1c32486550bf235341a385f5043e2f22722ce451d2a2bf4579935f0aa6145c79a8807102e3a5e0ac857c9d2b1b5474a8a3916ae0dc49c54e95894e1b543708173169e28bc2d08371236a21cc7c28245200a0b9c96f4e458daa2d145a18b4d15e228b428b83711d36094c2fc85fd069e19248f649ed93da296c5fe8c291b0b0dd486349ed86de0d5455892e527e2331a4bfc8e315d2129c36a897f13da4d7c0b9880d1472334e1b8885a93db28bc9f88b1882e71b549af8553101a222c0b9885a92ff28c458d8b4f06e2499a471cb4515e22c5c9f88a2c915f446c7fd4117822e0b644bc817508310d8e957824f200d05d6051809d255d045e037811702ea0d8a3f2c37b0f630b9c1b2436384ba100c20c846508e20d8c3d88c3b1ab613f466747b184ba1b543d887e526be2024405880d104620dc42d916906de0914604900326591f9666384fd18611ec636a8c431a8e33541b7926886c70d8c1aa8bec89fb0dbc04143638daa145c1b1842d9b0a4e2a1b1cff30b420d542168bfc822f045c0bac0a3013a0b5495741179fba100c20c841b0186119423883c102ea2d7c5918b4d16ae129c77e8117048a142427e897e82eb05d45a78b191686129c28d811682eb145c1b185a10f621f94253935f0aa6045c406817515d51f9658b842d879610b472247b18a2e1b5474d842d8bf20b54351436395ea2c6c5a289ed26be154c4068175911605ce1c79020822f0f2c25f87f9104a1f9441b932d085a45a40f7807f048a0a32037c8af02e601bc0b886d508063a5408b837706c61c0c9f987b102ea325c53b81f310f221cc7fc9005062e0ba45e6935f17890d8e74a8377022e05c436a8fdd08060d8c0ba841908364e8c061802f04b61ec447191fb0696334c5ea43638daa0d8c9a08bcb8daa2f2c0f988791ff2208c3fb83170d661ad49bc85b686c70d8c6b84e9582e21b542018b49146a461c1bc817510e62d4c802935e9d27124420c406f82e205cc732840300de22bc36a8b0d235246ec20e8419005e00b400e820702623a4c2488873200a4dfc6474e93a37610741da83ab0e06045c7ee91b314ee0bae36a81f310f23a547498e911d2e3fe43fb845500ba0f3418b86b505da0bac260873309b21f3488951b3a36630fa7bed1bb1efa10628d9d3d3276946a608b86d5080639b45668d711aa2334c2538879233a336c3fb8d650982150c8d44e6d86aa2fca5e5caad1e6a2ada457c171014625521b1cd431e6a355a0bfc245280505f6040817e82e705cc0b88e6d01460d8c0ba88af06ee1b54011807d08062f2c0be861d84a607cc32493bf060d05f62018bcb0daa0ddc43988350e7e221443c8ff9022e4b9487493f308624f2c17486ed062e4f3c324861d0e520914133837b02fa39ee0b3836897970ddc36a840314e6094c32493cd08624f3a457c171179605d603e8543092205d4390859701864a9435f839f1ff622bc1b24bcb86ee045c36a84031cf621e44398ff90fee20d41a593812366192430e8619048a1ac48fd84c10a2e2f2a8d9c02300fa46cc9dfc5f90d3a1a7c2328ff49cf70ddc08b86d51cf6392c12291fb11b70d2c51e436386c605c473680a302e60ddc08b86d50806236c2a184910b2614247be925f10f2208c9f48a7aa4bf1b5492f8d4691b70ddc08b86d50806236c129887910e6192432a8ff90fee40149df81f3060e0c5c2fc86b50982142438a8c9326be32229dfcfdd14f646ec20e83c311be29d246dc6d51fba100c97291bb083a0f0c43c88730fee20d496593bf0c92186435884c10a12472438688daa77f237c64a536995624d7c55d52e58daa356c9c58d469e0f07cc183436382e239b4051817306ee045c20192cd1e0e1924238841d005a0ddc0b886d51cbe0d8c30e4f0782e6045c1bb8e6d02e2028c78392cd8daa4f12783c17108064b3423284911cbe10740168f0706c7091417d8362a59b0ddc36a869d0bf246cc2a185932517142474d51b38daa3a6c28b8c8a9e0f1b541bb8873106a1c0c08b81711e0e3cd48d94e7b95563cd45594e6d8832106c061846508e200bc016895504b64f3c061817103a1255620c82d512f120fe37b86cc82eb107400e854325ca4b34049417382e23f74201817502e6028c73685a112aa0de49b4932b086220fc965861927b628ca4aac6d50806094c32489550d3a10c439093c10d721aec2f649558caa) (ReplayFast.packedGroup 6 0x13f66c284fd14b509a6582817f161505d6516817f146505ce36a91b302fe2bdc5198b5927e22c7208cc06f0c82190c201811902ea09a40b98c8e84d32d6c9a983cb163d0466201806f0c86036c320841908ca11c420d83b5003a00bc10380c304b6046438d86d504d21c8c8fd889711fa129c8c7936926be0dd48638cce91fb331c6c28ab0912f168436a86e1112e129c801900706ea431c451cf8505d22e6a44bd18b06ea431c1a58b988e4700bc12d83c307823f7439187e9913a0e2c1b287e58d8a10b630585ec84d327f455989fd13da10b4799411992fe04641348b57164628e45a68efd0aa60f2c86382651e2109a62d087e50fd2400c58c83cb218e1f9c8b4826504d2394a3f4c0931c8d1f965179003145904665a78b5f168a4d74049c5f927e901be0378f7d023101be04981190db201bc20187e5112e3e343f448978daa282c50189af235226523f4d1bb08311f9608c86d90e42055c4aa47c98796316a08cc06f0126046408787c916d228749a791f88f93043c1ab85b1935e4d3c823430b96923544501934f192104660498119080605d4586830b02e63592185cc8f0dc24d7c2a9851726ba203440385f91116205c39393b30af505d636a8aad1692350c6a88d3b06ea07cc37085171796216c42a81750ff620941858e41097a16c47c24175955a2d246a88d3b06ea1b8498a41738daa10b4566837523390466049817302ea0b6408c417388321194238917902e50466201809300de046481680910f92254c9054173880605cc3e48f5b02e61b549af880d085a216c1b78c4a8f934d34616417396922be45b4817316a504664e589ae822f0f2c92d4093812604647be81168b4b27fc0bf8a10822f045c2d2843121d11696307869d212e11c49f341178daa3f7420184190836030c2328471005e0f0c46f869d04b617e408b85630b423a542cc83cb0b6a207c41a92cb14e91666540817f150d158e6408c9502ff129c36a85a30caa1ba4965817f1076221441e87e50e51046604986d900de1b547ee84030e42055c20c841b01861194238802d078645e446f869d023217e42a2889703a209142b18e771c95158e4e3891d1421055e2a580a282333f7420184190836119423883c322f2237c34e85f9022e04642d0815726da0f2c1b785b5103e20d49658bf082af1b540b4856326be332c0ab8bfe8ac71b54406885b06de2f920b4cbfd1982055e1b78d7e82331b5408c8c8102ae35547248c3282af129c36a935f0aa6202c7c5883706de4b2c61e4119997e332466885530dd205fc442898e822f2c2408b881f25760f2c57f4117a00a20d49fc4093822e043c03781190126055a087c4651d25024e08785430b2e164c049850908e21a742fc86d506ae29ec1ba8e95022a497a087c4030832106c061847112f200bc01683ab04b60aec34e85f9021e05a49a789eb1332361450b41698daa05a42a292b90e4206bc35f836506f649646218e9514cd05a64f58999142e4fc44e7410f8bf21b540b4810f269e47ec0b78369073e4a242cc83752515043e08785090b2615140e8416982d24d3c4f2898d1b0a27fa0b4c5f90daa05a42a285930a123a6c1ba90ce82d327944c689c327e227fa0abc119022e01bc7ee840302ae150c24885970b26142404984710d3a1b540b489b314722d7c0e38afd06e2182c9de825282d3158c0b44093804601f420e8fa7003a037496e92d701261afc1b5927906cd158e37086d50d421a742fc8e9b256e21943908807107205fc35f86b90d76458c0b3836b06ce09147f4839f12ee45a42fb8371157905a64d381c706b22bc20abc119022e01bc2018419083602e42328471005a007434e80970bf2055c0b4830d936628e45af8b2325724fc40e38afc82d305a42a28593025e14240cb92b702ce1f220b4ce3f1301055e4d3934f11c5046608b87e912a9043e25386e10daa0d5474d92b72456219443188090fea055c29b91630982158c08c810f061a05a442b876f0b4a168447e8012912f074412288a28fd3124404ec09d01461fa404883b525920a32391c4031c8a1b54391889724ce30ec7248d60a4cf1b549af8553101a222c4c78c4706de216a44bcc311c923532391c4031c8a1b54391937706ea215441b92cb06aa30d20bfc5a3094e1b54403883910ae458c0bf8896a41f059c122836a9c930dbc9ce47238daa10b4867837510aa0d5441b87229c8b1b548d98e4526be154c724880d16ca47b6445898e9c8b2bcc5178e4516a1392628b935f0aa62034403888b102e243c810857d072a39228d9caf1145a2d1c722c3712739281e42d8f850ff60c2c260498f8caa1ba43934723a59630aa21ac4a724b5045e03786d51fba100c08b8e45086a263c4fe85a1140e129c8c7935f0a6e458c9b4816706ea27d4129887317a21c8c1748762a31f1684405880d106e216c8b48375048a47ec52882e90dda1eb2503c6d51562281c1ba81f3218e094c1838cc70c9219542fc8feb0a96353439086b90bd927f6561837525c9263e36a8403156627f4801918f23da263c2a587210d724f54803c34b148d27f62019007155227f41ba90c7197a152c39086b927aa0d2c5df50078daa100c80391b323db0dd474a82530bf246f632491b6a36726342a587210d724f548c5c34b1489401e28b86d508321194238869d0bf24adc74a88651502))))) (q (q (q (ReplayFast.packedGroup 6 0x238e01f88978db6190488e48238abe34723f3c8790fc73fe4411831709fa16e23bac3c709a51c8e1a48bd888570ddc42a85a11d2a02040f985f908551c769ce8d608d9f4e7462346bd878e48da30ec6fb0d9916961a88ad08a4702e4232935689fb0f1c08684d2850b1bf498c4157871e0d8a051d347165d02767279020807f00fc63580a302ae027401f900909f9055e1428641013a1b640ab8720814700fc1428641013a1b647c689a3014628a41bc8b2b0da63f7420191bb083a0f0c291877511bd148e01f809d050a190436c8f8d1346028c514837916562cb436984031afd0a1604e803f050a2c047ee8419083611c41e188df08ca0c2c27ec40318d21b5c965883710aa0dd453543638caa4b2c81c923e850b1064061809d08360f041e1817f071611c47ee88df005a00bc01f807d08060a1412d8ffb06ca059c362936506c64afc36b885b101a13f499d83470a4513f6606853f18150d8e5938b2d164a157c0ba428582fe11c446f80c30db2100c321872116021b5c1b1854513820744122828486c713f41a38be6850b392c8da85a319fd05fe36c82fb0df21b3204ec09d007e008c03e84030b4a19040bf86d7050a0d8c6828a9b06ea18721b1c641050a00fc011807d06c611c420e802f005a1b3c85286bc8d9f0e14159836506d21afc7c6816e8d7b190412d91fb0d7a1a9417180c48d7b17e435e4363804601f41b18465092a03141c282cf07450d8e3208285007e1a8434e82cf0bf20d8c35ec34b0a450d8e17d91fb13ea0e0c12d8fe9005605bc7c686b906790a1632083630e3a0a121b1c2d90c820d8a2d8cf071d35169604e803f1fba106420d80c308ca11c4017802d003a0f0c1da830b04b62c042d28d0506162a6c36b80931d2916962328471061647ec58085a5269e05bc1b586c5085a0d2c36b8ba914822eac2fe8e948b4b119423891fb160202e41858097040e0d2c5d48b95174a2e9c52081f30aa63c647888599884e3962291c6d717523a5452044fd97562e945d3830d8aa605d2185c64322f1027601f817f013a0d5c60c409d86160c34087803f02fe0dbc27e85230a86190436b803f0806215404e882527d22a6a291c6d71fba100c20c841b018611c41e18e4b04a6091432a8d090c161a742f686cf0fc513f61aa817e813b190404e430d807e05fc201830b0b420c346068c19181e154c0ba8c130a46192427e45238c3240e448744fd807e3f741a58b710c16477a186c6d71fba100c1b7835519ea33f42a9817510b621cc684880d1eea3d9c958823d19d2128c71d8bb0861700fc8c2817e85d74b2c2fe8e8c82ff00fc5804175a59640e44c7417385d24a6a0b4cd651a663d9c6a84131a52e209a06dc4a7094a346a041d2c713020dc44ce406f86de0ddc1ba8984807f3f7403786430c82106c017802d003a0f041da8207010604c4291812f007e2c3464b87c901b607cc5568aa3022a157c74f40db822a3a4201fc06f010604c40b4864108360074016841908ca0f0c2388fdd11be1c7c2c985090b2e06bc32180c3005e096c10383b50756036c01f86d500fa100c0b9837502ea4d3c0b7885b10e63fec3bc8835073e4b2c35185f91d2a1694961817d19a105d61ba812f03a2065c0b384fd0daa216c439880d106a458c9658d4082e7100c7ee806f0e3e190c01f80db0c8210640618465083600b41d583b5003a00bc1038083078611c409888df02d2164c284859704b61b5403e859902e613f41e5934f02de3fec1cf86a30bf24aec40f8825106a21549658377132505ce555817f157905a63208419083611947ee83c308e2237c32180c3005e096c20186410c8605cc0ba934f1b1e4ebc86387e706f24b2c4d6413180de190420c84650e3e020c321841b005e007410383b5075600b406d803f1fba100c0b4830d0ac60c2c09890930b620dd417545b1a7462652185c5930a12158c36a8171061604bc0cb8167248a458c1e5880d15120dd442d456386ae35c2186cb69230e16c20b4c16900de1c7c32180db0c82020c20c84650b261424061841b005e096c00e8207076a0f041d5802d007e3f742018563061a13f60e88171025e065c0b384fd06ea045417544fd8daa13f48b19245101a0f2c42d836f14a913f627e8a808ac705a4037871f0c86036c3208083083211942cb85930a12030c20d802f04b6007401684710daa01f4201856306ea216c40686bd269e05bc9618ffb24be0e7c83b8e9a8d7b0744097819702ce458c7f98d468ac70d5c561416988063f7403786430c82106420d80c3005e096c232871f0106164c06d871b078200b40b4830da69e47ec0b7813f06d61b14283852a82d305a42d0801d005a1b540e888e302e605c4253889d061a04bc1c586e1032e0d940b382e71ffe458a0b4cb5f168a05fc5ac889d02330d4456f408380de190c32084190186106c017825b003a081c1da83ab08e211947ee840301062c3408c8169079629dc134c37503e63c4c7868f0f1e0a3f2414f920d126a211c3e941698daa2a2466691a91985046636a8d43157e46a46ab408380de190420d83c3083211c47ee811911be190c061802f04b600b420182690daa158c2d0808327e605a46c28a6f094e05fc5258ab505d21bb435e41698e46314a041c1d102e205a40bf87231b0a020c1b78a608e4705fc36a85992352332a0b4c6d502d2) (ReplayFast.packedGroup 6 0x3cce9828cde9e3314346394f1380f2009c4e14f1187063c3e0a0833a9e1b11fc57f4f078aa62d22749cb3d15c63a4c782c4ab1fdd3bf6513837115d53bc6516837115e12bbe515837115dd3b761a88adc9d9f1b9c3728ad89d7b2b9c1a68afc9d3f28941b88ae89d272d242a88b3c9d1b2cfc5a58ecf15c939ee17a8e79824a0c7273bc5131605399e2ab85531669396651a837115f12d9e5908b4b16ce3964732c4051239396651b837115f5394e1b3836900f638fa727c07900f60da2724c0b303a644ba723c16d1385391628a8c729c832ac484a8aa69c7f0c0418180309c7701e403b81969bab0d245bd4d8f83a606526bfc35306ae0d245bf4d5d90e6401484a853d17f610146104d598326065c06e81d29aaf4dd42254d55854e096a4f6c9ed06891fa61b787e89a832efc5cd8d2790e640147bc4cff876a105a668c34917a1332e326890e999310144884cc188fe321a65fc47f1945325e2d18655240a48fa64ac6ad06f6186c29c8c91848a39ea647c40514d132363278fe698d3155c60d4c5b868e2efa619c38326892f2e2af933e97570a9c1d04b95895e148426645ff8c9e17fc3414af788ea0fe255ec34717492a1e1bd89ae923b21cc8028855106e154c8d092b102ce1ac4356861f20de091448e453fa34e2a1c122837b1cf614fa55ac4ab271927f617d89fc9567193437587288a7f0df45df853f17692a1e32686190d561ca252ec38323f61bfc76e4a4b8bf23bc250ec60d0e1d27562fc89d494331b5c43c88551ff21e6c18b827300fe4a1a50bc60d1f65284637b8a0b8bf21c4a4eac5091f6526be17d86f913f9265601883012631255637e93d491fb155c81148e387060e922ccc1b9203110b61a48bc484d320244008fee83a321cc374864f0aae47da0b4c801101100fe14c9032804701f401f86db004607440498b0d11c6106c1e183c1005e106423884651fba024c01f84030dae09a4321830b06ae16640b4842d21d215247328c8518f23e1c7b34169883211c4232830b0dae106c1e1840318960dbc439900502d225dc8a14599818634ec61b8d65085a237c0bf8d211aba0e2c5e682231e7d09a636b88e308360ed41e083ab003a00bc20c847108ca02e40618fdd012600fc2018097040e096c1ab8c8f04d210b46428c791ece203442d837514ed09a66a88acd1ae2336c0f982690aa6166478c48af86de0dd453148a59eea478a175c3491799043e32090e8812700fc04982eb0a821494087859285d7024c01f88970832119423882eb0e3e467a175c03f0126225c20c80b9083600741e083b51f5600bc23886db0e42190c10383c31fba237c0bf802d085a050c20182eb114a2c1c582855302ea2c2a452c4cd0a1222944578c830aa629d4369837503e6406475e814b1ba922be369865502ea094c2a9855706ea2a72452cc8d0da61954129837514e10bae17586d719161b3c0ba8d4119a22af4693837521891fa61ba8a5c8e3b0dd40f987e68d9f154c9b042eb969e2d641758b38885b14847b942eb8aae05d2049c03f0db601f4011809303a315040878597112e106420d80c3005e00b400e83c1076a26bc45788a48127238c20d83c30782106423880931fba00fc36d840303a22d345ab855302ea2d9444e842d16be2b9c36286fb16823d9c405880d106e222c8b492032025074601f82eb085607422d8c353186110ae32183638db644f20e8c8e3083211c423282eb06161b5c20d802d0186024c20181d1048a27547338e7919aa356c4aa855311f90c36359831685d7238c049803f0856106c1e083b50a92134c0178023003a4e4420c80c304b60f0c2388fdd00fa100c17586cf14160dec4ca830d0b620dd41b18ac88b63168436b887910aa21cc38e8837200a16c49d081f30fc51b3e36d87e90dae148c1a986ce85d71b5c66a8ac31a8e356c17583750aa610b47c586fb095634b2505cffb0fcb06041d2442b91c6024c505841b005a10640b7802f01860f0c2388fdd00fa100c7fd87e506f60bac215830c94170ddc501c375133110ae36b873f10aa4e7c38e8885106e4e842158a190aa6263a4ffcbc906fa30c24fecedd06c916c635a92b08a470dbc1ba8a66861b0d8c6a642eb9a8e356c1868d6c84fb0e2c7fd41578abe154c692411984fa30c2049c8e308360f0400e802d005e1064238846501860d5c011803f0db6100c0ab830b135e096c8fd82eb0a924e44390850902321b449f780930b610bae20c80c3083600bc238846506160f0c0168fdd00fa100c0b78ffb0fca0dec1b18a33135a2d445a383790aa641b20abc8e308360ed41e0802f08321194061803f0db601f4291835711c6106c1e1801d005e106423880231fba00fc36d840313fe055c2a493910a120bac4fe8995885a1bec29641578b42106c1e183c1005a106423880c30da23f74201816f12aa35640ab89951ad5055e0ab81750aa62bca4ffc357231927f61ac8af693db3fa41b249eb8da22d145188af5169e2b7c2a986e106e20df483749e595ee0dc451949cb945e0dc457947e58fca270e1b583670562096a4e0c34f15a526be2a0934f114926761bb83751321148e2a085970a4622be26981810e42190c12d88ae932b22741c59351085926167c1870892ff1ad43f1497785f624024aac1d1048a46d24a9c167123b0dec1b445238a82148a47ec6b11f15)) (q (ReplayFast.packedGroup 6 0x6fc28986eb0c9a4bfe97f857ca71b286452c8a6511f2296a47dc6d300da059c2a5810f271a23ea9d9c8a5135d4e361b8873f10e622148028f3d1f0e08f49c690950a722eec35693d7135d4e3668c90d1837e144c80c4f878aa6155c68c4f3d86e221cc802873f110a1efc42a879b184608f477990950a721ab4837872706f619344d78bb89de70dc439f87bf10aa1e6c0df90191cee144c9a64c2386e206fc73b83531ccd23ee2a5810f184631a436988fb0e7e21cc44290051e0623e429c8c210d5a3bca781cc1b185a1bac779c64d0e4d23ee2a5810f184631a41ba824711f623e45774c2398d2308c61784ab212a2024406880111163fbc8458a8716f923ee17a8c69048e23e49c6831d024a302a47cc6eb09564254404880d1002222c845872706f6193423ec9af1fde2dea123cc6911f2306c61688fb0dd6144c2d0864d0e4e221444588211072206c9df86190afa15ec1328247036206f423e92370eb21f642034e8d837e39de15e839d259a4d4c4214e0b9f0e42526eac6eb0dda2eda50cc55321a127ee1b8906e84fb1bac3768ad8841707cc50c406d84fa4f0417d854b05ea3924180806d041509f69e082f50a963924180827d00db0dec1b48ffb1fd20a9c05b81d3032a01b49d0427d93f61b4c9e086c505f60c0c2a581430ad6043c13e835318d2382c6ea87130c9a18343368f6102aa3bb213ed3c10d960bd417d8e490602149c8c8820704f9382e6348c2314ca1bac1ba906e84fb09f405b8fab1c160da47f482a70471382e15a82ab047131a62a98c6893f74f0417a8e4905f615ac2a5810f1cce382c1bd83691ff60a9c15989fb15d20df45108f3d15c9382e9e082f51cce1b4c2a58e4906060bec0a1856b021e05c49d98e0b1cee3b947a08ef304fa016407a81a3057201c405b80c305221dbc7b081d3093e196477f8f5901ae02c2705d3c105ea1b4c9d98e6706060bec0a18e490d9615ac2a5810f0a4e464413e80b703a63eac746864d0e5a221441c93bf048a0da415c8e0b02be3c0a79ec64d057a3cf29d0d0870471082e9d086d7276a1b3c10553c193860dac0f593c102fe467a9e0c9c300561b0c1b58fe92722467a9dfc5a10c354e460a083408417082c9c853b586de0dd452f53a1a7422bd29d9d0431cb241a239ec6550e794ebe0f9827310524a0a92ad25513853f1e7e392ba90531e7c41453a586922e2a9d1c26b0d094e861a68adea73f11ec222526f90aa1684937426984d230329cecaed069a2b5a6a0cd41138505a60b484e2a72730a41b88aaaa723307c1a68bb6a58b458c9628618a1570194855538d894e4e32963d2c70a714e3629c92c3a586202253ec6d314fa0dd40f9938ba75a21e29b0d36117e5406e284901aa70314843865361971e0d1c5864d85a6c22ba46c28be4a6ff2fbc1a98b08a6f30d4c58d5365a6ea4d929bbc35316914ad695a8878a6eb0d4c582536595e20d245b9535fa6be4d941e5936d0a3210d29b6c36f06e228929b2c6d51dfa216c3fd927f022a2bfa9afd35f26c32be428c87c9115e10d29afcae926be36162028d8514a54d7e1a48b6ea6af0d345e2535383de3f32922c40507963bac92287f902ce20dc9d2836a9de30edc1ed4b17968a2cd458b8ef126a30f2c7ad534d86a62cd29a3c6f31f094d166088aed14ae1b4c74a5341879610d277ec36f1df909a65b88c0b095609a20f4c9c306d600ac0f444b996de2fec134c55104d242520f4c02f097207a299fc6d3060d209e36a83cb265a209c41287fb10aa12fc25291eca36b307c8da8b76a633043428484c0a62b140428184730ad93b8656e8b370272157c7704cbf803600ac65f530783260654023812ea547129495153058a263182972c50f18e54b7e624847f18094b760c3831ca5af0d445d752cd86f609148bd52c7a4d220220a3c1470af948ae3fd922aa4d70af41b8926aa5871fdc8efd1df24fd4a961b8851920354a5e25a86cca517059c8235289a4f2411a943c553094e0bd428b92691012221c823902124f3059c1bd9334a4d31fdc91552678daa247421a840324c70f1c22151f982ce47e292fc6e106e240641ca906ea457477c260520b99120d645f54cc198a629bc5f58c87198247de1b891f6a40b0bd48fccfe51f9947de32682bd24d547b660d83711539477e086831ca3bb2c1c582900f96022c345748a2506e2101436a891c997f04bc0cb4c8da01e3baa565c55727052b1665f8aad1596293456285530dda32328ddcbad19ca12ac8dac5511fdd46ce6a58bc3185646a63269052a34f0ef42f9519f86d647741b3519d901a47b27ffc2bd264e1a126a0c01b00563ffa5d3cba71a82129c5df518f909e213441c8f750e4e1cb43559204a31b0dc457e518b8c9a1bb4393441788de105a8c3c10d032515862b08afaa30b332477e5179822a49fa8a1c1e11aa944be92b86550b46481288ecd0d1cca32b2852c4a70a71065e0c9819701ba025a849d1fb1fd227d40b68383268a0cec37f8140a0ef129c7bc5047894e498a816c06100c60d02811c52315fa0dc451c50078a32324a801c3f727253e7e8228f9e9fff04bc6ac4ff3960e14645804fe78a3a14646374f7da6462c441a98bf69ee7422c8098bbc9eb7129492d4f3f99e642546734f339c7e0d920f6c02103da095c0624e519e66394428e930719d13cce7998f191925) (q (ReplayFast.packedGroup 6 0x206c80a48ff8aae3e1c9e1834d176522361b890d084d3091c0368beb04d240445f982f5111a12ec5f3488d8dee4e64603426997d6091c2a982691892308425584b91fde4f0c5bd44b98dd6154c3ff8803100e222c84a92790e5509a65f5806d0aa60bd412385a1097210140ba888d04d22db437c831d023604940a08c13114b087c1a042698aa605d417a83230dda09a42a481251ab2059c8d0880b101a20dc445861f259a1caa446ce5d248909a636c82691826059c37a81e88973301c25c93c316dd12e65fd84ab0aa60c8c7f784b91006059c44591e32669091e369806d048e2234452855312d223fc5448a3508fe22bc0df857e91ff1b4c1a988fe9417154c1b2836b06f6059c83789958d5a14e247fc55306e21cfc4429383102e0af458f847f0af6474428485f911fd25a69f8836f2309254e84a8953211523fe7d98b6091f332dc5cf8a87211522960368c850da619e4660488d97d623fc5f993f106ea4612123c6d300da091c353901124d6223453588a5151211fc1e581bf0a3223e47d848a5991e2442353c06d114a154c4b4899515122a8c23f86a7278926562a9864d1222101453f81bf0a261bac97f496985ea47e479e48a5a7820dc4779873f0e321efc3cf8c22848f091c80888a517d523fe52a8cc914c522962a9867917ce229460292df0796146464648f9a01a3baa452c911080a2f9225dc5192489091e6348247097619e461092df11f21a9e289857b02ce2054452933489770bd4488840517f647e447c424798d21b4c52d8f03048e41a2036c54b021e01b425d86a718823514560855306e223fc1a98b5c91ff404468181bf0daa341a353c6a70976152c0368e4911fe4f5c4b48b5b0dae4ed496349698a9612ec353806d1c9223fc539854b27ae19342a980550dee1b641b888bd12d212bc2908b952362047409183d31c7e26548c78a0b1ffd25a61a98b2a91ff1bdc36c8c3f185223fc57a85530c9a1b5c9da873f117a2214608918b270612bc2908b95236204740918b77187a22744ca46a78976152c036901117de1a9c4b48c669423154c95249698aa64f2a45ec5530daa1cfc648888523fd1a9e5558ced06e206fc36a86a68977152c08788bd1946152c087806d117a25a45088d0b1c92154c02a86d316c612ec51b81bf0a320dbc80c44bb897616842a986d306e2334c39f891d192220344428617208e08f40b38d4105ce0bec1058ae496c7152c0878a790aa61b4c37b854b021e1b641b8873f10aa2214412898f1cd212bc2908b952362047409183c707a648dc4ca81f316c539a61a98b309a171b4c57d8c4914ca0dd40f9885510f220943fb9237078e2e548bc8c169423152c087806d117a25a42a99011142229949e58a989423152c087806d202222f44b485530da6284462492a51a15341e28c90189423152c087806d20220bd445e89690aa61b4c37b8a1106e2334c39f880d110a263c6838d4ba3f2411a683c3711a0e06fc80c850926f528462a5810f117a2fd24b4c6d3185e353c4b383531695259e6178aaf06e225a44b386f70db20bd4439883506360c7489789711a960ef496a84b5076e16a41e248bd8da6152c0368a1127aa4ddc2a9805527ce4fd445e8a35115e1cfc4398885200a08f49c18a4d05f64fa47348a96a7eb4ddc9ea8a1126da4fc6369873f10e62214802883519294f9e9bb93d514221b4c1b8873f10e622148028835192a4b1e2a9854b0e7e22149c188790fee21cc802805500da39249f492c727cd4fbe086927ea7d31bdc2a586d9095e14845ca91b1023a048c1e9899519394f9e1a98b2e992b154c2d0864d0e5a32543935377a7aa28449bb835314594dde50893d50a964ddc1b886d30c9a094c47d81f316094f56508854b00da40449358553111a29ac9e5c1bf0a3215f440b939f8fea201c963d27f208e4a2e08681671ab149ae4468a6e942328445294e69a5163502508ca111c921b4c0368beb0aa60154734926b15f20dd4950c115254149ae0368a111c922fac2a980551cd21b4c2d0864d19223a361ba8ae89923154c39f8873110a401441a872d208e186c1bd8c909cd32fcc36986f70a961b645f384af0a422e548d8811d02460f4c4ca8ae917e217ec74a4a1194a62fcc036901117d6154c5f386d30c9a284439f8873110a4014944872c94232fac2a982f50c9a463c7348a111cff1684342826104d639fc9df4a11942201b2734c64d0a9601b48088beb0aa62f9c25382f50dee1b642848e6902ce4b1a734cd5906d649540868245094639a49df48fb88060af41b886d30e321e7c13a807f1086215441292370c2e0f1c9cf926a911b1b4c1b8873f0e321efc3cf8e8c8d4f1cfc38c87bf0f3e39da036c06d02ce152c08788fb0d9e1a9c6208d451a561bac84a880d111608f43958a8717ad1a9e47d806d02ce1b3c9ea888d27963cf435386a90a722034445823d0e4e1cac32693db86f626bc5ea488d8d9e2aac6a18d1306e206fc32686eb0e4e221444687990f8239dc9ebc35316894f563678c1f11f230a29e9d3d31a2e2ecc32689af06f61cb29e9c6eb21161c9c1bd864d135e2f129e6c07f078e100c9cf538d86ea382a47dc06d02ce152c08788fb14324e349e58aa5155e42540df851324a14f2e50c93c114da4f163759095101a222c11e908b0e4e0dec32689af14994f0650c8a9d155a) (ReplayFast.packedGroup 6 0xdec28491eb0e5525a6904814300560c0c4e1431187221a5c036831110334fcc40c837520e520662a98b3d1d26200c4008513111620642be909120850c461c886970ad601b42a5810f27e605144b4831093ab49848c543118a96043c48893f311f20dd499e866d06220d2452743118aa6152c3268f1d06223a8c09182070602078c0f083650302061c1bd83a905761412488d3f3122225a6187896592ca4cf49b1496584fa154c3938885110e20e440093bf04ca28ac7828a209223154c9f988f906ea2444326933d0cda3c741888ea32442013486f4911954a293c7fe8a9891f3154c9f9827d267a19b49b18eed0e4e2214445882110364a0c2fc87150a1205342be46bda0ce4a0a34bc06d27e61b6417a920506360c740b381ef031204940c081870e420e941d4837b11f21af4323869726d523e62a9888d110a221c4038801214a46ea446d08b20262ee235ec10f07520aec1d2837b0aa6141435e8885100e429479f46bda116404c5dd45058aa6244432684030e5a463c343888508f6208435e844487230e44282470d86922912354c54b021d1a9e5a4837515591416582837514dd12e68c593d2872315ac03693f30db20bd4902831b063a061c90481ef021a062409281810e420e941d4837b057608c4134c39104d20f0e8cc864684d3043c134938e8723345c8b68cf084d3168432683910e5a463c4428687104220e423d82688723155c6384269a46e18641e38247880611120bad3bf20721cb2036c06d048e09a41c88bef19020f0c2a9937902ea2d6c55f86d70e7e205c4278885047a2f5425c93c31add12e623f93830af63d0c4ea8d6882eb154c2028cc91cca05d436a86d716b22cac9c08b5c88fb47fc30d43c387222fbc64090110786308c20cc6d518cd0f0e6558c070aa606fc36a901887232fbc1b88a7284d301b4123856b04d20e4420c83c30d9e11f425c86d716b610146648d8301262d7225cc73f1cca2214694823d27b6422a23eccb316361bac36b906f06f60df44d78b9c878701b412382690ad60e4420c82f50d9e11f425c86d5078639e468043c38d521b6420281752562360c406841b07820f0c44586cd02fe08f437a8bd2897301b412382690ad60e4420c86cf16c611f617a8cb3037e144c80c86d51cf232aa20ccd130d9e1bac20c8b450dae41bc1bd837d135e2f0220cc2f5037e144c80c86d51cf233b21c8cc3f180230a420286cf1cca360c48881750832141420d84710786310446f8c3c84d3091c9da826915ea0dc45184269848e4e4c38b806d04d20e441b88a8515422afa1c8cc3f183e310460084050d9e12ac25c8175236a1be49cd4269848e01b43538c3f18023324614424780da1b4c1238269111a0e4423e870d10aa209447c8e6512ca2c3453b86f712d231ac2a48521172a1c4c1e385f9095125a69e1935e92cb1b4c1a98b6691f323e466c8b1f27864eda47cc8f906a6289a47cc6d30aa61bdc57f8e950bf2406c389470d9dfa0dbc1b88b671cb2154c202900f02ea14843868a3288fb01b41238269111a0e44369847d11f239945f948f9980a23fc6c28bf888fb01b41238269111a0e44369847d0c130dd4529447d88fa154c5b38af9080a403c0ba85210e1a279223eca5506ea2baa1c8c6d308fa23e42a983911cca1cfc442823d0c122ee49e18d308c131b4c43990050e7e22142a986eb2116254c7b390950e4e0dec7f4853502ce19244d7859d0b3e0d9c5ef8bdb0d8a18242f743918aa60dbc1b88e5915de2d9c20281751ece28cc40688070e1a222c40b850921160e442be48f988fa1b4c77e873f110a154c11e88f90b42247429a8b9714fe1be43698efd0e7e221411e88f9131e25944b3d33b1d2914d643990050e7e2214375908b212a259c29a496592ca2d9a23ec96914a6154c3698a191cca1cfc61087ff110a12ac845837b08f9286636983751cb22bbc2d084050dd612ac7b388091016203441e883711160b9c30f9203211525a62a986d3180a29545fd8aeb0b421bac255837520de35747c2896786f6059c9c3488d94de32140368269111a2fac1b88c5312ce23fe37b86d30a9214845ca8713078e23fa4b3c6d306e221544128c63265a07cc8ee488d84d2091c3698beb111a286454e8a2d0dd60dbc837837b06fa26bc522488d8da60dc444648ff8bf23f1a446c73f110a23fc4b4888d135e0dec845934c84d3091c036826912ce28fc808855314d20bd43698c2306e229dc25d8a6a984706fc2a98e65203214646354a698da606fc603901906e229a2603c519189d2dde20290c6947f1b4c51f8553037e2d8c1b88aa1154612ac25c85131fde15f45bb8a4c954306fc2a9840502ea301c11e8c23154a290c9aa8aa09847144c9288f66980f2214445880710363d9c2be8aa527522a825b1c1bf0aa61cfc80c88850a12144c11e8e65203a2ee251fc553037e2d8c53f84ab0972144c7f7857d147e2dde9d9881496c706fc1b8873f20322214289823d19724f0c5cb496784d20d3412389671a9e4f0c5e2496780da1b4c1238b630dee40445bb826905ea259c1b8885518c62e7e41283e12659259e5b186d3048e259c9e18a4496f704340f7831e96ef4e646624b6384d20bd412386d311fe25a44468ac18df20c6c18e811b150f05041a08a6384521c3a446cbb3111a29124b4c37d0dda08f4837888b23da)))) (q (q (ReplayFast.packedGroup 6 0x994134827c8a7f0dd454f8a470a7e2ae2401cb3716aa157c13e888510424cf43bb8b508e1b2d0c1ba8aa88723152c087836927e601b417a920506360c740b381ef021a04940c083a506f60e442168bb51a46337c376864d094e1ca444288210fea4a0c26085f9257910b637584ab0abe489c39543919a221c3467588850fea49ea1b4c06d06d21fa41c889af06f61b4c63f938518e50e4603686d306d21fa41c885a1111a200c2168873068e40145cd8bb5080a2ad2401cb4315ba2cdc1be9384872301b41b4854b072226bc1bd880291bb00ac72348038a96043c3f486d3100621cc7ba8353166e2acc5aa47e98fd2272a401cc27183a2bcc375855f0fd241ba1c8c10f07211e662d08885111220843cc88390e8248dc13a8619279a1a1a29fc6eb0956157c47c43918b421b4c4468391145e2aa454f8803148d0e4636983710722334c439880d1eea20d429f864d11f6414c0f98adc911b309c60e8af316ea200e37584ab0fd24b9a386cd11156634f2216cc5b16850da617a8e790e1a0bd4369806d06d210b41b888030df20c6c0f783070bf22372216caa9150610b4548480380da0bd438683690da6334c1b8880d111a200c0b3919e900721cc7ba8ba7100641dc11e855f1961200e4018cde911b34446758cbd094a143c08b436986d2303a386c2f51cf2152c087806d0e1a254c902888d02ce2aa45488a47153e2ae43269053094e157c913495385ea1b6437c81e9063605b40a08341045223762938712911b01b42a5810f0e1a152c1b882f50da6334c42a8873101a20dc7ba888d063607bc47d853e911b2f3c69e8d231007157c11e470d984e30746078c39094e1bac2af864d0e4e22143fa880724f64a2c29c442d953e143c9224369983a143c1b44391979e0d1c5aa4369984e49145ff43118a9204946ac427d95ba462c5aa4269a0724efa036c06d27e609a440c827d06222d6c1a48bd4862309f4036826910320c449f9871116121b5c43c87f70e7e221448885531cca45e45d48cab2316152c0878d0284fb09a4188806d27e609f41b486d327e621e43fb842d22f21c441a48bac86d31b4c37b88ff10f21fdc1b493f11cca45e42d08a7d0a96043c1a48bae86d30da40f9870c86d316849d6427d8da601b4134881906224fcc13e8b491e0e237457186ed20de0dec1b48711165d0da64399005208e14640b3901906d23fec0d78baa84fb1684369806d04d2206418893f311fe21cc8028b050aa64fc4732827d094e411c0b38ad30e7e221437690131f0a0dec9c3427d96621aa45894269862201b49f98269072209f436b88031a862234694480380da4fcc1888269072209f436b8dd50d9e200c488c3491781200e48e873f1cca2214393864d0c2a14d465986a91a5509f63678803168909a6188806d04fa09a238bc2e90da61a5c25cc4a30fc509f69f9827d0a9212e4216871706922ee238bc5530da621cc802873f110a1ffc25590951ece254c0b38535048a1acc1058fef149912e636993f30b4212e49f88e65123a14d438b86a906922e5a38bc349177512e69f984b906922eca25cc6d30e7e22149f986eb0aae12e44f28349178d09f613e86d327e61cfc43c87ff110a1fdc38b888d22f23392446d3f30e7e22142a9888d06f621cc802909512a6059c03d90891ff51c5e68b8bc519e21bac2ab908b0a1612949ee427d8da6168439f8879110a09f435487170aa6399448e898f0a6a32d453f86f503e64eb238bc6d310aa209438b8a9d19ba472c65747178dd6155c4f2427d8da62154412873f110a21e42d093f304fa4fc448e853519ce2eec25393a684fb168436993f304fa2a7468c81f3267a1ddc68a427d8aae12e4679827d178d1a5e17486f3107909f617486f325d909a6369831100da4fcc1348e6704fa1aa439f87ff0e2e1b4c39f88850d2e263c8048b468d2f1b4c2d08e65123a14d458a427da7e609f4369873f10e61ffc44290050e4e1a5c38bce9316911a5e36985a10c9a2d2c59f8521895614d4958426980da4fcc36c82f5240a25a418d831d030e06040f7810d024a06242b583a9074a1c8415d823106f61a5c134431180da0c4440c852116120dd4539452180da0c4437b852112224e641ba86f727e61b6432387210a924cf438785f914de1c5c5628a88922314841ba806d06224fcc2a5810f0e2229bc53b87178aa60dd438b85a114d6129c53c8a3d0dda23e617489d48a4301b418888190e2e4fcc47c8521161a244458045218dee15242578521172a133c02783db023a0ecc4b2c13f0a0524465828519094e168457f8ad309760f2c37682e7253123e6036831110322c3440c854b021e23e49f98b0f144a2b4c37b864d231622243a0933b1cfd23e62a98b0490331bdc17a920506360c743878181205d0c46036831107221b3c40c93f310060dd41a48a4890072ce45ad8adf09563fbc3ff8803100e222c958918b080a2d743548b1a90332d141ba8aaa872301b49f982f5240a25a418d831d02ce04940c0856b07520e94118837b07221b3c6ea872b110a201c852909519c10e465e08d130d9e3982188c06d0ad60e4434b831110324fcc47c83751222154c4b28a430dda27924b2c5530dd62792488d3f312d21b64323913d122123e69f9855304fa23e44f2896491f34fcc13e89690aa623e44f2d19905be183c0d783a30e2a) (ReplayFast.packedGroup 6 0x27945bb89ef18111e0e2d086d3078621cc41a836b048a186c324873f110a0d9c1bd908b03d6006c64b854b119e07b440b855320de1b7c357820b27b21e0c9de48179a9a400c68d478387ee17da1e1c523231900ee01d8023192500ee17a802302ea00ec32d83c314a22ac432c87f323bd196e17a88dd14a90f0e0ba8023078635445f085530a3219643f988151d2e49fa32cc5531eea40149449012878705d417a83c31f9a3f940b392c3208d0f0e011817505ea3c4c5e4831d05ea14647e681ef0dba04340d88cc70a7e354c32c83c31a361fcc2ab84a5252519664b686dd0c9a0c1c2fd89711a9a12ee25a85a90c3906c61e58429265900ee0ba82f5004600ec0d88acd14ce14640df8ab10aa612ec2be8a8b102e152c9cf41b180461b4c0d88c4b142235420d8c2f51e26008c36981b106e2334c39f8873101a221441a8c971a960dc436e896d1a9a14640df90190aae346c18d831d12e215ee25a921083630bd4011890b121230c42a98519097615ec99a917b02ce0914823880b100e20dc40b81b1277d15ee17a8023186212ec28c85531212242c1bd920502ce411c40688071116205c39681b18afa15ec326865b0cb206c40de90a680770bd40ba802300762ac45338a510aa60df411e87bf110a059c3fa8fe527de0c7a01dc02302ea1b74369803b16fe2f845e4837119a616845bb8c91123a4fc44068ba10c92195429a8be3208e152c3208bdd177a059c37d89cb21de401c933403b92be1b4c0b88a4d266a45ec0b382450dda2fdc1b8837d0e7e1c6442a8e4b20de3f343df88850f3e209403a855d0ab607bc4b5905304e609c491b932d0cb6032c01d8782949b0bd41bd8fcd1fca059c64487bf8aa6411c847901282eb1b4c0118cfd153629340ba8b3306ea29a45d889f50f7e29746744a6986ea343436986ed19ea154c88e93f11d2a1cfc68785f9110a19048de872682eb29340118cfd05ea237467a8175176229568fd83831fd227f437f8f1082eb154c36e8d0d0b422a6c902816702ea0dec8bd82450a0a343c29f8cad080a4b6a282c64d2316099681c861a82eb059c376855305ea1b74369901320de221440391a1080a32b42a5853f1a1e19340ba826504c24b742824a4d804633f454d8c1906e21b4c67a8553037e3f9c80c491192222d12525ca5d19a1291e9fb93b09487180418349c186aa2702468ca3f06aa234251fd30f15e1286629192a0942b45345b449ef942a2c8a4f2c119169927562539268898b0f2c3f48b7b0989272e17a86dd24aa0dac3638fe90bdd23fe9a987ba860f1b4c47f873f10e60c1c42788350d0a097c9df495f869a312a4a9ca41069628a247fce7f109e208441c928304ca4efa47cca2906aa295a451c2931dad0c461a883108887110c20191ae913b1b4c44e85a1159a4e346a8489d913a0dd4720888d14a1227643c885b0d2e203484a8bc8911b1a5c404480383e60dd44f78e3d0fd31b4c95a47e39bf21c223dfc1671c1633d23ddc7091f064a0a386c6010e12219441087f525062dec260453f8c823e320b4c6f302d10f0e8f7927f1a350c461ac8b7082d304e40b442eb879631720b4c1690a7109a673e923680db04c49964023804601b4645402386224fcc036802304d20bac5a9431180da008c1348b5306a630da134c02300da0bd41348819240a348418e8167030234ec1d2827d86f610b2134c02300da2adc3698c3706e209a46668d3b10e6401413e8cf920220c44690816706d312ac2af853884fb1b4c1b888790fee129c1e5843502ba130a134c2f51cf2008c036854b021e34ec6b18ab7186e0dc417a86d319f2129c39f885510f21efc3cd87f71cee0c7408681630981008e369806d0b42008c13e826907864fcc3888369145e2aa4541931b1522291c25381150dda0ba494a84c2878709a413e802300da1fa447f87e90dee1b4c1e18aa915064c6c548843514963f1a1e1c6d30fd221544128c6507862ddc62a43c39686472c65e4269804601b440c8a7105ea1bdc3698269063607bc9cb427d804601b413e8a7106d30da458381f30dee1684369938a86d30dd458342ed8da623ec129427d804601b417a88191e2609f4538901105ea152c08786f70da60bb41b48cfb094e21cc43c88350fee44bc6af83918c1a0c7498c871286d3152c9a986d317da23ec326825285db0bd42a5810f0db2309c4af8d3d057a1934176831b063a07bc3cc8971096a227469c91d3192d0bb61a68bbe84fb29c4134c37117d9008e2d086d300da05c41b493f30ad60bb41c883c304d2008c13e853f153e2ed459b8cb103e61bb4174840510f23e1486384a319be15243f1453f8b421b4c37584ab0abe3e2c4518b1884fb09f454f8375166d09f69f985a10da6157c13e8b19080a25a4770427d89560dd45418a47080a1a5c8964269a7e60e34134827c878716843698b43155234445df870d03e61bac17488030a9214fc7c2439185da0da436c82f5240a0c740c4818107861c82176c06d06d24fcc2a5810f072209a44468171071a09f62d086d310e63dd413e8bb5166e348c37682e90c9a462c7c2853104a509f643990051eea1bac255855f270a3e1413e87270a720bb4174865b0f7522362d08b43155234445df81f30dd6200e17486d310f23e1438b853f894a33aa134c5a10da61c3429f8a2f166e2d54401855f0c9a)) (q (ReplayFast.packedGroup 6 0xd445e647b381ee12ec2918359186d1dc629188dd06a2295456e44bb897603dc58344bb8ee2148c07b88dd1e260c6c0f787b30f7e4a0c40f8f75106a325c25d47bf8f6617f425dc51b0dba252c67b84bb0a691ece78c8c648ee3148c37080f70e72196c18d831d03de3f943dd81810c0246641a88bce8e73148c07b835917d91c5e2af809c8b6348ac669452381ee008c1e18b568973423427143c39cf200ea188c6d30785082e1a88a4081ef0c4407b41eb86aa296207bc1eb0a3a03da0bac64d148503de25c820b03d605d446e80f70b62148a357c4a7013916c61a88a5d15c502764328863100e3dd404e85388a47148c75f835116c22b8c10f8f108a472cf44328863100e1ff484a8a091d2503de2d084b9041607ac0ba86d30aa6490429188dd0a0a154c370835115ca2b6416f895b01ed16961228839277d148e52e852186a22b4a282d1fb1fd23c4225cc1eb0a3a07ac0ba84b906b2288a25cc20b03d605d4369855324be2ba2251c3590b4903de2558171085a422c0b38885110e270c42b880103aa03dc27187390ee203d21e1c7071d290c461ab81ea841707ac0ba8357160907ae0ba8023007607ac10586db095e1524369855316220f0c0b38a7b03e60dd443c885b101a0c4429c43c38da60d9c1b5925506f6091436f86fb0e5641bc442837510722b345648655277d09966bf8ebc841707ac01d8549004605d4369820b04ca47ec4fa8fe902ce30cc36186fd0aa60f0c251880d1c8214e40f983750d621ad43f344a39116216c1ba8acd131e2b221e1c55316d22d045b2919d212909960f5803b0a92008c0ba86d30946059c13283c31a662ef455385a105d21bb40f9837510f212e47c242658aa62d04216909506f6202c1b28837048a0992251c5530da60d9c1b5837b048a3dcc442888710721cfc1328375159a294455385a109561d4a132cb6915ce168430f8505080a09945b543c389562272132c8971645082e0f5803b0a92008c0ba86d304ca148c43c8873200a154c50582450416059c720853903e6128c188c6b112fd082e369873f110a0d9c1bd93850e562a9c357820a84cb1b4c5b48a3915fa2d042d083c319a6203429041eb804605d40f58265169a0d2452e8bc884cb07ac01d802302ea2ac46a88d1b0b422d340f983750aae0c445e491fb048a3fa461986fd1a9a1954132898e862316842a486d30e2e21e20f5c02302ea16c45a64175804639e401d817503d64a1c32d83110f070d445e2465982823094216837b13d90d167f483448c2b30941b88aa68afb30c41b88ab08a6b07fc10280308623145c94386e111fe196c300831b1fca0c740c0919906a22f1a0f5d287241505d601d81eb0cb605d4167c351175905d60f5803b059e14743708174859f196c300831b1fca0c740c0919925ad09c67f28181063907ae01d86e10da207ac6788c15152e154c1b8906f10e60dec1be9005266a2eb40b3909519ca07b637f89fc83d700ec188851d0dc223fc2fe83590dba237478988f718261bf410f831b063a0d044b8857b028105d61f087ba810b0dec4fe403b804600ec6ad8ac31a0a35c436a808505ce0bd417d8b5f17b20dd43768d47094e247485688bc810b008c01d8d050daa35c45618d5b010a310c6a384a702ea2d7c1ba887310f2247445e90050c2a411c3a9816713ea2f620bac5531ae2196c5ec85190cb21fcc40a927f0afa04340d7831f1fca059c82387bf101a0dec445917b231607846b9825b059e0e9a042cd050daa35c4561897b06e2334c39f8873101a221441a8c971ada351c2a98e65123a22f45059047047a335430a85350c9219347f4816717b2152c6968d731fca270c37e8641003600bc0f585f707ee42740f680891aad00ee0118c930076008c0ba86d30f06021451c8acd0b4209c435f82fb14a22ac42538753101220ec4439369192a1014567853f151509c60118acd1562129c2a9827102ce411c404880b101a20dc4458c9715921d4c4aa8a508ea70ba4376883c84e327d41b38a5106f60ba43769261202502160ba803b010a0bec35f82e70da609c41ba81f30a6f1c643d98115062d09c601186d316d22b9c2d086ed169a129c2a9883d101220ec4438537192a10145b5853f164502163c181750076008c369808516d235441ba85530e7e21cc4429005208e059c4fa836717c20dec809408580461b4c0b885a104e247ec1228fe90ea60dd439f8873119e221441a8c9701091d4e4fa816723f609145a69047101620dc30d9253277909c62d080230da605c440b837503e61cfc38c887310aa233c44287b3200a20d44128c97010a09145058bc905d21bb479a8316810b07cc369837510aa209491b83cd10e620d438c879f1d2a168430d894d04e2193406580850ea620c4303481780462c423c1c1750076008c3698783147228645584783804605d401d878305ce0bec50a89e50da60f0c4399005208e059c25385a1102e3e142a5891d117a1bb430b820b15cd1e0e01186d302ea00ec1e188790fee1e0c5b491791aa11e0e369802302ea00ec1e18873106a401439f8885192e233c3c18817198e2c8c66b88bd208e282c74a86fd0c92059c7f485f90bde07ac4e14783804605d401d83c30da621cc802878302ce411c6444783804600ec46e8f1306d63f944e18fe90f05233e3698e650fd207cc5a648178786) (q (ReplayFast.packedGroup 6 0x1ce213ac07f0a8a15f4558896d1a362d3437581f30c2a060c2cb857108ee3eec35085f905764a0c41482748c2b07cc1b3836b06f6091413993af0f2e17e47ba930288871904369925b10aa0f1c412844287231b4c011854507221ca41e18615189a2b3c45b8d348c2b193430a86eb079918565538c250c2a0bb2394c0230a8a30c42be8ab11a36354c15e86eb0c9a22d45a681f30f321ca41bd8365048a473c9df48b59a361bac558857d1862237401185450f660dec4ff83651fd23c3a3d9c64d057a1ca41f0879885db0bb492d85b3060d0f2637586ed17790e46011854519d22a6c60c8d0f0dd60dc467a855f0f6607bc0f9831b16650bc632084911f6e024c2378fa681e71bb42af84ab027212e48c5401391ba004c1e493f303da059c079810f094e31e445a8b8e821f339447b8bac81e7008c00983c90a8a043c07942478ae2122c2cd41ed8046071c2a29205260d07a607b824681e703cc36f86f503da31ec64f83cc81e70e4425393f30db2008c0f4816705e203cc63d8b91116b157c0b440f38c9a03cc5c2834916050e461c886df0dea4d9c1e68a8d116a339a1c8d3f30db207a40b3839119ce2ebc47bc55f095605a21e4c013079229dc467c6d317e622dc63c473d982a2a5c45b8ce48793008c2a2810f00260f2447b86df0dea233c552873d079923de0118545021e004c1e486d903d2059c4678aa514ca10b41bd837d135e293a467c6d317ea31ec45bc3710e710f261e486df0dea07b632683cd14da07b463b43c98792168436c80230a8a07a40b3864d258a03cc5f48a6d06e223ec18385b308690f260118545021e1b4c1e48f710e72339a1e4c3c90dbe1bd432683cd151a22d60f68ce2879b157c079872702ce22142d2836a87931b640f481670723193463080f38dd6157c25592270e4d004e0118545021e004c07986f5190a321c53781ed190503ce01180f31a2e33c417886a727a22d22178c1c706360ea4119870e83bb02e42b840f391ee29ba009c0230a8a043c467839106461be44d7837b17d6321436985a111ee22d445b8a9d155e193437584a50e5222143fa88390e7e215c25f84c1277e0dbc1e683c901e60774178801291ef321c38785f90c9a0c1a1c8c0230a8a043c36983910dea23dc47f8aad178a353c6a4837106fa24268348fe091ff23dc53786d306e21cfc42a8885106e325c8d948f7985e30b452d81ed18550e465f59357004615140878beb119e0e441a3836f148a2f1c0f9864d05d90e460118545021e2fac36988f7148a2f1c5d98adb19a607b425287fb07222f0a47bc0230a8a043c5f586d311ee1ab42528d1923da0df4326926c91ef008c2a2810f14de1b4c1b88cd30e7e1fec44284c1021a0c748d48b4a919f008c2a2810f0da6233c37c8cf319e22a3c0f68a1d19dd233e6798cf1151e30345d2864d06e241a4829488d8da62fe460a8b7118163de42d0888c917b05a45c0489d8796314a41ec34d1749200641287768ee334346258cdb06e2045a391c539101a334c5b881691815158e68d9351198d12ee1b88f5a88fb2c5c59343c3894e12ac67441ed8bf6192c18340f78926122c062403b8a2a3472011c0f7191603dc01d81ed16b6008c2b141ed9cf6008c07b803b1ae234041e181ed17aa1bfc6a1928716b60d544fe8383187d07b601180f7007635c40f68d008787008c07b803b1ae234043688abf1a52155c1e182fb1a864a1c3918b5a8787008c07b803b1ae234045ea81ed9a864a1c1a58b5a807703dc0f6803b05f60bd438e41ed878611f41c181ed0786200423ec47d007603dc38e447d9cf20f0c25d8a5d007603dc23e871d86a214161ab8ade897723741e1850501ee00ec38e847d0d9e15ac01186d10a5225a4772891109760d2c5248bb70e470dd43b844bb967204e456f447d81ee00ec1a884ba878700ec07b83c3007603dc23e851d119e0d5c57a447d9cf21c8c01d80f708fa227437f88bd107a233e368835514622d142a9925e917b1b4452f8af518520dd43708553010a41ba44ece5f13d520f628b8c668e4700ec36880f7113a20f439185111671227673c803b01ee1c74368847d0e4620f69da8355183e30a4634877088fb0d6423e47238da228c457a8b390aae497a38ed3950a22338225dcba9250e2f0223ecc11250e30a21e1c2fb05ea397c737403b81ee008c1e18b5f00760bec07b80230e4500ee07b802315860f0c5af83750dae00ec6a385531cca1cfc42a887319aa221441b9005112e282c6b982450c9a11f21e1c2f5078503de38e83570e3a12ec07b82fb0046205e1a48be08e3b12ec07b82f51619148e16f895a8977148c25d80f705f60bd4290452386ae12ee291803b01ee0b9c365802314f6152425d452381ee0bd440b44bb8b421b4c38e40f7804603dc25d852306ae359239cc55f0ee1148e2918738900347ec7f488dd1e211ce607b8023100212ec52584bb01ee008c55d83751a7e3494255873917a21bcc41e473981ee008c39c88011a7e349425584bb15760dd40f986d323f627d47f481671a4e30cc0ab8ccf0dfa225c6b08d670bf647c4833898e907b168436992e69003148c25d80f700460d4c61d47e78df61b343dfc5a9262d1ece32682bd0f321c9a3b8c4ab10b64e14406837b193214e239cc03b0a470d5c25dc73901ee1dc473c852301ee12ec5a987b30cb6) (ReplayFast.packedGroup 6 0x12d496a83c485db2fcc0ba8a5b05d31b84253870c83db07b41ac8c1484f3193491792b683db1b4c0b98a9914ae180474d838f240105ce1ac8175182d04662558fec8027008c00981ed0232045c0b942758796317a0b9c6bf0a7e0bec17a86d3204610e40b9914d0b4209e42538275274e294213ccab106d2331a0b9d02302e509d60f9826907962cea08cc01303da1afc011854502320bb20b9cb2316d228e45bb8b4c82330bec17a82e704ea04640b98279194905ce3698a9b1a1a2ccc5d88d0f19ea0dd42d090cb0c9a1b4c39f8253110a14c48c5411980460bec17a8545204610e41748119094e29ec653936102e62fda1a2c5450e42110495c42e9a0462bf45b48b6b14722d34253817284eb0bec35f82e70046151413a872105d2329401181c70da615142d083c919120f0c3b187ad0fe62034260810d22b2064c220816724ee4d3a174c2f519d2343467a83c30abe1e5a13ac2fb05ea0b9c8118d7f0da62d345b48b4115ce0f0c2d0934684c3005c0978e3a83db008c94f8023060607b413082fb05ea4d82130c023060609840f6c1c703da0d7c1d2426185f60bd4173826126ca09d41a282e914a50d1636286d312cd09d613a8a2485d30dbc25385a10da621e45368697147909d625385a10da62c0c5698ae90de60dc47c2426185f60bd40b4d39d06a62f9a009c01300da3294130801302d201b41a2826102d2004c036802305d2071c789854512da09d41e6848f092e3fd40628385074d0f3632391ad079909d6009816900da008c130896d05d2071c2d08f130a8a4d3c13a8567235a4f1c32343cd9562331c5a6837506d307cc3f442e985d20d169228c5e85db191c39042e98da615f45588cc710f21fa43fb81f3098a2d32130c01300da31ba0b4c01300da3294130816904fb31bc13ccc89094e16843698a7b16220dd443c875314ba2e4a13ac023038e23742a2934f0b36153c2749099260e09d40b38279232e2d3213cc6d3094e14e44048b930ea62c4213ad1fb07060d12130cca502d231bc53d80230cb61b7429f8c89094e15148d681c70da609d423d844122b2043426087f90ff620dc3a0885b194e19343438261277d09d62538023038e15149a7859b0a9e1394274925502ce14e4406888b194e08f68c58b9282d3329453d8c6f02d2008c2488641126632248118545047909a61348eea847b129c2218b1082d329ec63781692046008c2a28bf71912129c65381738c9a0bb20b4ca7b0da605a423d8bf723ee329a0b4c6d302d22fdc0b984a70b6105ce37f86dd11ba3c4c011854512da0c7418d8fe50a6a061c96a83b7088905a636980230a8a2fdc0b484a719a61fec40684c1021a0c7c0f78fe502ce458c47d8ca682d30dc44ff8bc91aa61bb43d9410f86e21bb41be87b280db4a7c01140138026043c0b9816900da34cc66d8d51094a0f2c2af84bf0fe6401429c8167047901b601181c70da615142d0827504f249141e58ab11a3601b45a64279998e32ec59183c30abe1bac17488e3174109d601181c70a8a196c13a924507960f3468d4275998e32ec5d0855f072105a6009810f02e633a46868cad047a059c67a83c30abe10147bc880b106e45a412291fb02d22ec211ec023038e15144e1836b032a006c13c83a882e705cc11e83c30da609d49228771159909d65458cbb116e302211ec57d0ac505ce3698ce9153630641b8873919e9043e011854521d2191c0878117838e4662087c6d304ea059c08b810f02e61cf411e8c21154632dc1b89340847b129c369855f0a7220243fb8eeb079608f460241739986345c67886a726a1043e08b827502ce23740a087ff02e6043c3e48eeb0fe640141b488cf154505ce6168d17155a33c444e84ba822f008c2a290e90c8e0f8408b8173107a302c592834727862e8a0b9c27502ce1b4c0b9924517ca08f677e873882e705cc13e89ae82e7157c25586d302e614e4406888b047a334c5204173911a2bb208bc11719ba2a746578b3503e6209a08bc5a10046151487486470e464f0c25286eb0da605cc23e92f717320dbc08b41738da62ff45b9817315e11c8e6068b2727862af2036c4a503e601b21f0c27502ce23740a087ff07c21c8c414883da48a3142414cc0b069a2e8a391c6d30abe12ac391924511791c8e255855f0a7220344458829047a1c8c5204829895605a45b843e18da60f8466e8a9d183647b46578cd30ff613121f0c829094a20f41f08a80907b20f41b8889d24b520f65fe83e187c2209a414c83d18191ffe37c870f063618561148340879b129425f8b9f0ff109d601185451fca270c18d8cbe8027008c2a2801304ea071c1e684910b2e15c423b8023092219049e743cd84ea008c0e386d30a8a0f346868acd1a66354439c855f06ea2da432d839117c10f3613a8c8907860f3463e42e98d2e0ba440487ad0a721fec0b3918709810f3637586d30c2a1ce41e6864d159e0dd45b547978dd616843698d0f166619343938885110e20e434b93bf1c862ec230ac55f0dd6008c0e385450cb618541e6864d07222f8a30acd0f1762193409c84e38dd612e43934391894a1bcc09c816909c6059c3ff81930fea38d213ac6d304ea2b346998c4b06e21ce46a842759e26008c1c8864112660bc432089332046124404482750786151430a8b4119d22a9c221c1f30885185681182750da6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a418f80cd018603ce2b88592819b0e2c8bb917a81272a6c2878aa68027008c2a280130db60334390820b004603340e388e30046004c06686db0872147c07981e906ae14fc01181c727123b3c38488631eea1ff404983a9074a0aec1bd827905da4082049cecf15c612ec0498b3c81e70334011854500261b6c39083a701e6082e105864681e7008c0e388e3004610e429288170a4a147c36d853f232e31f45c980f3194d0e9e011854500261b6c066872103d2106c32383a70046071c2a2859b0d320ea220dc41b0873008c2a286db0e42071c2cd843d088213340ca84af0109106e01183a78a4a2c4207acbe902722db2066c0f5019a07a41ab82fb094503d607a8013097e03340f483a70946106c36982f088371b6c011853f0a8a4a1425786ff02463bc426643a78da6008c28f82f195d22c14581936d0e710bb65a5855f167d065e3008bf482330d5c25140f586ae03360f48439019a1b1417d82ec819b004c36d8023097e14fc21c8545019a4a142578123099a03d437f8ef081eb07a400986db097e008c29f80cd250a048c2a28439095e133413286f71de1033600986db004612fc29f88dd087207a4369857d028216948118315074e0bc413280cd2652065c0b38118819b008c33c857302e2062c0c08fe506ce270c7778e571d760e24010802f01ea09a420d87731e2e3c543f880cd0846121a2d2c023087212fc00985a5092d16c65a48739167916962be901d09d115f601185450ac716542cd848f0ae1158607b859a8a7b151439040858a8a091c04244bf83d212fc7be453180424872274c181233d12fe21c82e908724074011854521d2191c21c8013233e12fc9428b950302131621e859a897f008c009854521d210e4323919f010a15c4245859b0302125e8eb9328888722bc72c411985f61b0c1a98118887307a401180130a4a3df21d3cb41169a157c5a08b4d218a2c8a178d02305e10d1605b838a862b354439c8d3285e31b4c0f98aa70e722ac20cbc0230a8a270c00d819685db402c13240858a8a02140c0859485d31b1480542e7878a38fa167c3b307f909a62478497246507b61208fdf047507a673d8012823319646184089a63e193494190670e59021626a843d0b25004e042820b010a424c04480130232064e5c7834b161904660448023010a004c2a286dd05ea46b432386e1059e1e0c25392691012046408684c10ff621b4384860126dd04660e38545032606640b39277068902766aa83648127157c08c40898046021408b8023010a022417d82f505ce16840e380130da6024c04e81ed0dc2129c3b18f85144a1fcc8f4409d8b42071c369809d094e07a41ba86e11f09022604280890417045c0114089810a022400990930416236c512420ba126082c0ba8b9084170d2c0f4c175161d02760f4834b013a2d2a049c95304162ebc0498ad684170d2c0ba8b30812707cc30086e10f7502260118085038e4664042865b004615148d680130c8e0224049835105d2293a0f6c09d155d024e044865b00464a040e3854506a207a4253817511de0e9c404809283d32f1c04ec601240209e41bd879c81270c6c0f78fe5074a0c741348167070a061c1e381e90a79022632d820b0cb60d440ba8bae810b004c04282f505f611f427485a1010a0bec17a86bf05ce004c044853f01260d542d080930da627141e5809d145a288425386e7253102761b88b7711a1024e04988031475024e3698af115a22bac25386e72535022604282fb05ea004c044835501260c5451b409386aa05d42b0408989d2021417d82f505ce004c21c86d3147e129c0448e950c0227e2044c5a10da62bec56886010dce1f8a042c013226e07b400984e905da110c04284bf248a02241aa8a268113008c17684bf0a8a14fc320849105e21ae40448355114e024c1a78ebf256e28842628a32812719042538865013a1fd42a78eeb0126498a25fc703219d0216009844303da13a417686d306e212fc92289c106aa2bfc011853f0c82124435c8084897f110c00981ed09d20bb41aa8b04810b1cfc04284be8887294c00981ed09d2110c1768beb248a14c41ab8aea8a63008c369853f0c82124435c89fd06f612fc746873e897f1b84432888526961c22221c2ed08720bb40118a3f0886491440189c48887129c2a2849115d20dd422142ed86b21b7429f88dd1e260bb45f584a7248a23d4934883b110e325c18d8c03097e14d2176c6dd0a7e0bb41a88b7289d32f9c1ac8012898b17e434e909713fa199491944bf8b521bf410f860b234d11f623e834f06aa2b8a25dcefb169111f671e8af8887328ec51143c386aa2c9a176d24506a22dba0f6c01303da0bb41e1847d06e20d543709389203d0f0e3698afb182e0f0c6248a6506ea129c37085a1140d0bb600981ed05da0c5421c86010da60dc474d43e1a4064efa18ac60124020e4c13c42ed8c021b4c1e182ed094e0f8430086d302ea288c3708e9b256e1eec18a874288fb0d5451b443986aa28d21f0caf9115e3a6a1e6c35516610bb660b8c150c024d120f6c01305da07b21e4c53506350f0e6168c2f0c9a180481592b706f621942d2836485db0d6417643a793aa2f1a174c2e914890bb636e8f1305da312461789070dc2129c934883b110e325c622835106360c745be81ef12e21bf410f87bb0b520ef42fc85f286d3) (ReplayFast.packedGroup 6 0x44223a1c7430e11200e9df81ef048a0a223ffc64305b21a7a3fec2bb07451fde31f917e8fd31ba44b0453985322512087c63b0a71020e048810e80df01bc04147e381f60502223c2ad22811116223871f08891f26193931c8f830a5c3af87a712911ece2e4924720c208523d6c5c91ec6492a3cec6d30e7d1e66089925c8dcb1b948c1479784020c6a3c1c0ed07511dc617c831c8ec703ac842475384023f3239ec2ad1fad1ce644092b6897f01e403b84be8e5301dc03e844a8e473eac121470d827a140c20d85008de709c418a46e78d861b1408546b9921a0d4c4724197832e3ce41cd8ef88d4f145448f45e78bce1b3234bc1c7229d1a1e37e85f2847b013c097415782ae08f469f4665806205b4729465b896a0f1232cc6ff252d16c617992108b4b1474654457d87f615862b685068a73197c31945318df64d62286c07900f60daa25fc0b31b1d124e03e849283d317d40f48fc289770d445b644a39b52056c0a48dbe892f15b49594493876a00c2245c2d9051d11f624686a087830f0420a444389a610f6365831c85cf1b2c36482e688730ae433b441b88e60fea206ce051e6e3cec4388f2c86870d0c19d43e1a26244ac35143cd97062e2428b8b9284fb1a9413e869e87871474722439d8682041c36643158dfe4d62188c11b00610c0617b82f900610bf637092b706f63dda138c2fd04e10bb605b80b90ced09f6235849a84e30bfc018426588d2126a12bc6770d45091e28d851d18c908f62ab8d1a83d7401c6374089810a022208ec5491ed600c408e84ce838b0244948419787260e5477b41938a324c120bac54521d105ce07f81010d99043e2a5914681e70e1406240a384e20c6a044c3011831021628d8be680db02148498013010a01b404481930046151428481c70b364a041d28491070a03dc49c81751159022601185450a12071c2ca859b08720bb417a87030a9e008c245849309224a040e383a906360e9485781ef06f60e1488c867310a608cc49c85f5011101b60098085014603cc0368ca481e7004c2848085014610e4079806d04f903ce01185450026142404281c70b2a028c2cd84910a9e122c249843905ea20640878c6f02ce322465384a70a722034445823c8147008c2a28509038e091c2ca4085802614240118545010a0bec78988dd01461904248853f0b36164c35c826503060dac4e18fe904ae00840e283408147021405180f302e603347368b0c82e7004c284808501e6407465240f3810a028c07980cd032e294c1aa8a2481e7004c2848085014607ac17d86d301e605cc80e843c83d71b6c17d8f13004615140f5419785f6065c0ba8355161d065e0cb86e115d207cc941881f1eea20d45fa864d07c247920b9c0230026142405186db010a0bec789854502e607ae94284af0dfe49547a981810ac20e244fe4173810a07ac0b98ca683d707ac1b880f30046021417d8545057a05cc3948b1103e6193463e8799179507ae0428bf702e74df400940f381460214066c2fb1cf1028e009808501461bfc06680f3152e146c284900b159903ce00980cd05da004c2848085019a028c37f80f3201635e2079c0230026142404280a30dfe0334206844301e60bec78986d30a8a0af40b9897d16d207cc42a879b108609141b2837b071249640d7856082e7487c00940f38a12402c62540cd80260334079851b06b2295a079c51b02e5033604280a30026033453d86ff243d03360098085081a028c37f8509243e408c5fb8ca70da61c643e086ff0046151415e80cd13fa0dec1ce81af0b35033623d91f68147004c04282fb0da60334079844308360c54051850d21c616c2079c013010a0334079831111f214340f58a2a86230f0c286831102ea2cfa1e1c3c308fa05d41e6447d8b422bb460b8c0b03e61b84300864d0abe16dc833872687870f0c60640f38026021406682fb0da603cc9be843da0461ca439c8aa681e70214009841b01e503362068169087a0332079c47d05f6408c079872888fb103421ec51b02ea1454673441b8026142480e8084881b1424011901d05f63c4c2a2893f074e1bfc18d831d13fa3f941c481810ac10e9e637850f18f90c0e687850f1a690c062878c24810b004c28480230a8a021432084910a7e166c2c986bf233e060c132c4491f4e10347e04085810a099473d811884cb02141328a4704ca0214009847d02ea0c4458742f18a3629aa132c265010a004c28d8a57069a2902132c023010a004c2a2826505db146c63542658a360bd417642618a2a29b2105c02504c105a6535850d14d903364698c6a810b0334042826481e71b4c39c8c7c810b004c28480230a8a43a4042921f0a8a1b0c36284cf099a13a42624085810a03340098a7700464a7c2d086d3083628a45468a41151e4afc25593a6810b008c2a290e9002614240b4929f01e6008c2a290e9253e0212079c6cb06020c0c8c884cd07a610f47e580f2810b467c04284e9092d05a6011929f019a004c0b483a70a120ba428486d305e23a542fc8714821f0d9c4e1853106d5033600980cd00da29ec00980cd00da082c17a8013019a01b40118545194e2fdc0878b9283d31bec2f740cd8a1207a401180cd091615142b885948837143c53643a78a1e31e2176cbe718da043c5c1420b92be2f820f4c2f509d20c72066c0230a8a166c17a80230a8a)) (q (ReplayFast.packedGroup 6 0x6740cd8e0f1c224564502451188a6144442287d720c61fac1f488cf075a107c4d78e1e8a230a6433f80d908a61974309851107d2418c3f784890ae64c32288c3ab1f81105e1d88e23075a387c003800d053219fc06c845300ba1d8485387f1083e105c4d78e28882f036433f829910de384c86e875b1b0d06ce20b8539082e16fc14c867f01b2114c02e8d7b05860dc40d983e90fa6418c41988470fde180c303893509121e744398885106a45d43e7837f0aba40820d9c67f0532036420b82c306e216fc229805d001a06cc1f687d320c620cc3f787cf0c0e12241bf855d20d906ce006867f0532036420b82c306e2114c02e8d7b03661fbc3e784890ab21bac1bf906e83670044003800d0cfe0a6406c841705860dc412e85bf08a601746bd874920f620c403382110c0e361c70b82271c2a097c70c8fe90c2624d43de87d70ec21fac24481b30ab2144480c44178b7e0a6433f80d908a61e943d087a920c61f5c3f8920d07da24d4467848907560ec42ab8613083e388c20b8e2895e7386c577c2990cfe03642e38e2b15e21e9c57782c495e31f4c3a5920d000e019a577c5bf10662bb61ac86068b8f0a6406c89f71c2e19fc2298d7b0452385401b80670e8a1d2c3a687d70f4e1fc416182c5091209741b8825f0726386470e83611fd2384430980710cba1d6c2e3855d20dd2bae11782351c2e1eb470a4ae7858a0e6c7094ab383b62acc9258e209567076c15182351c2a097c10890b50b7a0c8c8ec8e230c2e2acc7128f95005a04fa559c67f15652b8e56283f895a3081c33d867d1c4a386c1558852959b17241d6846107dd2b1627b8abf8e4a38a22ead0bd0a0d17462ea85d0957b0b8435280e7048507ae12381ea95730c6c43a804d02552ade28d8c66956b3a4474c825f1d392ace06c9074955f2abc6e781511d652abe0b28dac955b19bc1214aab89f61b32029c44d00a6152c0964aa984e246e2553c6ff0a012a965528ea1084a3892552c4270842388a551c2970eb5220e069888309092a86229857909112a7e20f83d6890b10842424a9d85461d5a485c65f1215205e40b8ecc93e727cc08a89ac95331b24315836a95130dc41b9898692f73a144bd8d9c886f10dc4d748e1895e187246bc1250a9238ea391c07d00f643d22c1c47f0b05081e1038a7115121c8c1ab8a888e47238430088d6840f29c454488bf05be005c0138a7124e6081c2fc80b3002e1c8a45fc35906ae22fa54bc07700f6426a129c6d304a52a463228f8c951f087c1204a899512250a389c6f90e252a3676c86a4951317e403d807923460daa542c5c31bf52a0e3629336950338542d98e1e94ff0bec2864a7da42e36c253bc0bd017601f403d928c94e301ec03c91c294df217c536d0b7120526164c292ba81bf095448b828d01be0252535c3790e7d29a623890e494cb0d445c84a5d881e18c252dc6bf0a19296623a912094af075c1094a55838e1652528c25523f5293e2cf9270949b147467b4a4b827e00ac111496d81b225b235ec6bd23c9291e2a3891e948b0b4c1474a4389ce3f0a520c6db06820e744808140947f47047394a3b803643b2379c6f300611cf623b873c946b068c0cd81a71d6925a6068868112d1288e2a9890e89731bac25c872a943b15140b74a19a50a150428f804f0999186e326861a821f169c0874a158d264cba269c54909a5282e1938a0a942301ec1598762941b34bc2878d0894170a8410a4a078b8625524ffc5c305423db24fcd1bf040d27de230884093df119c1ff4995843e08ea393c5531eea40144ca872693db183c38a49eb93d63c947a585c91ead27ae4f58f230b7e3c9a4f5c5c30b823d324f2c67321ee19d24bcc22b12f1275615c8672939705340af81631b7d271636d91e6938300a41ed49af88de4b824c7c7a7057d25fe1318293057d25f62328cfe92d700644b5497b82b206bc7428f4e92f30ccc1d0496d853240c429c478f9c3638543c78e1892d700b41ed496985260b124b3c10302812586020812e92bf038c0e9495d88da0eec200495b85e6013418e49598b824ba43c688130c0507ee2e181fb07d125568b083e912a70034008887e8ca3190c144455b8ca2156c393494d81f6050a399c4ad0e65121622884849297468c18d494585ea1b322f9c5a907ea17ca499c6d3203e1aac83241698d961b14280409382d2024a2d8c6dd0b61247e31e90e8923b193c8f888ef10420dec42792ac92231ff48f2490d864e23ba485c5a70bdd241e324902a91ff25e4330863091f711540d68a0c91f30dec104833c91ef20bc44447fd86f61ff247ac2d1122d23be7f090670eed239699e92fd1ed208ea46ec0d908aa40ca401c5a1104a20dc40185b691b71b4c93748d397ba311c1a38b6491a309641278022919f036485f475b80ae1d6a466cb83170e2e144fb8b88917b4cbc238862d05b6096a45bc5dd1f350f4621083d0916b0cac85a48af81ce017c86048a780f60abc062489d88b20ec41f3488d8356439a132c0e70b0a0992440c62d1bcd21c62d387f69033206402a483b903220ec02a852c9077206402a883b103203042b7892300c23734289883d82a23b9241dc8cd06ae25723d6c46103ae1eb2414c4030c61209e30986709033248c2ab855312b1205e19483271d891abe2a986ae901b153c39c480b8e824aaa404c0372492) (q (ReplayFast.packedGroup 6 0x1fb471684871c320acc03d80e300be28447128b170189121e11a8e1504be0922035c0e300be121c71087ed1c5a0ae4035448780be038c90e8e19046a385411b8e1b0536075c1048ae3041e1e14828824b0c262da44fd8e2c880f180c236846708e6113c02f80e316d238b458c82a3046a38540eb820900b6388c03a8e291c4a036433f90dd1c3e48c4571820f0f0a1e3483d87d90fe21f3c2038555090d2da615c931308ea00a40624b67840e170c2e08e21217238b2571c32301c6385c19591051c1d1d9e716867f08ae03642de82910186135c5718e0f00b206a40048e17055e178c70c924d0ecb211c32e86172436388a004c1a900b20cb400487cf0eca41ec007821680130024005876695c70fd45714b6380e6076c9774b618cfe4d220a9ce0f1c4e02dc0a98b5f9f56361a5adc04516b348a46c34b539c1e0ccc70e4b4983b20a6c1084b459b0e03a40a58e129683052c59fc13f1c1d2bae26b84df15d52c8e0d581a716452cf60b28e26967713dc7144b3980be03940624b3586662cce0a68e0e964b01cc14e87ce8f6f184c3c7473d852a0a6c70d90b31c310ede1db92148e77059459245b387d2170c39e4265a1ba387c2c38b331c42038c3db82651c4a114c1d6805d00be3eb47ef80170032385484c83d11c1e38ac3f68237045e38b470d8e171f7216cc06c8b270656387419d83e711d606a439d426584ca3e843548ed09667481c273933d0a5928160ce819b1c1e384427589668ab3035c0d7805d08a201d411b8e1b164e15643f787cf034206740cd8e291c1e38440818a0515422c9684c8e26940b19fc7168a05229e420a2acc4510762418c1f485bd01ae017403a8b270ab238a40d08577103a1fac4378b250cf219fc05b80b90cea38b22acd063113a135c83d8559033e06740cd8e1d1c1e384490483230666385c85a8b2f86c238622acc559046a38522accb2700ba01d422880d7103a1e841d8907b164e08bc2ac8e171c5a0e6c3e48ee3058a38742de867922012c9e14a8602962f075c14a845300ba036405c847708e238a47118075162e384c0d08577103a1fac592c45309064c049184b1780ea114c02e8b170fa6418c81e87cf041e06ac0d383231647383c8a48e10962f0ec458b8aa387d2170c715451180ba386c06c803700ce1d14825904d0a22385c14a81d712fa083c716832308ee11c47148e23248622740d581a709ae383c9048e108a23386c06c803700ce1d343f887452096113c28885bd15e638b423b84711c52388c03a889d09ae137c7078a4b12ce0ccc7088e1d034a2a8a288c44f01b2417471184711c5a19fc2888488963f00dc8ad4aeb8286383a3f6c2371c36038c9808e1f075a1fb47c985591c491fb607193011c3e1fb40218e150c062b3656685c90fa640f497447ed81c6135c3f68e0f163e4c041d68e1e8fdb137c3f68e29046e11a470d8aeb1c492c7e0a080191f2638942ac8b19846e386a58bc3b108b222741f485b31c5a1724301c22f1c2d16ce26b85b30fda180c70747ed89ae136c26f8e271c52161c2b4460381c605044b38145258200647088323055a0ae415982b71f26386c70e8e191c2e389406c81db207d16ce26b84771c52137c707814100323eb21e8c3ad08a6081c21b81fb0b66386c06c86810c06170c70b82b7162e11c471184850fda0f4258bc0e300be031257ec0d300cd180e30183e883f7437470f83ad08a608c470a8a81007a07ec39ec22b1c2d10de86e8e1f075a38b40d9867b1c3608c457d43ed87da387c1d68b1687db081c0718b17001a00441d88e23086e2bf423883ed0b86385c15b912102aa383a1f6c0e300be114c1f684d709b613647078e2912ce4b0439e8fb91c220adc70d8e1d034a385c06c92ee886f2c5c1d88e230a1217e422983e31c5a06cc2df8e1b0e0e2c641f684d709b613647078e29028a050421b87130456041c26785f514192c6633d85bf16312c5e58b8e2d0b7e483433d8b198fa620cc89f4b1781c6114c57e83e907ce170c26b84db09b2385c7078e29056e11dc9604afd840e038c02f87d3207a2bf483187ef0fa640f422980c308ee38a426c85751626386c1188e150456385c2e187c903ae43e470e8323073e0e2a589c0d90d02122257ec0c505220acc15b8e191c2e076c2e1821095d7437470f83ad0366156471545c7a1ba387a2accaeb0b8e361a288c461109641741f684171c4615642888e2895f716fc540920d0c07484c3014af980e63ac257ac1b31c5625f454ec2351b0d25f606c82a313ed22be217897c8f7b027c2e0878b0f1a1ef4457861313f7185c7ee8e22915f0dec33e85c1040e0a5487d846108ae118c7108e251c5201944fd800503b638641589157115e384c6c38a9d00ce08543a583230f4e41fc1c549fb8cfa170414a8d7b1fb608443c6907b10261e9430382c50dc227ea54ed07b0f4a427a4d7c67d0b820d7403980711c3221fe1b08e1086bb0a5402d887f0ebe41c40ea81db108e097470c865d06c2184c1ae89c2926b170454e88458002002c95347d78b7a11cc03285e90bae385c7158295040e1f5c8ab80c51c4a038c6c38873108a388a439c07508a21d5a422c47300ca175c71582070fae03140718d871f8613dc418c1511c1d1f5e2eb8e2b0bd2385c2de82b90566199c70e8e190f1641ec3d28fa31c4a1a044a44761835e) (ReplayFast.packedGroup 6 0x18b47118613054238741b08e11052a386c01280a5003e22e4709873d1c4a02bc05580f1005a15dc29989030ee61f74408840b0aca0ec426b8af71c41029670b82a31c5a11c471184751c420ec423b8e29003e0a6c70c82951c360a8470e80af01520294078802d0032009471f83611c2214cc481876d0ee6418c3ee840b0c264c9470a81d70e6a00dc6c3823715451cf61518e2d08d61cf226dc4d70aea389c277889d1c41085e2388629083901662e082a304221e343f884da804300ac59f845701a616ac2de864900b22dfc0108e1703ce177470c8e2b00e60a7c33d87650ebd00865bf80270042085c03980751c32388c153846d16722d1406242178546016422b80d303aa1f3c83d832b042d2dfe0138021035606740d48e291c26387423988b896ef08b4715820716ee2dee85780e981d20fb25bbc47507a238825bace191c3a1d14826912296e311d41568b39040e2dc25b9c2071c552a860698e171c42075c925878d0fe2010c7098aa10cfe19ec70d8b71846e38aa5b7c2ad21092da60218afb82ca361a540c237045617d24b7c96f14b308b470b496f846e361c2de845301a601742e48e2d08ee0ab433891010c2638740a790b1018a386403c81db12de38420a7c0611061035e0a78e1281a7034c06b889e9487078413b825a93ff16f433a406b80d6361a4acc45f1c42118c22d89479c5a388c1dd9312926b0a8c49a48ab81aa034444fce130086361a409c679093d180e14c86028fdb14b471347d99c1e10dc4fd47bd93f6383a3c8c1631c251e1e230846308ba3884397ce291486388a302c463045e08ac7158e1b053219f406a839b25b21e9c16246038cfa0b122e3c31507f116ce87f8e1e8abb019410380c5243a0ad41558e191c2e386c03981db16ce03443de92ee89b70a8c227847308ce11b47148e251c46034c439855d0911136623a8400890f081c050829101da42bc429846b08ca38847168e230b7e08ac6c38225163e3852242c5c30e5d10de0358e0e880f03a489043d188a600dc57e874d0fe21d1482580d307a238b433d85bf091224ec82e8e2308de155c71443d1806e2bf43a28769209611c423b8e231c52227426f84d71c1e05044b380f112063842160c2b7045e08b411485d91b0e386c70a82c11c4214441e843ed82be384a1e8c2b70ce90b0601b85d908f611d47cd82c11c3e184c57e874521021f0c1258e19265e388c5528451075e1022160c2b708ea19c2132ce1f075a2bea0fdc22b045e386c0d98e2a80d7010c0a68e12808701ac71581fb008638741328e21044e38541e88e25058243745408fbd003204fc5c583291c1d0b0686e81fb04360994710806b1c56089c70a83d11c4a08ac70d820700be387c1d68b7084cb07ec132822b1c350996071806b1c56081c0fd826507da38b486e80431c3a19f420383930581101e7158e2d0cfa0a5c15d8e1f089e11cc233846d1c5238943518e23088a2a940d68075128e2d82160c1fb044e38540218e1d052e038c02f88a71c32097c0ec82c10f22227a1f6c2b714b1099670781fb0086387411585c71c3507ee0358e2b01c6385c20383ed1c4e43740fd8e210fb23eb47ef8e19003a00cc70a8a8103b644ac57b85bd09de1e2c70787850efe07e412f8e1b06562da20fdc3ed1c4e099471490dd1c3e101c70b806b1c56081c071805f0b860eb422f83e90fa6418c81e87ef0f16386415984371c1e44843b184711c4a388c0fd8e1b01b21a0424244379c2e01ac71585c307da389c86e8e1f075a0994714845f07d21f4c81e87d11fa20cac109800f11190fb62038e1700d638ac10380e300be437470f83ed1c4a11ac21b8e21075a121c70c921d056638748ab91211c52383c22f832d13fd121e70b806b1c5610dc71085c3080e0fb471290dd1c3e081c071805f0ec60ae470e84870f16383c3c687d52666135c26c814512ce38a41918e11223e0e343c34487865a42d43c687d509b64cca1f6c40700d638ac10380e300be0fb471084750fb2386406284071c2e01ac71582b9055a387470d80d90d020c9c4a48fd9216910de203847500d638ac10380e302aa383c8908fdf055a08ea203d0dd1c5a10dc0358e2b1c2e435420344379c3e01ac7158e170b8219e433d867d1c4a386c1188e1515024ba43c687d5102610dc71382650b2238a47cc84631c420eb42d944378e0e1812203ce1515022562035c4071c4201ac21b8e1c880f180c07184071c5a4c4c00e8faa880f101c70e82371c36121c70785c7915605547134487846a38542038e1d0f9241ec3d282371c360e4c29c8e2508ce2b148854437845e121c70b406b8fda38b40218e17046a08dc70a8e1b00d611ac58b8e248087010c15a80e300be089c1178e151c56081c5b780c51c4210dc2358e2507a30f442e34437886e3ef47124043856a017c00b8043008a385470f822b045e386c7158b6f1c420eb41e88e2516e31d8c716867d15f52dbe02f80e3040e0ad406284671c4a11d4716867b08da388c2fc822b0d464374222923118b9101e203806a96d304d486e8231046e38ac540822b27c22e2a571d1d91c4528461fd83b31c3d22ae45589fb82a2361a455c0e304ca3f7c7d58e29002e007403282bb0e4a38b423a912b2626031410e823a8fb311d4071855580be01ec4554487846a38543e4878520a208dc70d82a103ae)))) (q (q (ReplayFast.packedGroup 6 0x40c7088071020e0414035802d0ebe40f40548e1d0162040c7088071014a030c01690f31c42172498840a99156030c05b82b1135e386471581db1566492c6c380a91c4102c605280c3016e040c7088107020a01ac016801f004a027c05681a7033606947148e131c3a3ee402182b51c5a361c70b80a913ee3882054cd7d0aba13dc7158fcf080102960818e11005a03440588e21014a069c8798e28814b009400f80d1018a02a47099225054a38b42038e1b0cfe115c06381fb1c3a029470b81031c2201c406a835c81530a9471681090151064627b8f8e81ab02c471080d1005a4432054c1031c22066c06880b11c4200b488680a51c2e016c0818e1100e201ac012801f01a20314063875f108e02c471080a91c460a9471681fb1c3a041c082802d1afa2be470c841d0c2618bc32e86cd15a213ec71585db080102c61528e2d004a007c06880c5018e029470b81031c2201ac2e484610162384c0cd89548163031c02189f71b0d02a61528e2d08ba009400f80d1018a031c0528e1700b6040c7088071020a01ac07881911c4202a427880b11c5102a61528e2d08ba009400f80d1018a031c0528e170206384403580f101aa02a20c8c2a51c5a029470b85c903210a960818107020a35f4152831515321b3219bc78520a2093218ac0d109b219d433c8103020a07ec70e82a5090e388c012801f018a031c708806b01e20cdc1c5838d1fea386c16287a30ed6240c18a8e2889b335f40818105020e0a942438e230b7a177c0c88e20890f18b41b542a581a207ec70e8107020a00b46be84390b7a177c7108191036b10747114191804a007c06880c5018e029470b81031c2201ac22c89550336384c02187311b0d035602d80710163069c058876f1205034624381fb1c3a029408180d3054a389406a8d8701a2033c70d8e13073e41e45b48e2681ab38440698e2508ca388c2348e290a66119c71680431c26064406a8e1b036a08dc2fa41b58086384c70b80d31c4a119c71085c9036a2802243c44f014a385c0818e1100d6121c0d3819b1c52384c23b8473008638b471088411b0d121e22780a51c2e016c0818e1100e201ac00c80b10ebe1f3c3b7903d20c6121c71684d908da11947108e250b92171c008924a8b8f02e44258b5e89b3040c708807100d6113c0528e1700b602c43b784871c5a1f3c83180b901e2006471189031c5211cc2348e211c4a172482e8b5e890f03c423b84710bcd0f7e0d2806b005a076c57c878b08b21e147119051083a184c126431589f215c210bc4d9042e2aaa169c4f709b10a9600f8025018e034c062846b1c4907ee081837b020a0d9a084c105020600b4231845708c238a47128e2109e23e3a052c109020e04140158d7d04460294710813b8bc617ac36640a59afa041c082802b04460b6c71685bd02063844035813b014a118407880d31c4a11942348e231c520ec453683e8814b35f416d81fb014a361a0fdce2d08c201741f1807100862a041178e131c3638ac0cd839b01aa1d7c3d38602827735f408381050056088c16d8e2d003e0094062813b1b0e07ec0738e248277009400f80c5018e041c082802b0446040c708806b014902be1148e14814b35f416d8e2d08c216f403881450e6e069c71484eb167901ae0158d7d052202940578e2d0276088c0358e0f020a041c16d429f9c26052c6c3413b815e38b4052813b1c360a5c2f0413b844a08ac1168e151b0e38ac5bb84871c4902be16980a501420a440158649054a0a6470e8e1b015e388c09d8333062a383a09dce21044608942de8a811c2a2c7c6c340af8532386c14f8e19054a387432482d31c4202bc0528291004a00ac09d8223044a2a041168e151b0e38ac978848707160d843738e2505ba0f44890413b854a387409d80a480d705440354315845627ea169c0af014a35f41698e23062a38b415283df1c390c56016802b0be217a431482ff06290f7e0128291003e0b4c711846d018a0a6470d83df05ba0d121efc2d31c4611b4057829f1c3218bc0168d7d05fe171a169c0a505a6178417f80af014a00b46be82a5053a38b470c85e90c560c5618a84d885a7100c05780a5052200b400c801f004a00ac6be82230be2169c8a885dd0bd638b431e8e2b054a0a6470e8e1b1c7e2b44429822504561b347128e151b0e3dac01b888307be387a057c0a5052203c400f8025015e38b4152829f0532387470c8e1b1fd20d8413b8e111c2a08b4169822b1c5603146c38487006e38941e88afd1c421d14239846d0ed2179e71489031c45178670e813b8666383c59a8151113d042e2f3813a815f029414880f10056042c23a847708e238847148e23015e088c19185e11c1e137c44685e79fa622722f0c02b014a0a44057822302130bfc081833306cd02be08584751c4211c471183b108ee38a405280af01e200b400c801f004a35f42de83e90f9a1dac71f890305b60424708410b804a0a4400f80a5005a00646be8e3f021619dc16dc5e10bcd042e01680a5052203c40838109096e383c20e8e111c4619dc2de85e91c4229bc054c5711c510296148801f004a00ac70b82a3052a0a6c7168e1b1c320294054825b05b619ca054ce17053638641508e1d06c200b4012801f003238fc05282a31c5a00ac6be862b015238a42b884b726b613e408540a99c2e0a6c70c82a31c5a) (ReplayFast.packedGroup 6 0x384c0ce829500b600347158681115601c406b8e272142114422a872e80e301d471180711c2201cc70c80a7052a22ac7e191d909ae16f400483611c39003621b85f9082e135c0068e25046a08dc70a8e2d09f2389c27790cd1c4208bc70f8acd1c2d13e602187908337010c70981a11c522814022400d882e010c7098d7d001a06840cf819b1c52387470884f709f238842ac8e2308de1d8420a835f25a900360068b1889e311c41568b38882f01ac0a0400d8086003471081e79c2601ac0a084ef008b058c713400d8086384c2ac8e2303ce387c1da845300ba0f6459380d3008a003420b881d1c5a1fac2388483083e10521ecc0431c2601ac2bb857909e101160218e130ab2388c03581e71c3e01141da845300ba2c9c1ec9063221e0f9a1ecc0d300d61fbc3e78483124a058c20f814107b2389a0f3c45300ba2c9c0218e1301a601ac1d68235028204fc70a84d706460f9c3e99063207a1f3c1cd8ec111e625e470b40f19c42385c0788e1503ae079c716897d2496361c83d80430f4a384c1cd853881e30a5402e80d3089e01ac57a8e2d08e211dc7118e2900ea0ec42ec89550ebe20743e785c3207a1d148318e2b07ce2bac19180f11539176603581a10356384c707804306da361c44e87d30faa40f43a6848701e1079e15d80c3162e14446c341d59c5a11dc71481d500ba034c22781df03ce385470c825f1146175e2aa8b228b8f386c340847b0bf222ac23a846d1c5a1a8c71185c703be079c70a92231c31171e2368e2300ea11cc71484751c5a1a0422788ab00d6088c2aa84fb1b0e010c70986050736383c4b68979120915560d581ad16a513ee02b80750532113c5b0875b246200cc1d98fca88030fb4714845501a6089470a8037080211d42368e2d1c4608b4715867b00ce220c3a68e1f0fe20ecc24485751c4e0ff4277883087db11cc1f6840196f608b45b943eda40e11cc70d83ed080213dc91443ed8766387c01c83bb1c4611cc0698067110619fc71682b707d913c671390991c51136614a806b0e9241ec0819229090f0c8c09f43ef876622ac58984891c5619fc9898e2c820f387c01c810711062b8a1f6c74d0fe21d143e184511f36387c918803911060ebc46784090cf2209c71642bf9f3a387a125c037053222ac4fb80671c2e1d1403190810532092c4fb8e19114e385a11bc2371c5611ec15f922501ce0fb46c342bf9c361a4423583ef1c4e121c26c80c500f6386415f8e170bb219d226cc05f00c22d6215fce27090e1a4423584d9057e0e6c5b48e1289b327fc3c542bf852a22ac15f448791560a4415c82b3056e387470c8e17064e0e4c85a82bfa0f61e9415f825f1c2a08d457d445d87664c4a1f7c69108d6127c24e8e1b115616142c88e291c2625640d0839b090e385c02d845d0b7a13641f782b90566387470c83271ede2c921f7c67107de031226cc05f00c21ef2243ce1b1156018c15b85d9114e08a43db867088bb22ac5b1815f1c3215546c342379c561a4423580ed046e361c20ec49f02ca389c2c883ec880f12742a1849e87df1f7c292861087bf0ccc3928e1c86db01ac88740cf9b0e033c70988ab1c36034c71280c700d6030c15682a9054e38b470b8e190b821e2c3c687d506da388490688ed07620eb426b8e231c3e050421792290b22126a1b6cd871156386c1568e2d05563874418835d80d62b140a042d39b0e033c70982d31c2e081c4558e1b01a63894063806116de38b42e08a0b0f1a1f5418a82cb20f22cf218ac0c701a6389410388ab1c362dbc7168853018a3884232920d0762388a169c2071156386c0698e25018e018c1548b6f21862afc71642a58726180a10bc1411c1d07ee031874b0f4e1d1402b8207018a42bc15b82b51c3638b470e88ab22be0dfc30141b581da2dba013c06b004e005c014807d040e388c71584591c42175c97141a58b9204268b0895307dd04162338e2480d704146c380431c2601ac59941078cf219fc8808e2c820b01ac41840d78086035a078c0f100cd040e8a980f1800a083a058c84510f902a609d83fa814b11cc2368e290a66388a035c06b01e200b46be8103020a041c7088071014a02c40548e2d055a0adc70d8e171156016c08481a51c420b4c71482171c46240c22d9048834b02940548e2d056e385c15c8e1d0566386489180a5015238b415b8e1700b6040c70882b31c32076c1568e1b115602c4061807100d600b43c2907b20a21f3c12684590c2606d2084c0a5015238b415b8e17056638641568e1b11560ae470e80c30206384408381051afa16f42ef83df1c4102a605280a91c360aac15382a91c3a386470b81090f0a06942de832725a106960848785014a02a470d82a91c2e0aac70e82a71c320694710832710c1069605280c321a5042605280a91c360a9c70c82a91c2e076c061806b005a414412686130c2e06d2054c103014a02a470b82b5055e04141b640a9915602c405280c302063844038806b005a02a471484630212361c0d28e21221a22ac57c8e1905624c4470e41a5915617247718e1515ea06463ae8e24821302c402d81031c2201c403587cf20c61d7c81e81091c421724925887d00220c8c1f784d70289042605881031c2201c403580a5018603563ab875b0b7a034601c8a10815300b4054845708c238940c88e208153016c45580b1014a)) (q (ReplayFast.packedGroup 6 0x1d4069800d1b0e2bf43ad87450356412c70784f509b613bc2678a9f12e9035e23d8aa511060ebc57e864b0e8a1f0c20440cf801a361c0108e2b0466385401b80591c2e16f457e8745209a1f2470e82ab013d02c605880a18042016470b82cb014238940068d871c5608cc70a803715fa1d1482687c902be016e02d8e1c81631c7c0068d87004238ac1198e15006e016470b8d7b0162030c22780a11c4a034c06782e504ba0a3412280d71c4217242e585c512de38b457e80a71c5211c43a287471c46412c3e1877f00ea0ec444e81f71012137426f83090f561adc41b80f901cb4efc299840a81af3894227800d1b0e35ec239846d1c52039471380d71061039601b857515fa029c4ba8747154a293c3bf830f03ed035e03592ea819f034c227800d1b0e08cc70a803700d619e43498e2d0b9238842398e29015702ac713815125d6383a058c0591c2e16f40108e2b01621a4c1668e2d013e172471040b18162389438f800d1b0e008471582331c2a00dc02c8e17019e388403290b1051a0b9457e82ab16e9033e0588e250e3e00346c380211c5608cc70a803700b2385c2de85c912de38b457e8e29088e1d14146904b216228540308e231c1e137c44e40b1804238ac34d8406815715d48938afc814f075c01b8afd03f21e043a5409f80ca027c06240a18b7a08dc71685c91c42119c429809f80520fea02cc021045a38aa010c00d1b0e081c01085bd00b2385c0318b7b044a385404f8e210b7e38b40da80a6813f00346c384010209016601082070b82170c7168e21055a42aa010c021125a0084032806300c217e454193df00b101c652b8037206d016601080631c2e018497c8e0e804301c471682070bf200346c380a10042385c2fa82a300b2031406782ab1c3a0d74707922903520cb43c380b0804302840388e2d040e00346c3806b215e0084710809f1c4a11a471480ab027e20c2055c00d1b0e0f7c418409f81a602ac04f40d18faa1d3457e4021889e0aa4103806b10a611cc1f983f71c4a38a406880331f96088401040d1801a361c154820710a6389433d80d315fa1d2c3a688330fe2181c24487030ae615d43f640a1840e00346c380a11c2e2dec15482251c2a03440558e2110a6100471240d1801a361c4188a4b06660b4c70e40ab801a361c01b915b1c461194053c3d11c4902860388e2d040e00346c382a300b242c40628e19019e1e2c8268745014238842308730814300346c380d100cd01661518207001a361c061844f01421cc4710885308e611b47128e291c4619ec4398059034e06b40ed8e11165e3872050c00d1b0e01ac41883150fa640f487e813e80e3081c0068d87036a0ab471280c501a6113c23a847108ee38847118e2920ba01d43e99063207a456c01b8e15044a01c470b409f844a3852038c00d1b0e01ac4a084851c3a0c8c5a0838b00b70e7c70940459676383a021c25f058500360068e2b040e010c709805f00e2386c072805b01a638940da8e2d013e119c42982ab059a127c70e87251c521614022409f80e2386c1188e150456385c0068e2b040e017c02d80d31c4a06d471685c125d21e243dc809f0142010c70980a716720aac70e8327072a0e02053ce2100e2386c1188e150456385c0068e2b040e017c02d80d31c4a06d471685c125d21e343ea806b08ca11a47118e29248e217c26b821680b701c470d82311c2a08ac70b81d701ca003471582070086384c02f806b014e2ce4227805b01561cf415182a1053638947168e1d1c322dc4278847716ce38847118e29076215dc1f487d10fa6203c81e821306462bac2b2853310fd016e0068e2b040e01c470d80a71672113c1158e170086384c02d8e2d16e211dc7108e290b8606844aa405b801a38ac10380711c36029c59c844f0456385c02d82311c2a010c70985c125d241ec06b87cf034238a42348a0508e638945508e2681af38ac70b85c10c9201d44978e2308da17d2053c0711c3608ac70b800d1c56010c7098291055a0aac1538e2d1c3a38642e0819f15f21e1c022407180e238940738fdf001a38ac06b8e2d0cfa081c02f80711c4a039c0538467018a0a4445582bb0086384c70a81711c2e229c15a821d07423864143839b033601cc12f90d9115241c432b8a6082e30034715867d052222ac0218e130b82075c1088fdb20f6097c3d28e1910d20ac470e40d7801a38ac103805f00e2389407380a708ce031415d82b7032208ea053c0711c4a039c455800d1c56081c0218e1300be01ac71080a701ae079c716846b018a0adc15982b91c2e386470e878b072e067c3c4877d038205c40b790571c21079e71080711c4a0034715867d03224334132419180e2064206bc0711c4a3884455800d1c56010c70981bf219a387c1d680d71c5a180c3e5920c81af003471580431c2606fc2b980a701ce22ac103805f08d6031414882b70566385c70c878b20f61e9440982c4814f039c0068e2b040e017c2e185bf1c2e38b415b908480e3010c7098b330086384c0388e17001a38ac340806b07b204fc1998e1d10d2079c3d48e210fe2114c5894071801a38ac34080431c2601ac14a80711c1e0f640538e2101ae1ea43f8886f227638a206bc8ab00862b9a053c29508a6170c58987ef20c641ec8814071852a22ac0068e2b0086384c0ce80711c42114c50340718086) (q (ReplayFast.packedGroup 6 0x487470c91d90b7a00a43c58e1f209a00e43a29152804f00346c380272452009c707844f006e3884032800d1b0e1e1c71680331c52115422d8e251c4641548ec814b0cce40d470940338f0e38b40138e0f015a00dc710802111560034273829f0fae48f2013c0371c4201940068d870042000c70b806b1afa04fc0a0832309ea13dc714845508c6116c7128e2d1c46009c1dd90550566386485a904d0e8a454c8aa80331c3e09c41428f9c806f01ac01b80ad0085016e191806b026e2cfa01bc0371c4a00346c380211156000c70b829500b21cc2021c7d9221e010a02cc5c900b1010e3ec806100b611640218e2280b700dc71280210006385c14a88ab0212069402cc5c3046e38b2021c0371c4a415401b8e250042000c70b8295001a361c45589f71c5a08dc15985c31c321e2c3c6904d0faa1d141f5800722a500de1f180210006385c14a800d1b0e22ac4be80f108a638b439885bd0b8638ac01b8e1900f60acc06280611c1e010c44780570f9e1d6c875907b000a04e410740438352016470e40378006385c0068d8700420a5422988ab0e62170c71585bd12fa38b41f180f100d6076c01b8e1d0572010c02c8e0f224201e470881a71c52426421c84d90c261e4c126405980d635f40d181ab033a38447148e1322021a2c0c287208087000c70b81db00e6114c0068d8700420a54455805700d61f3c875907b09ae083c09c8216806f000c70b81db00e6114c0068d8700420a54455805700d600dc3e790eb20f6135c107832d042d00de229800d1b0e00840018e17052a01ac0d48e0f006e083c3c6904d0e8a454c003814109ae44d201bc003064e385a001c00d1b0e008400182b71c5a010c712803715de388201bc003056a38741578e190522030c010800d1b0e00dc45b8058806f000c01082af1c320a44455800d1b0e38ac01b821d1c2a47640384037806e097c0ec80670e8a4204124404380060abc70c82b71c5a0084455800d1b0e016c715867d013e385486c80430c26185c3d28e230e9222bc8aa8e1e813f0084001805b1c5601c40068d87056a387415b8e2d115608748ec8e21054a1e9c578407183be00840068d8700060abc70c82b71c5a0a4406180bb00c601ac711861703f6455470f805100620ecc1dc8e210c7216fc10e8c9c80b7016c0388f911c4501c600182b51c3a0abc70c82b71c5a008445582bb0c2e08a41c9878e80b7000c15a8e1d055e38641488021001a361c02cce1f007222ac0068d870452019c70a874b0726097c4c740298182043c457400380c6000c71290551c4600a402c8e208053000c712806308ce031401482071c56177489840598006389403180591c5211a445380c51c32081c11b8e2d0c2e081c11b8e2d1c5611a4010800d1b0e092c057405988b201d40018e2500c60084455800d1b0e016471582371c5a0a642eb875b006e02ba02cc021115600346c38207018a11ac71685bf0cfa2bc43d3883315da180a001c063004222ac15d800d1b0e015c02d8e2b040e1a04062844f00b2171c71081b31c5a075423b8471044638a471183230aaa01d40018e0f06661f0470e400389be042c44e800301a101660068d871c560084455806b00e238842f4847308da0fdc7168e291c46087c10c814300b213ea038c5bd089e00346c380210d0222ac0d98e2d08ee11c43348e291c4641743e990630f4e1fbc589886f0ae6384c0e9838d12d20b1c70c825d1fd1016e02d8e2100420aec1148e15001a361c01b8afd0e961e9c5798e2d11560b0433c804300e23862021c293008501c60318021057600346c38511114d016e01088ab001a361c03585dd04520fb470a8e29006e115402d8e2d0cfe02aa02dc5dd08ea027a02cc1ab1c1d00860388e251c36016c0328059004238ac119822d1c2a385c0508745209a2d249748e191c5a11d485840a1801a361c01b8afc80e3386c02d80211c5600346c3869b08ce107202dc0211c56296471080211c56028402d869b0162388c0608e1f075a08dc0388e2c818310bc24e40b19c42008402d82371c5a38ac1d880718f5a08cc70a405b8142388402c80211c56389406980c11c46033c70c807b216242bc70b805b00e21a4c0588e2c80b70184707800d1b0e016c43b82a11c3a0e7c106405b833a06a402d40cf8182388c7108e25004238ac52c8059001a361c82e87d3207a1e2a060c0c11c4901c602c800d1b0e0a9c85882e500c209dc7078e15065601c2060c0a100fa42bc70b8e21001a361c0588e2d055a053c06240a19c42016401080a081630a8c0068d8701a627da053c54107ad028606180c1017a38ac0068d87046608b470a8e17006e028471692e90f1a41343ea874515fa389486184651c52388c42f924706da383a050c00d1b0e00dc035823708ee389471480d312762bac191807080b30084715800d1b0e01ac6bd80591c2e08cc70a80370162033c71085c90b9617140508e2d046e1a4c2238e2504ba034c229896f014e2bf471487450e8e412c82687c30efe07dc184810508e2388c03a83b1113a202426e84df15d61eac35b8323106e03e485a80e4820b172471682ad0b7a35f48b28670819f008471585bd019e389434d846713de127c94f8610819f02c40068d87004238ac1198e15006e016470b85bd019e113c239846d08ea38a47118e2d0546035c70f83b307fa) (ReplayFast.packedGroup 6 0x37404c40e595fa114c97d40d78202471a06ac63f21d1034e1de83fc81a3154c97f40cf8c7618fc17240c78c7e095414640c188fe1a0a058c6411ef502be32182d90d4902b6331911081570f5480b40a992b644a2052c5a907ea17b2050c645051d027e17991290746089419e408f8a82166a039c02d003a04a2038c51b149900260048e711cb6097c735406b80d63a2c0ad8dbc80d705240a88da680cf34542ab8d3880b73e1c69e405980b23ad40a88dd080b3057c0a68dc080af3f542b740478b4e1842022d2fd008e4faa021c043144a0d4c1ab8349008a294c53d8a3d0df24bf417d833d008f08b41d14043a37e3f340f7804306f6011c5298385070628f41a88a7b267a29d43378a7311de29e4307919905be4164120404780860dec8df8fcd009a07bc45688b1069a0d6451e8a7b27861be453c8a7311de29d4306821f27c2258c29a85f30281010e8df8fcd009a0bd436e88ad1162010c8bd80fd03c200c40238a53069a0d6451e8a7b0df20cfc4fe89670b5a1962023d1bf008603f40b780430fca46fa022c3530692294c1c18a3c80874cd41b38a2505f60d2451e40399b02254201bc6430c8a1272019c9cb155d00a61bc8f7e804f12ac38b402186e21e72008c63f04aa18da007c6450389003618d832101fe011c0c780950a8e04aa005c4a302aa05946cd400980123cc41338f0a801309b41318f08800f48e445d931f194d0016336867508e218da001c077011e1992000c7d9000600346c380e9082e000471084f71c5213bc713800d1b0e386c0028e170006031c26c87ef000e389422a8575090612241f78b13246219fc4a38e2a800f105c0008e2109de389c0068d87000603ac0b08e128003386c0028e17052a105c26b80010e8a412c826800700b2084400883ea800f105c26b80010e8a412c70d80051c2e0a54826806b1c4a114c1f38011090e083a000c06b027e386c0028e17082e135c19180011c5213ac0194001852a00346c3800308be00040d08e13244a2bf40818007226a1e32000c003018e00346c38057021201640008e24800b386c20b84d70006031c0068d8700ae01ac09f83331c3a0a5c0028e2100121d1439d815f1c52384c22f8555244a0006875800115f900260028e21001a361c70d806b027e0ccc70e8297082e135c00180c700ae412c0b28e27213238a422f855526710016035813f0662105c37f8003017235f427a83bd0151000e03580371c42002c00184731c5206ac7078141001600dc710800308e638a40d58e0f07ee00e2001c0371c42000c70b800b000a383c0d48e1d00ca487470c80290e8a413445a4005801e00247128027006e388403280210006385c14a800d1b0e01ac0a1832300521d1482690b5041e085470c80050b7a01ec4ae8755018a388c70f82b301ae38b2014c00f0012389401b8e21001a361c01485b2801f00dc710800d1b0e003c2778b3c801f00346c380031c2e002471280371c4201940078e1d243a386402185bd0f1641343a280291c3e002c70781a303563844714807909ce03145ad81528087003c70e800b0012389401b8e21001a361c01080391c1e06ac7148f9b020d00e60048e25004e00dc71080031c2e0084455800d1b0e13bc27b8e271c5215d48ec84d91c461fbc24183ef2461003e00580371c4206a40d68044801700247128027006e388403280210006385c14a800d1b0e22ac0218e19001e387c01c80290eb61d1403a800b209a388c107846d243a0c9c70e400f8086386403d80091c4a009c01b8e2100ca00840018e17052a00346c388ab00ae0ecc00787cf00ea388c236921d018a3874159805b0ece3f0a02dc0371c4201d4711846d1f35003e0218e1900f6002471280371c420194010800f07f6487406283f91c3a0acc3b3400fa0f600346c38057004222ac01380031c2e0a5401b8e2108da388c03a87590ed611cc71492430f42002471284751c5a19fc162838d0186010c70c805b1c3a0e2c1918361041e384400780a502d5016e01080031c2e0a54455800d1b0e015c01b8e2108da388c2398e2924861e840048e2508ea38b433f8948808700247128027006e388401080031c2e0a540068d871156015c03981db15f249343e785bd0f2a1d240148e1f076647648958e231c5a185c126402980722bf2004c027006e388403280210006385c14a800d1b0e22ac02b8467001208dc10380c50566386403980290f9e2be43a485bd22aa0afa014c009006e38840328467046e081c06282b90051002601b8e2108ce01940018e1700ce00a490e8e1900121f6c83d805b2169002601b8e2108ce01c42de83fb075627bc0048e231c5a01940338029243a386430b80431c56009c6be8409083e12748788695013e38a40d0858f1c25027e27b8589122901c60048e231c5a00dc710846700ca019c014921d1c32185c0018e1703b6008414a83370f15019e01080031c2e0a5445580091c4601d40068d87004e00dc710846701a9010e0048e2300ea38b401b8e2108ce009c01080031c2e0a540068d871156015c2e0855d1c3a00a48af887d06fa1e8430140299c3a119c0d481ad033e383c7148e1309ee16242b74009806e38848ec85bd0052387401b8e211f86009c01088ab0006385c14a84d70012383c27780339c4e003457d4029806e38842338065001a361c01080031c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac35681310b6910de23f8f44885f3bd47394429869a2b4a20ec379094e45ca20cc3570a4102c636e80b0882f152c48f440ba6ea2faa204cbf506a62c3a203c349172510065f783f786b2326a1f6cb910c022e4a1f5c51b0e110f9e1a88b8a879f0d5c58443c986a22e0a1d3c6230e4109d6637827519350c4615f86cc85df2fcc1a98b0c857f00542f242a9802a0f22106c34915d105ee15f82a882170f4c0c740b583c227e2043c4df010d018e00a81210621018603084bb17ed01861ac834d1725017e6e58159029a36943f18db680ab042c6c94015802a3f340314015879e005402f83cf00aa248c2a9892080bf4a7c48d401f8bf6247200ac015079e083405a806100be007c019800b024a07342a091ad0e2a402c36181330bf21bd40f785bb074e249c1f38938803f08341e78525124601542a88920802b083426b83a7079e007c00a883b02f6402c1f686c3038e04a4994420d83de0e9c1e7801f002a018c17783f7074a08341bd812b07d63c844968117127223bc49343f7874e007c00a81c707df04ac8df42ef89ae0fba031c3a700c60184460834905de23a21f7c819079d0fb61d383cf205e1c521f5d02f074d0fa66e1815f1d6d0f9e48e892c87ab0d5c58643cf879e0e9c031806105dd0ba60a8814d1ba50a8e15182e8879f0f5449f43ad875a0f3a1efc63d0a8646b21ecc3c71f910f561a888e887a304948c486cb099d0f068ed8022877319048d6436d824a0db2050c09101410ec6092843d09a50ebe36a88c8874f0e9c4788359127d0e9e47883a725e64bd21d3c8e9069a23c20bdc52502f620ea1cec64323590e6e2a08592872f167c2fd85b4872b26dc1a5899e87232674518837913550e064cb8377146d0df61bc8fc886db152426a42d385a61a0a1b1c02d003e21d44b8912886bf01e406242e19cce0b845a140e381c60ea21aec08100010d1e37f85031b3e1b2c198433f8da61b5468243378a821352198c6590de5042671881091c66109c76f432d88ae19fc2444315802211c43fb430d8b0a1262175c2552135021e11e8751010d0ba606489f685c3157c59b42d38842186214dc29b1f690b1e5618acf11de2b22162c0071ebd0b0e22b8b60858303b424f42bf89ae0f0c2898c92855f0f2c214929c85530f0c63e42a78dd2154c395429385262192152c47f0d110a8600b89c0853f167442b429b8836367a138c271053507f60fe820300610a6e37f903b15510a5e257813285271fd493e4291a7122c42146c51b0b490a166b385191a1d09b624886a484cf1b844c240eb81d6436a0d0c6e90341076608381d8833717ec0cd42658c1e398a12fc6eb27d9093636d88e08497032c4bf42498c7623fa069c6bb01a508f62299112814b1bec052423785b21942117c6fb0be508ae23888808443190c24542198302478210bc4af14310856287839084270bfc1ce421185461eca051c2f50145083e00c896283f722fc35c419383260e9a0fccc710aae31fa0f2c04d03c907de159862d22ed068e15181a281a71b0436480d283cf0f2c28b8a3e83b711ec34441d99522008a0ebc6d524b907562a291f52349074e2a29000838b1b543cc41c18a8a29520c2c185026506d63688e9a83670de443c41ab8a864f220d4c1611ed20d920d3ce4d034e2df41aa8be2834f0d1c1a58c4c834b06946bb86551af10696326864f1ae9068e23085c91ed906862d186550b9d067e0d0819f0e71067636984188337167c9c188f7129d064e28a851b18c106460c992e518c9063e2a384cc830b3e7c2c941718a0603ec4b2404585f60e0c022416b8472058615a822282a70ba418d414f8a4a1c52097c1cf12f502fe32780be820f18f47c640ef83e620843d7830d0b6d019636b8519022a019436b853680cb1ad492e405388ee054c0ca807900a601949e380ef0e3601940a782b902a60654029819900f204bc083930d0f061122083c6db0e361b7407b8107089904be07781530332065436d871b0dba0ae423b8361222a466c20a40ef80ca053c0a9819500a6066407e807908ee0d7c2b89083025e1c8437d80ef0d9a13943c1859a82970bac63640bf90a21cb2032d08302a606646fe805302a60664032814b0bf202d41bd84770c921c840b080bf0c7a12742cd8509205624fa0a5c1530db24cf4097406580ca018c0a982b908ee37f409783a90296279437d857080a711dc85482fb0ae21bfc816805282c31a2c29e412f88ee44048ed843880a70ae40a98195210611dc0cc836102da01e40b09101087245ac8ed863b06c61b7435d812f244208f44b086372336014c20a4161829e42a423b8153032a15c437f819902da0bec03c81610e3603bc0b586cc81df1efc8a280410d1a1a3c077416ba15211dc2b882fb0dfe13cc45241618572054c0ca9083215211dc2b8819906c205b417d807902c2169c32f89010c6e05ac07b844d009e124c11086ff05f60ae423b834126422794279812f0dba17420b5c3c1082a16c48cd41618572054c0ca9083029e11dc0cc816d00f2275429e916b0dba1b6c4b082e101dd054e2a29082829f0ae423b8fb9243a01e488d92812105052e3478720826f1b54465410b9be6108c6f841099c623b4a083c04f23360f72082c3bd07f100ae00d802b0255040e05b81ca81ff048408d87be81f3183497e40f193e6044c0888b2c81d3) (ReplayFast.packedGroup 6 0xace159847a89cb1b2c314444d8c8213920f3c51703cd0cb62a5844c81b3036419640ef86ea03ba1e8c54907a109963218264867f1b4419f466785e62ae2161c299058511ee03d847a81bf18fc06f45378a6e28321aac35511a5121672784848ccb25343b881428cbb1d4c8df82f51f9a47847f2465785e20dc4042465195260dc4608463785ea1bf410f84488b771d4c2dd45f78c8a022c52245d78df61b242fb83008b7718dc32885d70ca2182c2f082cd0b1516ae2d585ba8ca318dc02145f787ea17da325c57b14e20aa231bc2f30dfa087c1a08a711f9a03ec316c2f30dfa087c1a086dd027a15ec23640ff94e203fa021c7030085169621085a48c530bdc21080ab06011876284859b1ca1186e326884f110a244434244b38d9612cc25882a88c330b4412146138ea6008a304c35715b900ee28e803a8093012413fc27f23f9181e8a592348c0b26b41bc8a328b6316c451046038c021c722acc0e10ab117ce6b5837706de27222f8d17b11a203122f7cb4f0a2e2caa2f6caad0481019e03385531a3d15de28d8c128a7314e42bb89c686ab0d541a588d886ab2de41aa8ae08bd717ac4c98371139117ae1b9837914c1179e16f8243048219bc15a83a280c7179c10281ff00c517a636582f912c9179e18d832102420c022f2c6a3044a17d2031c30100c60c722f0c38b0bbf0bd47e6917706c90c7e17b831e8b630dd41bc899a8ab315641444419883204d438185b0883304d43818043083204d42ecc70300c10a5e9428073052d106620c85d785ea466418d91bf0ba308647f245cb83ba165a2e3c35106ae2b920e5c6db0395171618085bb88420c722bbc37914bd0d7e1af898706ea267a1c0c3810aee0de44d845b386f222522d8c061026a155638185550085169623683208b1702dc10e81ec883304d420c458981720b92156c2ad048115e60b9812a8093012402681988aef0c141ba83808aeb286c28e8cfa8acb04242cb455d8dfe1c322acd06b051515568c082070bf202be3ff80af01d639522a8c495091a031229cc37106e6264229bc51b0a2a338a0bcc37902f114d616a8916826b0d6409a422f804616b41984135845e04d45f744f786b230d2117c22f0bfa04d41ac8bf0826b4f9409a44e192ce0cea26ac6e124d912e625785068917208c69b42e186ae0b82224c34101f70bcc0a080fb06391086093848a87db1c7c2c5869c87c719049dd4297842e0a5a1edc71f0d3d0a5e1ed8296845f04d4117844926450a462b892b8845f17e416f8995151e43548cc41358e06001c09a86ff07da1c0c10385f9043e08bc2108357052104d6381800707da180463d821f07da18042fc8515190e12ac37e81350abe1b2437086fd0d0e17bc1f1864909c2423448743ed8e06001c1f686ff040e17e410f822f08420f3a248cab9005604f41a3448b823e00c21f6c48b07d9071625281c4891731d437e8703043e13541ab8b0905e6320409ac55f09560cf41a0837b026a12e2224cfcd040a465436e82fb040e17e437e821f0682083c1548491077a1a1a210c2f310ea42ec1ec43ed8e06001a1f5c21327210f662369128879b112474f404387da010a07fd1bf05ea0c6c0ff82050ea61b7406b83cd091603fc2d3811f0a050f3606b861c8087010c20c41db9fe60d2c1e641b38e7221ac2a7874103b64d3a021ca651f9a07bc1f386e1008606cc2d092830d7a207c1bd883522f6091430d41b386a22e3a021cfcd237e01340f78a7105ea13dc1f386e10da20fac0d987090a120f2408f804308420afc0ff837908ae0f641e1824d25520d445c643d987b204ca1e4c51b079106ce3688867008606cc21043eba37e1b8409283c907d646fc09283c91f9a07bc1f386e110ca20842db86b1237e043428d87428a6712d424545218392144616e83a88a070bd427dc31b040a3f948df84f981fa04aa27bc753083113d632680c089e703cc24244f18cbe46da136c64104d906162578541030913be28f8296830b4a1428f818489d714745c441f983f2154c2af8c7287db0d441f641d5838e4a040ea81c087db0fb45c544e78a864b3a040c6690cd6031201cc08100710836214820d16d913961718804878310ac1e044dd80a2115a1e0c6db0a920f0226dc2dd05960312210c351136d072e257848a821302e40e540558212054402a8d970842109c6ca44d99c0e054477344d59936134e28a8c7488530d4c21444bb96da0d2c57444a3962207cc53d431f80560c7a1afc37713bd005600a835e868f00541a34331802a0cc20f2c01503c907f600a81fc84e3005413840eb802a03aa0eac01503a9124e00a93b881af005406b4491802a1efa245c0150fcd03fe00a80fe891300547fb40ad802a02b2001c0150005121e00a9054876f00541db4485802a3cca241c0150ec511ee00a88bc88ef005433242e7802a0b9a239c015092503ce00a80f2823b005408e4301802a0c0207bc01501ed09a600a826888e300549e3446d802a14d2231c0152439118600a923288bf00548ae445b802a25c222cc0151fe9031600a80c4806300540184457802a3daa22ac5452612476c009445386922db2217c51b085d10de6538c5f04ea10dc6494451951226fc1bc8a52889b3e94083806c88930dbc30444478dba476a21ec353160104c630083cb026210ba21cc64521d1079e1e581e70263)) (q (ReplayFast.packedGroup 6 0x54a02bc04700a2000432e8a4712d60a8451d8473267a0b3c0f78201045208cc340809b07520e8c33281e920161b1418e84cb21d2015c29080f304320dac31180b5061a0fbc08284690d261a3c6dd84231b1104161fe868f1b8236e41088dc480af1ad47ea80570cea0ad2023cfcd0cba0acc0238001040208cc0a4861114e212cc082813302f60ea40d7804319361b4c2d94105800207fc1028a710b8a00b4259865d0dba14b42a091ad08860c648f08105078a189c1b542b385663f32162c41301890ae67e186328567000432e8a47267a07bc100820503fe08a4119868114e2026c22b83a90cca17142d682b30266402c35a8fd51f7e19d41ff82b5816a07e41f7868f1b810ace36e870b128902be057918085631c3c38a86c509920c72131c67102a2057c7578ea90c2e3ae2125cd470abe34b20f4c4c9237d058616f93e303fe1b7415a82f504d208a40b082db0d4505ce1c1809e82d724ac49e87e91261056e00382e882931844114844881b31c044a240d38ad607e47a88f6103463cb2065c2e90193032412540b5971a2e2c00f8b90810f0fcc062406b993e48ea02fc17b03f215ac7af40018dba000436a86ab00031a4436e85db00be000431d91db23323f3410286f30b1a1a84035800b0256009405685210a9901ae36e80012332017c348863b1f9a0804102858d01a61bcc35286a10cc6198422f89ed032608a433c85db071a0f7c222805703f207dc7728f2d06561032000c05f02e60004894831f048605ac308400182e6017c2ed869103de08140ff8201016a034c065800100d6026c043868107460584186805514d20fbc06c869302aa36e46db87c71b1103666fa8d99084e3802043c17300020aca035c0010d22176c1ef81910ad607e441e8e048003032c348820503fe0804069805f02e602d42ed838d0dba0c1429585270e061a041d487310ae60f7c29083a314e205842c3870b013616341fc82b1057207a4312857900d60004043826302921e943d487b50fe20d6c19580d91b89021e0438dd8800305440ad800083d3015439b8b8113a2313c4598c5081971a440b9805f07ba032c23281e90932148424e41e988ca0f7c21881910ade247c0fc86110589032e02f83dd0d220814100817303d2026c24c8521075212747d1846b01960ace0c986110565032e02f83a30d2208140ff820101a605cc05a85db0d0205848df91e107de032c1fe42118b921cd2065c21102aa36cc6dc8dab1b6e37046c482950196255a108cdf71b7e38247028dff09be0cac10843fd9bc205546d743ef87de05940a88edb1dd20a8c71b43ef82ca054476141e987be07a21eec5910a4d034e1ee802d07dd02d67e183fd247a034c0168639025602d21fcc6dd07f2189434e43f98dba031423c86210d3905ce7e6933d03261a442d381730402010c4f18c7d18de29ec1bc81c483d31a1c1d4405f9f9a0b7c119805f0a56064c0f482b3800e1ada0f4c05f0a5629c4119822505960b7416f86910b4e0acc0e683df0e5e031404085f503d245441f9871f07f10ace38b805f8466081438786c5063a04ac07e805f073e4cd202fd33d040a08cc38786c5063a04ac01683fd01fa1a449b583df07ae29c4112905f03fe07bc16e82df0bb60e94079836b00be0acc237842580aa0c3662e8c59003e315a159c0590e6a032439b805505660ba4125c5c11bba16fc6f240c985d2057c0a88ead0b863a9a02fc23326d61c3c362831d040a04ac07e8691074a29c416e82df05964cf41ef802d01e6113c1fe83d70e2a089482f85db061a11ac24380590e6a27ac064805f0496109439bcc530abe314239acc770abe320a064c2e902be05447528eb91c5e3a9c51a80c9126905ae99e816a8e634bf499e869a8e5f1274429846b0be918ce91e863882871b0c01681430b5a0f142018fbf03f22334772832b1e59001600286328e5b18cc31a807d057d1cae82c83208e37182c0b547178a56176c01943f987f2409c7ea470d8d2a1bce2c7907c815f49cc05745c18b822a12373c31b05ee05aa131cde91bda37ac6f78d91084e172462c40879bb636346f18ddf1bba36bc6eb8263010d0fa61f4832b064e3b2a1f4d1f31e3d0ba617483e88dab0c6c19086c50d9201042bc46bd9e02053477346b9a22e0c8235bc5db09b11ad605b81cc8d5b3b6407b86468d57435493245db8cca0bcc345427784ee450a160c4670581112617986fd089116ce63e89e314f616cc64941058bb60ef47e5810482e71b740b945918b220ea234ec579237d1636293858d0e411a6e1208161074500060008e8f1d120a8c74346939c0205546de46918ea6140a347c15506563782338ca7d029a0cac6e3424b9b1205346c5416b82d60e8a0a4c6710d1e05246d8824b1b650146027805106411a3e6d0824b1b4519c66c48149000116ae7ef8fab024e0c82272c4c907a619c20c7c5470966063c26783d3023e1394154405b9f0e016a2d4c6c90b5216aa0b9c8750cce1bf40b9468d971a17ec5c5405b9a46157c02d468b86360c740268fa88d1302e41ff46879faa27c2340d2fd0df20bcc894822908910abe2fd859f055d19f61c986848cf72b5c56e81e715a919ce8f0836a8ce3139418e466f8d8a17a629785e88cd7193413c9201199623ec3414669822604544cf46298dba14f223dc1ef051f0a241478f692741) (q (ReplayFast.packedGroup 6 0x437f86dd077a02a443a9129232a07fc3d892e30836047c25b820f0a5e2a9a01ac05100be1ec40038611015221d400080350256009409d403580be12640288875225246549d582f30002240408f81d31faa1ad433a80350166073201ac0a90002135c1ec82bf075601ac7418f551eba00d470641d380a244a40e982250751074e02882f300021bfc1c1833c80a301440e98fcd00021bdc38786dd267a08cc1d48fd507f60bd41de41d39f9a014400086f70e1e29c411981ff040a0ea47ea8143237e035c2b040878a5e445c00e841b208a1402028c12700a20b2c02f84990c22072c0f78225000e010c0438ca719422e4c64d890d1e55072e18d823f05ee088a0e0c5a9049a0be417b85a4831707040c5832083831b9c18c81ff0c2206a4120412781fe0002028c05100be14bc0f580d880a3017c0008127064207fc0a98321040a29c418e830107ea0be4362805104520294841813f0971014618e830105f204fc028412780be0bd408f812714e2000418d81cb031707fc0a9c6110d35017e02f800102931bdc9cc405f85be017a09dc2f30dba14bc24840e5a08a14bc27f405f8752017c29786dd05ea46fc7e684c7073a476c2e84035806a039202fc3a3075207340598fd500021b7402f912910ea02a417986ff02763ea409e8333095e29040f283bf092d04ee37f834103be0d1c06b8229077a04ec1f04143a08a1dc409f405f9f9a46fc36e875303fe017c8ed805680bf46fc38f805f09960f5a02fc3a91faa413c35086490746073405991bf00023f3402681ff01fe179c2fc8753208a0bd435a845f06f606bc02f81eb025603f41b581f700aa40ac62f405f8c9246fc0008fcd009a035c82282f5023e05bc98a836b0dbe07dc02f805518be147462a405f80aa017a082c5450d3204149a740ed8b361654076869908d212720a0ca1d0b3504162b3845881b30f5c06c40e38c761a92064c5310a6600c202fcc5501a2314a029c641235a10ec352845d0d41014636285d707ea420c25c4049a3b6095a005d0d50e550006000800b0d560c82000c00b0002048482c85111f55002e8df800100be014400580490a4e3f34563805304664bf2029c00100be014400580490a4e3f3418c8ac70a96247c02981872649014e000805f00a2002c02485271f9a2b1c11286650a96247c8d282ab14864a040e380f709ce165c02982331e42481c036857108de0ba40648d6904c62f4a024c8d709ca0ec2005c00101c6002c5638545038e0c84024869680170004090811b00a2017c071852507ae469456382ab0a8a4a040e3800b0dba3f3418c827f032a1c841408647057e04143878f210d860d8415c852108b6118420983c4820b08cc56340e38002017c05ace7b0a4d014602f80010dba14b40e392810a8a2b1c295812507620664028853d09ca0a0a02fc00100be075480586c5063a04940c8901d0cca054c50b8715001608cc1d4818d016a247c07140b580be402c38a81530016285c11983a90d8a0c74000818d0dba1c840c5901d14e2116c100822903aa04940c8810d0cca07bc05a84990c8e050c7e1842481d71f8c26c405f8dba000402f81d503b1017e02f8001016b02d41eb82a1147604941e884dd099d038e336806b1c12054477440d98086038a02fc00103aa000402f86dd03b1017e000800b00be071c0e081d308d21e0c24e405f80020db40c9800b01b2038c021813500bd038e24c843681b3002c24c86dd0002036439086110c6e19945388063003a3f34114823304020ea41d186470386020404b80e300860fbc043869281c70fcc07940d980020db40c9800b0002151424c81f90ad63d640438043026a44a40a4805e810f329c62f847f1925002e04380010016036407186a907ad038e30782b081b3000408b852c816b15242a583d681370f6c1d480eb0745021e00580010762045c293400b8dba002c8ed800103aa0e74011400b800215242a28527000246640c688750cca002a02bc2f5008f47844e140018002011c2d582dd01c5011e000838d0dba197402386790c76476c44b919905be271442c8fcd1faa413c2b480b3040208140ff86a5279e12cc2e2860f0c1608a491e802d0b5a14b40bd814100160c6426586cd078a1c040fb81f906461032023cfcd14e2011c000808703fe036405a824103de014404d80570cba1b7425985c50b5a0f4c082869b05ea0b6c31c8245008629ec64d8c5f13c61b4c014416b82ca05546dc4105805a1b741798105076d0366028807d076a171205ac2dd044a07fc043805100ae011c32e80010dba02d453885c5005a0ecc06c82f50e020eda06cc0810be902d611280b4810f3f34023865d000207bc10281ff010e036434d8241041205ac43a811f05e61b7425982bf0d9a041619a83a281b3011c043824103fe081432e809b00ae00045478a710966171406c8403008629ec64d89e318fa322436983790956157c7c440d98b4e1b741e282f50275021e0ff82050cba000416582dd010e01f416285c4810f0b74165822503fe081402b865d00021b7405a8a71096617142d680d90b5a021c1e240b593ea0e0c270409b8402186202bc0470002252c0a7870f1e424bf40f781ff0cca1cc41128fbf03f202d402c839f102d011e7e680470402015c0a481ef078e17e40218c9b13c60df453d4057808e000402b83210992) (ReplayFast.packedGroup 6 0x5541ff80d282ab030c1c540d38ad6034c0fc8e391ea23cb47b082a31c09054e25a883e820b41141b38181006502f6328927d272502ee1b3836503120e9a018c02d14e2018c17a8797004616b47e6820503fe39ec00086dd01fe00c405d80c9017a00340a940c9942e032429340bb805a000436e90a903b200b473d80ff00623f341eb860d017a08a41198a7100c60bd43cb80230b5a46fc822800106ce0d942f88181045611d405d865b020904ee1a68bf0826f215409b925b104a12f205ec0b7017219d205dc66d0dba0ec4293815506360c740ff8205023602ec53b813b00c502ee33682bf0c56188405d80bc82ab1b2c36483c514ee018a0a9c153056e0ab20a9c6750b1217b20a8d33d01fd04160c881048053316453a802913b905261b9899882771bdc1b4412f90923f246b941098c22001c0d2866d1e9100d635e803502073bfc0a68ee481db212447785ea813f0de41b889ce80e301c455b88ef0ae9023e0dc81b7187501a604f89090509012e3638a7708ad00b6000804b001a01a40a4802d0d7208d4097402d805a012c005800d01ce0524047404b805a000417a8fcd237e1e5c0ff820501fe4cf40a489ed01da402c36182f5035246fc8228a710a82108426683ab02160ecc02580330212040c33a838b07de0ff40a8816b02aa04ec6e28327034505461f48e09034637da0a4c02d01fe0bd48df8fcd040a000429280ec828709042c581a8827f4a7c030413b82aa05946da402d94e200b2097c71500c104ae003861105d100b63a9802c824f049c0af814d1b69049e75581511b91048629381490a5d03b6093812a8063183c9b5402d9f9a000407f820501da07fc090802d060200c418e812781fa467a092c6d320c900b60008205005a04ac097823526d50486107813e820b0fa40cb8b6c81ff000403040ed80023f340ff82050b8a00b417a816f233d036e06d81d681cb37bc0a88ec881370b7c8ed809b01c500d601a805a81bb0e8c112833a81af29dc19840bd8b5a1cb47e5867481531044892404180821ddc6a38d5b24fe341204fcd090a323582043cd0324fa3512026ca1f1aee354c6b383790dd2194a020cd4d24fa342201ac03500ce17ec367403580ce17ec245400d9fbe3eac020832080030034000823100160ea2006c001064241641d4800122660c82000c001001a00d402691a5070e2b1c0ea928105e644a436e853d020a0a0403185210cb203142d685670d5a4d3a026c00d006a21d4043810d225207bc00086ff019a01349cc919903d606341dc8447122624ac48c81b1126d021e01a8875021a000437f800d019a0bcc05486dd220e013403b807d016602f424f8445010e472499e8509127a244c498892b055e2462043c07700fa1bfc88380b3017a127c22281eb128624f4489892b02622462026c03505e6000400686dd00c619642d68612806b003401a8ac7234a0aac00091672502018c290802d096a031409f856707e24d3c28380f7090e1b041eb865a806b1d4c0068035009a0ea4028d1bf00460634223404d806a29c400680010dba0bd418e831b023604940908023057e01340f5852f03b20362026c1210dba1bdc1d486cd0302078c06b403585be29c47e6803505ea003418e8121023608940f780010dba018c11985331e52001c0f5852f1e5e010c64d8ca11726243465340359cf6003602689730002013437f800d073e027a006c04d001a000436e80350dfe0bcc894868b044a0d0201ac51f0a8213bc01a84c50e4101360068051075207240268a7107461b7400080dd040207fc10282f5063a035c0b081ed0e1a03cc2b381850a0618ec05693ce80a30b7c026d1bf001a01445388fcd009a0ea40a18001253e07fc06b81530df6021a028d1bf001a29c47e680e5073e0144119831900024a7c34580ff02b50396165800d0a42013400080c50ace061409580fd26690376538831b0d8a1b2c19083a90dce4114043c1270ba9014600086dd0a3e063c01ac51f0a8203b2015c0dd039900360288035005610e4100864523aa17dc006402b80a2021c53880010dee1c3c38886dd05ea46fc7e685030d1600ac102823301ae15e41d485ad1faa15f2043d33d00a1015e19880538b5a1b1c15f852f0ab9014602880010dfe05ca028c08702760ea401a83b900ae014c02891d910ba125406e844480a346fc0008035010e04ec1d480510a5e41140b4804d0df61b740728fb50af105a61d4831b01ca05a209dc2df010f021c0c58a71237e000402b8087024f1b74093804d063207fc06485d30bc60902093c2430bba08e2043d1bf006a014402b82c1024e4764043905f009a4274222408780020c6c36586c5010d039632090831f2e1a8202bc05100ae00d400082df02761904072908308fa15b209dc66f0639015e0288a7100ae04ec00386110a5e07ac34584d8827719bc00040578002014409d831d0636013401580568277000437d85e880af1bec06b852f02e1014602880350a8e0ee400084af0dba29c40c784e509da3b4408f80570276079418c83bc82770c6c17b86110d360b2c0e5405787ea0702028c0350a8e0ee40008a71031e1394768811f024e3f3410081ff08da184434d82cb05ba417c0288fa1027e121c25c86c10cb50146222841100ad00d6000805122520bcc37f80350e22017e97e868b0c2900d6028803505e6)))) (q (q (ReplayFast.packedGroup 6 0x4c0008061005a004c17a87971f9a00048df810d2756150426381cf02f615ac0ab8020805b0bd48df8673048a3f340ff8797008e04340f7801300021b7401691db00730cfc13a8071000e00e402b8855025e2b0c3cd884280c30cfc13a80710326018402b8d04805b004c17a87971f9a00048df810d275601a4009800b0dba0bd47e6820514e207fc22b8797237e011c08f82bf0b8a19cc0f7800123b6001c308802d05ea3f348df9335010a259c10c80ca805b476c003837b016e0f1c2669193005902de16380711f9204bc6218d6d04960af405f40b380160bcc3458340814b023c894409d85e6047c9c88a631f99023e37c805f85e6017a034c1570ad6073c296817b004300840478efe80b3157c82d405790b621543fd88250b721ac42cf84c31a1100e619f80391899012e6828cd51a5a35c46b68d47080a49ec2d187f90fe620dc802861f241e41da01ac035189900860e780710042299a024ca8b15922a6c1578ac28073310c02c8c18806b310c0448c4718120abc60c4021939e3024034803880271d4c01a80130c1616ec00586fd043e242a009c035013e0bcc0108fcd237e07fc009804700671bfc4fe838905e63f348df8fe501fa29c436e80a3004606241348141257242642b38341092608a40244013813e00847e691bf05e607fc00980cd008d004e010809f05e63f348df8fe501fa043401a81350e06000401980a30046062405e838904d218740094033813e008417984fa804b08a489440218042025c01a8021016229c405d820503fe027c17987030dba015c3818001006a008405891bf0176027c09a85291ca2009407587e312be1af2012c0b1237e000436e82350fc614fc04e4021817608140ff80350c76027c09a82f30e06000436e802500760084066804b14e246fc21089c50b5a073c1e1852d010a0cbc01982350d790216270836680671f8c01940218e06027c05d80250076064c010403b840a07fc17986dd0dfe035c1a085ad027a29c42364025817608140ff80350c76027c09a82f300021b741148227004a03340258a71138a17140e785ad0d9a0ce417440258dba02ec102809f05e607fc01d80d70452089401a863b0e06009433382bf0a7a02cc13e402590ea1b7417980d70b5a18ec01280b7151a014a01dc0bb044e08a404f81350e0621d40c9852b01d500d604f82f3010a032404f8085019a0bcc43a912903fe011c04f8085007644a40ff8875023e0bcc48085ad006900ee05286a7017608140ff81ef014a000404f8085019a114409a845700760f1c7e484d280771424099803b024a167c28e84f68197089c1744085813e0bcc36e80850dfa087c2dd85a70426192c1f54085814a027c09a870300023f340f780850cae032c1fb40d98e06000420040d391de23e43f440cb824a167c1ac8576816f04042ae40a5813e0bcc05b80a501931bf410f85bb0b4e2902052c09f016e033409a8001014902f617985df04360d0a05dd129013d02de04f82f3063602dc10f93df01f629c431640b7813e0bcc18d802183de21d408680010041004e00992b710ca1fd405b4021826a1b8438488650fea008405bc0bd0369008641085b723e21ac43fa84c1004102967e681ef014a1b8c2f581b4816b167c2e740a58e122194410901f0a7221243bb85ea805b1504264802d0789027e00085d8813b073c01940978c7a4092047c1bf036e283a038c09f14ce027c0a44069811e273a030c137086a351a010ca950042304a02ccc4718120f2c3a7405587160d92028c2bd060500d653885a480630cfc0388068805b481c4f7856507fd003629291d70265002e00086dd005a00c42a2800b23b6380c2f085450dba476c70182f51f9a0b3405b81ff014600042ec800d0286183c877859b0a12115464d400b82a20bd47e681ff035246fc0169045000200c427487970a8a1b7400585e1016e030c006812b253e05d42b886470b2e0cb42198035024e0aac028403586f6027401a4051806a049c7f1866d17160d341318c3e806b19b40358bef07260392005c2f5237e00b48228001006213a42a286dd00a200d4083800b024e0d140aa849d0521014601691bf02363f341028a71057e018c0a882f5000200c43cb8e7b0a8a1b741bd836504b200d40288175020e02ec005862707ae015438785ed0d860b9434483c480ab00c4016854505ea46fc0059045000213a40198e7b1f9a0f5c1bd8367030e05440ff81a9046601542c280590e4a03941c980f51d8e2db202ac545257201542a78c5318a22e0410a8c4e80a346fc17a802d208a00042748e7b02a21844003852b03261af2005c00d001624a42e540358062000409f4031805a1b7453882f51cf63f348df80630f2e07fc01190450b5a00c498580350c7618c41dd841325a64c3404b81a900c21c04307869f00a208c4065806700b1025e1dd860b014a237c2f285f50a52413c1138032806b00b417a87971f9a07fc8df8e7b0002025c03080b501a606a4064856b208a0d9c0c081910069034e030802d05ea39ec05a8a171ca21e5c0118a7100c600c498580d8816b018405a802c81930d1489c81ec80c31b7417a802d14e2018c3cb80230b5a00040a98060812f00b417a8797004629c40318031261616b48df904507563f3410281ff1cf6000436e8235045203fc06481530a4e06440828345012e) (q (ReplayFast.packedGroup 6 0x67c01f4021805e01c4015837713b24adc436881b0042275a015d2b710c63dd4435874100e2002c1c6802b00fe00c446288c7164209743358011161901fe01592b710d61d04432807100160224168891700fd0226005835e805700bc015807100164f940294071836a17f41ab8070807718ec01d4071883204d4021800b00c718ec585803b8c1613c2010cfc5238900661ab803b026a002c017808900322d3c2f78b5d163626ac0dc8021256d00660058089005e00ec09a801900c6025c3828070812f002c052809880c7002c01d813500c502269f2803a80e30a3428e80888097002c04f403b86ae01c400580a300e2002c01780a900a60b4401d85c7122e0d44025407186ae0b7c05885f9083218ec07191b70cbe198c04b85f9001604b438e85ed047617f48668f69146601c40788ab48163002c01780a900a600ae8cc802b044102a6017803b036900be01780a506ae02a40178135225202c404e82fb0dca009c02440b1805e44a409a80a90da2216c0da87790a2a058c0ae8b15134a05f45154099813200d2054c02f026a44a405480b107220d5c0598b2a816300bc89480a9016202ec1c08035007204c405b40bb805e44a4054813506ae018e03181b4816f0d5c01840b38a3606d2058d3e5005d02a628f8296814b0e0c8b840a38c06171a04fc8f5070102765158379134902660988030812f0b448ea86070511014e1a883570b6101361a883570a362b5a017c043012e013420c802f0cbe014a017c097009a17e420c863b040e0b7c55e823b236e0adc7b482230cc2006c01784f2812f0b6411080af2302452c0e4809500361c6a029c2df0c16090c11d86a3043a14842478fab002e0312026c0530c92027c1af85230099014e16f800b27c60dec04b850906be026436d854100a60a5c130856320da0724390854f013a0e6a04cc00b05be0d7c284837b05e20ea429080e901321c7c04e928f0b250276247869508c6002204cc2df07521484350858f091e296c03640978016024e1af81b4811f16b405440878962042a019c50f0389007601989d88033021c590401181be006400e80110d9205bc8d5401180220c5420a4089885e2ca203fc821161a4aec2d0883900fe2c3a043cb5503ce2cc203fc64d05a501ce31d89c480e32c741e58b2c80a74cc40748053013101b622c80f3074501a6324882880c7146c5804061a6e6428a02fc2fb070627f402b86c11201015e17d838323f63fa404240538a82165c2cd851f03b901469428217095e147c039855d0251013636884d480972c3456a8add0dc21c2491684f4809328b41bc89a6808f0ddc1ba8982808300cc4d4403b86a213aa01cc51b006b00d41bb8375131500d65148379134500c601889a080670de41bb8a2e80630de41bb8a26805b144c47e4025881e0312010c86d1036160a009c3cb149d002e005802114e2004c17986dd043e4f7c2bd813d0551008600986370015004e00086dd0042004c012929f005a152c25f806305ea054c3cb8034805b3f34005802d0026009437b805e805b004c38880258026009400582f31581009600591bf006200b4012403180261be404e402d8026002c80e85250149009600986f90a4e02cc01287128053150c86b40138042004c00086dd14e20bd40059195225207fc10280290dfe0cc401680cd06c60cfc15f803300da27f40d28c43158612041bd837124d900b6005912903fe0bd443a9195008e002c5389129040a07fc36e82f500520cc443a81ef021a46540108013000218f404b82bf0b5a00ec27c813d04e20894114836b06ce0914317817706f600b42a886a2805b0cfc03882c710b61c6442a87fb0f3e2094139807f005a01340188040805b03dc7db402980421b74014853f0016465489481ff10ea0bd40238029004202c404b8e510002004c17a868b039e14a42b58157020500a60058875021a4654010801300021b7401480cd020e01b46218ac31a5a34141b8850f075d00a6005912903fe21d48ca82f5008e002c0099195225208140f7887505ea00840008097067e01c408684f906d60d9c122837b058e00e47c080510111008636e802114e20bd47e691bf00c61e5c0ff8205023600a4005802d253e08ba01ac5ad004500a60108fcd040a07fc17a879714e2018c73d80130dba002c01a83310b5a00cc01440358016004c17a87971f9a00848df811b021a07bc73d80010dba01240518fe5004602f40c4804b006a0e24134861d08a901260108e7b1f9a004c17a8797237e04340f78001006a18ec31485291ca215ac0ab827507ae3d1a01ac33f006a012404983030a6e0dc415e8f8110aa0914412836b06ca1ddc0b3837b1a8e10b4696404980720dc40248ace80730cfc06d88551a1234144008d0e805b1be4543402987ae09d40844021a37e043417a87971f9a08140ff81ef14e2000436e8673008e0914010800b0076035c37f82290b3a16b415f85c5027a46e41bd803927321c4c284819d005a1cfc42d8855110a1fec41280291fc2021c0a585b88073002c17a80211f9a07fc3cb91bf008e081453886dd01ae0afc09e85ad0b8a19cc0bb803b0452091408681ef0026000402985ad053600e41f691da805b03b429c40219f9a00848df81ff040a0bd43cb8047005a023c005402d94e2047c22b82bf02fe002a010cfcd05ea1e5c8df810d03de) (ReplayFast.packedGroup 6 0x49fc0ac91c4809b013c0268031026a0d5c0208051145a2604370855303721282020c041036901460268135003a0d5c95b81b510c64f941bc8f750f6226c400789ac809b0134027c3570a3a2c1a026c031009a0d5c512404d8a92007436d8031026a1ec417d83c1070627d4011816d256e0d0c4328821036a00ac37f84af12ee0c442ce81230eea16d2015c01d026a0b842b5896707460e9406e822d030600ac1378e8080931bfc10b928502520bfc09e8341043e0142023c82101de13f4254403ba6c62c32018c00b014a4c8a017c07b00ee0a2a015c56b00a63c6a012c00b1ef90076005932280332cc40338b2c801f2b2c03340038002000c2fe804306ae018a001c0150006003c1688ac6801f000c00a800f004a10ac021400f80060b4400c80150c8a4abc050807b03c207bc101800f003a1424043811c803b1b8438487bb10ca218c1ea8821100e3dd42db859d0d62012400e400f802a000c37082d1014207bc957807b00e200ac3dd800f07a900ae2a58091032a0b44027877a8007005400181170085000e0018015004a0f04021402586ae0d4433d40038076000a00ec3510039000e00a8003038e46940ea837b0a12009440681aa804b005400181d50a122b1c15d91a506f6171c0d992b6800701c4001804d00b5000e00a80030a96082c2e3802500e2070c95b886b0e8200ac31e81af0da600bc26b8067008e169c018402f80e215ac17082fd005d019e95b886b0e8220bc43288210dc2167c8f886f10bfe284c32785cf0b9a1f24830823c805f01c495b886d10361c0c0a2852905c23d048148f3b1dca19fc19485810c1100ae31e82bb09b627347f5802a804b171c038806907a9000e00a8025005e0054012863d00060f1c2a586d30b8e082c03892b710ca20842da86f10b3a011c03383a105ba00c2012c003078e0f5403882668007005402d802f002a016c2a5863d0e521b4c2e386e100e21c24435874100ce000c1d082bb05ba2734324802480cf01c431e837b2056284c32480470b4e00c490c83611fe1011e1ab8ae1168e2cb40238b5080b7008c00a405380b61ddc033400f8386191404882d123aa4abc12880c5081e020c007848326164b22027c361255d00c6040802480071b2428685af0b5a000c23b8031009e4562018c5af0b5a1b2431e854b06ca000c317844a804b18f490c863111a20092015c40f005500be31e8feb0e4600bc01880b908e100c6391863d01e602b452e402f87460b8c31e8feb0e4602b452e8488802b002c0178015083217f43008703034e0d540878255006200542fc802f0c021c0c0d384190bfa0d5432f83e3021e091403784bb069e014a017c001005e00ec018402f802a155400a85fd005e0d2c021806380c61062017c0150c0210641c685fd005e1c1c3698b8315a62e1c20e8a3c802b002c00a40478aa61b8428b935d094e4adc8148739080621943248325053e18c200ac1190062005401dc897008500761ab8ada802b0f2402192b710d6007400586e1006200ec1a58b0d0f7606d40f7801506bd00ee0188641008e49cc72a837b2056192422693cf091a01b200ec00b00760074038c70303b5007601d80310c7a002c95b886510c6201c7ba8071036a00fc00e8035094e012436486ae80e318f41688255122e2a5c04782d7040613cc242840f06f6241c31a40478da6011a026c63d27c60dec1c2902b0c9211349e7848d090e118c31a403b8062002c01d804d012501a695b88631eea1b848f287fd04f1011e00586e1256e407c4328047133629ac51040538062107c3698a3d136e2b4c5c388e7171223ac0f98f810dc206ec2a9865320b615fc1bf82c2809701bc324864f10e217ca01dc6450a861f7c39086bf0d7600ea00ac64524e60b6411b82211006093c045864906161ffc246843f21de03cc35f801506cd01265118069256100fe024837700920dd44c6403b84aa45f418a82d701e500c62ec800106ae00c41a88ad4806300c41c685d8806300c42fe803f06962db4021834b083200ec5c6403f95d200c42fe841900c64e22018c119072a00440f78031007e0ddc1a5933f171d00fe0188b0d002207bc941881f106a20ac7ba933f10421b8430d804b007e014c532860b015d012e32a81a1259648fc202832715b500c61ca801103de1b440188377069624cc7e4812510f214241e383cb0d663fe418b810d00962e0c2688f6480970cdc5c14031872a00c4025807106be00440f791f1103e3dd40218e5506f62c141538b068097012c00881ef024a167c58540719616012e01d8042806300c41bc8011144a1484168906b05d500fe1a88ae0806300440f78fc907962c040398042805f26d44dd803b1379008614992b680230044894802080230044991402b8c9218c2010c0110bb100661ab8edc8023006409a801107cd006600c801100420ddc4ed402180162c2200cc02f002239d40da401186ae004428e802f00162c1a008c0190db601c400885f9040e1064300809b00950046038802f071a4adc43588630e823dd4015837706ea27640108031007e27a444d88990cd600444f3403f871a0ddc1ba803111ea278495b886d1036218c7ba886b0e8221943f086e109ea45bc2ad8583054a0304450819f05324102018d2b710da206c4318f7510d61d04370800b0702224444989890ab6160c15280c1037a))) (q (ReplayFast.packedGroup 6 0x844db8021029e013c790801b000204b40028009002602bc51e82df0bce09b4843835d1701008600d814f009e00040968f21000a0d240048013133e0b7c05785e704da2894843835d15fd0076002820c80370014026801b038e4a042388008803702e40618545000a008400e870f234a1b1437a805521d23da40168fab003607b413d80cf04b500b600280210e1e1bd400e91a501861b1402a8f690a8a43a405c802d019e09dc11f402d800a008438786f5003a469406186c500aa3da405c81ec8043009408b8008803b15140028715029e0554387801d038e000401085e7001100868438020805740249cc89ed0c1e179c36181211f5621ec055402788ce009c878853d0129009e22080372399007e21d80a70935007637a86fb0a550066127828a802f1c7c03d801700fa00bc87040138026267c0898b00802719a408889d2801b0dc41ba8b6d00022b4a004c009001a00461ab8005080d0036004804f000200140218b1080134cf402780110012010400085f9161200640008b0b0c9e00145698049109a1a1415d881f072e0f1c3bb88150fe6007c01f813900262c1c563899f1daa00345804013807a0004585864f0d06167c4618513005a0304786801d0aae2b2c015899f075a138c44383e5082e1f14256882d2492004a00fcb0b0c9e00145698049109a1a1415d881f0eee07bc341929f160e3c34025826b144a19141474011809e00140208027007e4a7c8e487110a124cf41a48b8d17162e245c1811500220abc51e8b8105a2191423d801e804f002402780410bf20004002834911ce23ac99e8b8d1716009c7f0837b22e200d400f40278c9e167c37786d7110a221c4448821105a1d043bb894f0b9e1a1418481f103ea0f9401388570e661e12004c00500821c54790870f0a121b0c37b803f001200cc442888b0fea206c1a48047029e4d0c5c14047800a0d2436c936b1712155c016853b136e2e045488549147a1a340238b8a8067002402780410e1e1bdc01f8f21000200141a48b8d1fc22b2c1bd8b8922e246940a789b706be00cc5c14009809e00040208b09000200145698f211616193c2fd8049103e21343bb868503de0aec12188e5210e00241438a24809f0014026c00b0419012632786ed1eea20ac0248fe080971bb443c926d105a012619380b4808b0014214404180162c3c0028349172100fe01d800b160500ee0028349170900e630780ae80331b4c00c403595a607cc51e4029800a2b4a013c2951d8100860cc819501fa258200ec50b0aae129412f84e3110a222c3fa881b028e49ea002c00b0009004e37793270b9d001600283cf0026001464d40198dae2c22009c005008a4dfa008c1f306ea0192007c3770b31001e2ab86eb112a4244837400594fe002c00293c327ca3df2002c00b001e3df40078007000a002c00e4005800e003c002801101f2002c01d8ae9071e0e6458585fb10a248fa008c00701f20bec37c836f061e034c5f840058022003c003800b0c7e0bec8be91ab04aa0dec1c480f9000a004c03085f3009600642fd8fe103de222440589168033095431f800b000a004c47785f2802716b40b682bf03fa02340634011801e001c00583cc801f001c005800f0022006405280128033003c00380110032002c0228a5100274cac1c191a5140626ca008c0a5000e0114005800f26560bec1c189f50f62059c0088b5716d626cc51c8b65006a05b43278343169a082439387e9109a4e8a008c9f502ce003c1ba830f15762b3c56487770c9e2ac4393881e800f004c9f28013014a004c3d88021001e002c0038010804301140094019a53e0e0c8b880568027009400980f92786002c3698409004201ac02082ef10f21cfc374802704a6236c82d926d060e167c416884f110a01d414e81ad129e1a1400c805d11b900862fd8040802700949e18013253e002c014871100921024020859f0bf600e45f68ae90a320084253840a8073193c37483531fe62c1c0df80d1081500a607c80248027009437c93c30db2002c02680390e1e03e42fc80410812004c581864f0da600fc582401380260d4c027802917f5013e32786d3007e102a026c0250df2002c01c900b0a4a012201cc02501f24f0c00586d300720102024c43d17cd00e601c835317ea2fb40e88be880732c0c5878039160d0106585835317e1004e3698012807f1bac02c40398da6074201acb6b0bf62d92018c1f3024900ae2ab819a804f193c93a40198c9e0062010c1250626075a00ecbf506de2c3a00cc67d1fc1004665086d310aa209425191f0801f003c03c8703001627d40fd400f803a000400c80310022003c00e850903aa00e4369835702c6057428d8a291346216c3bc8a0902f10066008801d006204d400c8357004e135c0da803527ca0e0401f806700421ec40784027826a4adc0da809d007e0bec0134019803a00640074011801e007401880190092004200cc1c711c500462a086db05f60e0c02f80850746435c1128010801f0074000804d048e0074018813500320d5c02092b7036a218c9f28f750f620e0400786048033007409a835700322d0c95b82fb0f624f940138b5100ce2d5200cc01d009a0d5c0188135256e21943fa886d103606d402789f507060bec0b6834302ce218c7ba880710421ec49f2802b09ae00648238b47001e2d2a027ca29145a) (q (ReplayFast.packedGroup 4 0x15400b843f01c2009c00c801f05cd004e29a80118022002c02240118002000c529801b00162ba4012802d2786114a003c00b001e000c010804100361b4c321863b000e000458683cd16164f0c9b89256801f4cf4001c01b0006004a006c6a50ab20a2a003c305000d00060008007800e0d4400980092012183c002801d0bce00342b9800f0072008c7d79198801b003400383510052004a003c011000e00a63078008802300a41ab8010804b0dd4012402d8bf60102015c6430c1e2352012c59f0061003e307800e800700143818002804319e4004401b80162c2400293a480330384243401585920062001c0030049004e0058010801b001c1a4800c801f1c3c3608f210026001416f85e701c60924073802b093500360058013160d001e00980051712013c000801b0e1e1bdc002800700762b62003c01b0e2a004c00786d30a12001400a8a3d001a001a00ac0af0011003e38a85090e1e1bdc36c8005176e155c0008adf0dae00545d4800f137215240038375149207641e080d517822e745eb8cc917a9006e0028025005a000c06c800500061c7200ac5190aae1bac9a180150fea05349274015a5464d0a008c0111621004e00d80050042002c00980150a0900b60028b928027004c0028b930043004c1a8834900162c42009c01b000a) (ReplayFast.packedGroup 2 0x5001e000c5c680010275000e0048013001600442de800700061b6416a860f0056099423590c90cee0054701843f0019004e00580110b7a000c00486d905aa00ac132930908d60bb486492af0935002e004801300060044005803900560b5413293c304061984331800700061b64390825505d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37039 : (runProg 6 (evenMask 217) (s37039,get4 s37039 0) p37039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h84 h93 h94 h100 h109 h114 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37039 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z901 84),(R Z5031 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1817,(R Z5602 u114 114),Z1817,Z1817⟩,⟨Z2677,Z6874,Z2677,Z2677⟩⟩,⟨⟨Z267,Z3880,Z267,Z267⟩,⟨Z1115,(R Z5260 u109 109),Z1115,Z1115⟩,⟨Z2050,(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),Z2050,Z2050⟩,⟨Z2897,Z7034,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z422 65),(R Z4447 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5353 u36 36) u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2238,(R Z5775 u114 114),Z2238,Z2238⟩,⟨(R Z3069 u127 127),Z7484,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z679,Z4921,Z679,Z679⟩,⟨(R Z1574 u29 29),(R (R Z5443 u36 36) u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2479 u64 64),Z6041,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z5193,Z958,Z958⟩,⟨Z1925,Z5621,Z1925,Z1925⟩,⟨Z2746,Z6894,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z305 7),Z4105,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z5280,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u100 100),(R (R Z5700 u36 36) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z2928 u128 128),Z7158,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z483,(R (R (R Z4482 u36 36) u100 100) u109 109),Z483,Z483⟩,⟨(R (R Z1340 u92 92) u94 94),Z5370,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2271,Z5798,Z2271,Z2271⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7602,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4941,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5462,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u57 Z2512 57),Z6736,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3809,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5212,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1966,(R Z5640 u114 114),Z1966,Z1966⟩,⟨(R u126 Z2812 126),Z6926,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4266 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1204 u20 20),(R Z5300 u114 114),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2159 u46 46),(R Z5727 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2955 121),Z7220,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4507 u36 36) u100 100),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1391 u92 92),Z5388,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2386 126),(R (R Z5823 u109 109) u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3335,Z7791,Z3335,Z3335⟩⟩,⟨⟨Z782,Z4981,Z782,Z782⟩,⟨(R u65 Z1703 65),(R (R Z5482 u109 109) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6761,Z2620,Z2620⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1078,Z5242,Z1078,Z1078⟩,⟨(R u7 Z1996 7),(R (R Z5663 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2854,Z6968,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z364 71),Z4304,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1227 84),Z5322,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2210,(R Z5755 u114 114),Z2210,Z2210⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7280,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4623 u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u93 Z1487 93),Z5408,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 Z2415 63),Z5845,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3390,Z7850,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4999 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5504,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2652,Z6814,Z2652,Z2652⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z5036 u114 114),Z917,Z917⟩,⟨Z1894,Z5606,Z1894,Z1894⟩,⟨Z2697,Z6880,Z2697,Z2697⟩⟩,⟨⟨Z288,Z3884,Z288,Z288⟩,⟨(R Z1124 u94 94),Z5264,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2055 u36 36),(R (R (R Z5685 u36 36) u100 100) u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7046,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4461,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1290 28),(R (R (R Z5357 u36 36) u100 100) u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2242,Z5781,Z2242,Z2242⟩,⟨(R Z3092 u64 64),Z7510,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z685,Z4926,Z685,Z685⟩,⟨(R u93 Z1590 93),(R (R Z5447 u36 36) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2489,Z6714,Z2489,Z2489⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1000 84),Z5198,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5626 u109 109) u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2757,Z6898,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z312 7),Z4201,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1161 71),(R Z5285 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),Z5710,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2936 57),Z7190,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4491 u36 36) u100 100) u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1347 28),Z5375,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2291 u76 76),(R Z5803 u114 114),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7624,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4945,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5467 u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z6744,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1044 u29 29),(R Z5216 u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1974,Z5647,Z1974,Z1974⟩,⟨Z2825,Z6931,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),Z4273,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,Z5305,Z1212,Z1212⟩,⟨Z2177,(R Z5732 u114 114),Z2177,Z2177⟩,⟨(R u121 Z2962 121),Z7247,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4559 u109 109),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5393 u109 109),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u126 Z2393 126),(R Z5828 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3353,Z7817,Z3353,Z3353⟩⟩,⟨⟨Z804,Z4986,Z804,Z804⟩,⟨Z1720,(R Z5486 u109 109),Z1720,Z1720⟩,⟨Z2632,Z6784,Z2632,Z2632⟩,Z3635⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3861,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1084,(R (R Z5247 u36 36) u100 100),Z1084,Z1084⟩,⟨(R u71 Z2012 71),(R (R Z5667 u36 36) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2863,Z6979,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4322 u36 36) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R (R Z5340 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2221,Z5759,Z2221,Z2221⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7289,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4640 u109 109),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5413,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5853 u114 114),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3441⟩,⟨⟨(R u65 Z854 65),Z5009,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1788 u36 36),(R (R Z5589 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2658,Z6831,Z2658,Z2658⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R Z5042 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1903,(R Z5611 u114 114),Z1903,Z1903⟩,⟨(R (R Z2713 u100 100) u114 114),Z6885,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨Z293,Z4053,Z293,Z293⟩,⟨Z1129,Z5270,Z1129,Z1129⟩,⟨Z2070,(R (R Z5690 u36 36) u100 100),Z2070,Z2070⟩,⟨Z2910,Z7087,Z2910,Z2910⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4471 u36 36) u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u28 Z1300 28),(R (R Z5361 u36 36) u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2248,(R Z5789 u109 109),Z2248,Z2248⟩,⟨(R (R Z3120 u92 92) u128 128),Z7543,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4931 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1609,(R (R Z5451 u36 36) u100 100),Z1609,Z1609⟩,⟨Z2498,Z6720,Z2498,Z2498⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1008 84),(R Z5202 u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1952,(R Z5630 u109 109),Z1952,Z1952⟩,⟨(R Z2766 u125 125),Z6909,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4208 u36 36) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5290 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z5718,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),Z7197,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z491,(R (R Z4496 u36 36) u100 100),Z491,Z491⟩,⟨Z1381,Z5379,Z1381,Z1381⟩,⟨Z2306,Z5811,Z2306,Z2306⟩,⟨Z3318,Z7641,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z765 12),Z4949,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u1 Z1672 1),Z5471,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2563,Z6752,Z2563,Z2563⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1053,Z5220,Z1053,Z1053⟩,⟨(R u7 Z1981 7),(R (R Z5654 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2833 63),Z6947,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4286,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),Z5314,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2186,(R Z5738 u114 114),Z2186,Z2186⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7265,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4573,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5398,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2402,(R Z5833 u109 109),Z2402,Z2402⟩,⟨Z3373,Z7827,Z3373,Z3373⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z4991 u36 36) u100 100),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R Z1735 u36 36),Z5492,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2640,Z6790,Z2640,Z2640⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u54 54),(R (R Z5251 u36 36) u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2019 71),(R (R (R Z5672 u36 36) u100 100) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2874,Z6990,Z2874,Z2874⟩⟩,⟨⟨Z387,(R (R Z4422 u36 36) u100 100),Z387,Z387⟩,⟨(R Z1256 u29 29),(R Z5344 u109 109),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2226,(R Z5764 u109 109),Z2226,Z2226⟩,⟨(R u57 Z3033 57),Z7337,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z652,(R Z4651 u114 114),Z652,Z652⟩,⟨(R u62 Z1515 62),Z5433,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z5858 u114 114),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3447⟩,⟨⟨Z873,(R Z5015 u114 114),Z873,Z873⟩,⟨Z1802,(R (R Z5593 u36 36) u100 100),Z1802,Z1802⟩,⟨Z2662,Z6857,Z2662,Z2662⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z947 84),Z5049,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1921 u109 109),Z5615,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6889,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z297,Z4077,Z297,Z297⟩,⟨(R u7 Z1139 7),Z5274,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u100 100),(R (R (R Z5695 u36 36) u100 100) u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2920,Z7110,Z2920,Z2920⟩⟩,⟨⟨Z460,(R (R Z4476 u36 36) u100 100),Z460,Z460⟩,⟨Z1322,Z5366,Z1322,Z1322⟩,⟨(R u12 Z2255 12),(R Z5793 u109 109),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7558,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),Z4935,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 Z1617 28),(R Z5456 u109 109),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R Z2505 u128 128),Z6727,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3803,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5206,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1959,Z5635,Z1959,Z1959⟩,⟨(R Z2771 u125 125),Z6914,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4227,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z5295,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u109 109),Z5722,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2949 121),Z7201,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4502 u36 36) u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1387,(R Z5384 u114 114),Z1387,Z1387⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5818 u109 109),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3323,Z7701,Z3323,Z3323⟩⟩,⟨⟨(R u12 Z771 12),(R Z4960 u114 114),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1695 65),Z5477,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2585 u54 54),Z6757,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1064 93),Z5238,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1990 7),(R (R Z5658 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2839 63),Z6956,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4298,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1223,Z5318,Z1223,Z1223⟩,⟨Z2194,Z5747,Z2194,Z2194⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7271,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z4590 u109 109),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5403 u114 114),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2408,(R Z5840 u114 114),Z2408,Z2408⟩,⟨Z3384,Z7843,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4995 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u100 100),(R Z5497 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2646,Z6807,Z2646,Z2646⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3876,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R (R Z5255 u36 36) u100 100),Z1105,Z1105⟩,⟨Z2024,(R (R Z5676 u36 36) u100 100),Z2024,Z2024⟩,⟨Z2878,Z7022,Z2878,Z2878⟩⟩,⟨⟨Z410,(R Z4437 u109 109),Z410,Z410⟩,⟨(R u121 Z1271 121),Z5348,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2234,Z5770,Z2234,Z2234⟩,⟨(R u121 Z3048 121),Z7457,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4683 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1520 62),Z5438,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2472,Z5869,Z2472,Z2472⟩,Z3456⟩,⟨⟨(R Z887 u20 20),Z5019,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1813 u100 100),Z5598,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2666,Z6866,Z2666,Z2666⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),(R Z5032 u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,Z5603,Z1871,Z1871⟩,⟨(R (R Z2689 u20 20) u36 36),Z6875,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z268,Z3881,Z268,Z268⟩,⟨Z1118,Z5261,Z1118,Z1118⟩,⟨(R Z2052 u36 36),(R (R (R Z5682 u36 36) u100 100) u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7036,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4455,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5354 u36 36) u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2239,(R Z5776 u114 114),Z2239,Z2239⟩,⟨Z3071,Z7487,Z3071,Z3071⟩⟩,⟨⟨Z680,Z4922,Z680,Z680⟩,⟨(R u93 Z1580 93),(R (R Z5444 u36 36) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6661,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,Z5195,Z969,Z969⟩,⟨Z1928,Z5622,Z1928,Z1928⟩,⟨Z2749,Z6895,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z308 7),Z4107,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),Z5281,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R (R Z5702 u36 36) u100 100),Z2083,Z2083⟩,⟨(R Z2929 u128 128),Z7171,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z484,(R (R Z4486 u36 36) u100 100),Z484,Z484⟩,⟨Z1341,Z5371,Z1341,Z1341⟩,⟨Z2274,Z5799,Z2274,Z2274⟩,⟨(R u63 Z3228 63),Z7612,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z716 7),Z4942,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5464,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z6737,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5213,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1971,(R Z5641 u114 114),Z1971,Z1971⟩,⟨(R u126 Z2813 126),Z6927,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4267 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u20 20),(R Z5301 u114 114),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2161 u46 46),(R Z5728 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2956 121),Z7223,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4508 u36 36) u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1392 u92 92),(R Z5390 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2388 126),(R (R Z5824 u109 109) u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3337,Z7795,Z3337,Z3337⟩⟩,⟨⟨Z798,(R Z4983 u109 109),Z798,Z798⟩,⟨(R u65 Z1704 65),(R Z5483 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6762,Z2623,Z2623⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5243,Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R (R Z5664 u36 36) u100 100) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2855,Z6975,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z365 71),Z4307,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1228,Z5323,Z1228,Z1228⟩,⟨Z2212,Z5756,Z2212,Z2212⟩,⟨(R u57 Z3020 57),Z7284,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R Z4627 u109 109) u114 114),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u93 Z1490 93),Z5409,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 Z2417 63),Z5847,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3410⟩,⟨⟨(R u65 Z845 65),(R (R Z5000 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5506,Z1765,Z1765⟩,⟨Z2655,Z6815,Z2655,Z2655⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,Z5038,Z932,Z932⟩,⟨Z1897,Z5608,Z1897,Z1897⟩,⟨(R u84 Z2699 84),Z6882,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z289,Z3885,Z289,Z289⟩,⟨(R Z1126 u94 94),Z5266,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2058,(R (R (R Z5687 u36 36) u100 100) u114 114),Z2058,Z2058⟩,⟨Z2905,Z7048,Z2905,Z2905⟩⟩,⟨⟨Z436,Z4463,Z436,Z436⟩,⟨(R u28 Z1291 28),(R (R Z5358 u36 36) u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2243,Z5783,Z2243,Z2243⟩,⟨Z3105,Z7520,Z3105,Z3105⟩⟩,⟨⟨Z689,Z4927,Z689,Z689⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R (R Z5448 u36 36) u100 100) u114 114),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2491,Z6716,Z2491,Z2491⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1002 84),Z5199,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5627 u109 109),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2758,Z6899,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z314 7),Z4203,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R (R Z5286 u109 109) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R Z5711 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2939 57),Z7193,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4492 u36 36) u100 100) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1349 28),(R Z5376 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5804 u114 114),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7625,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4946 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5468,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6748,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,Z5217,Z1046,Z1046⟩,⟨Z1975,Z5648,Z1975,Z1975⟩,⟨Z2826,Z6934,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z337 7),Z4274,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1213 84),Z5307,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2180,Z5733,Z2180,Z2180⟩,⟨(R u121 Z2963 121),Z7261,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4562,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u28 Z1398 28),(R Z5394 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2394 126),(R Z5829 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3357,Z7821,Z3357,Z3357⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4987,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1729,(R Z5488 u114 114),Z1729,Z1729⟩,⟨Z2633,Z6785,Z2633,Z2633⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3862,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1087,(R (R Z5248 u36 36) u100 100),Z1087,Z1087⟩,⟨(R u71 Z2013 71),(R (R Z5668 u36 36) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2864,Z6980,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4323 u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1244 57),Z5341,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2222,(R Z5761 u109 109),Z2222,Z2222⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7290,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4641 u109 109),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5415,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5854 u114 114),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3443⟩,⟨⟨(R u65 Z856 65),Z5010,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1789 u36 36),(R (R (R Z5590 u36 36) u100 100) u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2659,Z6832,Z2659,Z2659⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R Z5043 u114 114),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1909,Z5612,Z1909,Z1909⟩,⟨Z2719,Z6886,Z2719,Z2719⟩⟩,⟨⟨Z294,Z4055,Z294,Z294⟩,⟨(R u7 Z1132 7),(R Z5271 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,(R (R Z5691 u36 36) u100 100),Z2071,Z2071⟩,⟨Z2911,Z7088,Z2911,Z2911⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4472 u36 36) u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u28 Z1302 28),Z5363,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u12 Z2249 12),(R (R Z5790 u109 109) u114 114),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3121 u92 92),Z7545,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z701 u94 94),Z4932,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 Z1611 28),(R (R Z5452 u36 36) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2501 u128 128),Z6723,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3521⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R u84 Z1009 84),Z5203,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1953,(R Z5632 u114 114),Z1953,Z1953⟩,⟨(R Z2767 u125 125),Z6911,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4215,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5292 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z5719 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),Z7198,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4498 u36 36) u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1384,Z5380,Z1384,Z1384⟩,⟨Z2310,Z5812,Z2310,Z2310⟩,⟨Z3319,Z7673,Z3319,Z3319⟩⟩,⟨⟨Z768,Z4950,Z768,Z768⟩,⟨(R u65 Z1689 65),(R Z5473 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z6753,Z2576,Z2576⟩,Z3570⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨(R u93 Z1054 93),(R (R Z5235 u36 36) u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1984 7),(R (R (R Z5655 u36 36) u100 100) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2834 63),Z6951,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4287,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),(R (R Z5315 u36 36) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2187,(R Z5739 u114 114),Z2187,Z2187⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7266,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z555 12),Z4574,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5399,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u63 Z2404 63),(R Z5835 u109 109),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3375,Z7831,Z3375,Z3375⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4992 u36 36) u100 100),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1743,(R Z5494 u114 114),Z1743,Z1743⟩,⟨Z2642,Z6791,Z2642,Z2642⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3873,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u54 54),(R (R (R Z5252 u36 36) u100 100) u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2021 71),(R (R Z5673 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2875 u127 127),Z7003,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4423 u36 36) u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1265 121),Z5345,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2228,(R Z5765 u109 109),Z2228,Z2228⟩,⟨(R u57 Z3034 57),Z7392,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z658,Z4658,Z658,Z658⟩,⟨(R u62 Z1516 62),(R Z5435 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2454,(R Z5860 u114 114),Z2454,Z2454⟩,Z3449⟩,⟨⟨Z882,Z5016,Z882,Z882⟩,⟨Z1803,(R (R Z5594 u36 36) u100 100),Z1803,Z1803⟩,⟨Z2663,Z6858,Z2663,Z2663⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z948 84),Z5051,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1922 u109 109),(R Z5617 u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6890,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z298,Z4079,Z298,Z298⟩,⟨(R u7 Z1141 7),Z5275,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),(R (R (R Z5696 u36 36) u100 100) u114 114),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2923,Z7112,Z2923,Z2923⟩⟩,⟨⟨Z472,(R (R Z4478 u36 36) u100 100),Z472,Z472⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5367 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u12 Z2258 12),(R Z5794 u109 109),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3204 126),Z7564,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4937,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1623 28),Z5457,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2506 u128 128),Z6731,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5209,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1961,Z5636,Z1961,Z1961⟩,⟨(R u126 Z2800 126),Z6917,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4231 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z5296,Z1182,Z1182⟩,⟨Z2136,Z5723,Z2136,Z2136⟩,⟨(R u121 Z2951 121),Z7211,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z519,(R (R Z4503 u36 36) u100 100),Z519,Z519⟩,⟨(R Z1388 u92 92),Z5385,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5819 u109 109),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3326,Z7727,Z3326,Z3326⟩⟩,⟨⟨Z774,Z4961,Z774,Z774⟩,⟨(R u65 Z1698 65),Z5478,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2586 u54 54),Z6758,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R Z5239 u109 109),Z1072,Z1072⟩,⟨(R u7 Z1992 7),(R (R Z5659 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2840 63),Z6957,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4299,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,(R Z5319 u109 109),Z1224,Z1224⟩,⟨Z2198,Z5748,Z2198,Z2198⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7274,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4606,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 (R Z1416 u20 20) 28),(R Z5404 u114 114),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨(R u63 Z2409 63),(R Z5841 u114 114),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3385,Z7847,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4996 u36 36) u100 100) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5499,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2647,Z6810,Z2647,Z2647⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3877,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,(R (R Z5256 u36 36) u100 100),Z1106,Z1106⟩,⟨Z2030,(R (R Z5677 u36 36) u100 100),Z2030,Z2030⟩,⟨Z2884,Z7024,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z415 65),(R Z4439 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5349,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2235,Z5771,Z2235,Z2235⟩,⟨(R u121 Z3058 121),Z7465,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4688 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1553,Z5439,Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),Z6029,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3458⟩,⟨⟨(R Z888 u20 20),Z5027,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1814 u100 100),Z5599,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2667,Z6868,Z2667,Z2667⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z904 84),(R Z5033 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1879,Z5604,Z1879,Z1879⟩,⟨(R (R Z2690 u20 20) u36 36),Z6878,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z269,Z3882,Z269,Z269⟩,⟨Z1121,(R Z5262 u114 114),Z1121,Z1121⟩,⟨(R Z2053 u36 36),(R (R (R Z5683 u36 36) u100 100) u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7038,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4457,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R (R (R Z5355 u36 36) u100 100) u109 109),Z1288,Z1288⟩,⟨Z2240,(R Z5777 u114 114),Z2240,Z2240⟩,⟨(R u28 Z3081 28),Z7504,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z682,Z4924,Z682,Z682⟩,⟨(R u93 Z1581 93),(R (R Z5445 u36 36) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2485,Z6706,Z2485,Z2485⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),(R (R Z5196 u36 36) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,Z5623,Z1931,Z1931⟩,⟨Z2751,Z6896,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z309 7),Z4115,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),Z5282,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R (R Z5703 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2930 u128 128),Z7173,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z485,(R (R Z4487 u36 36) u100 100),Z485,Z485⟩,⟨(R u28 Z1342 28),Z5373,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2280,Z5800,Z2280,Z2280⟩,⟨(R u63 Z3231 63),Z7621,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z719 7),Z4943,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5465 u109 109),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2525 57),Z6740,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5214 u109 109),Z1023,Z1023⟩,⟨Z1972,Z5644,Z1972,Z1972⟩,⟨(R u126 Z2818 126),Z6929,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4269,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1207 u20 20),Z5303,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2162 u46 46),(R Z5729 u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2957 121),Z7224,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4531 u114 114),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1393,(R (R Z5391 u109 109) u114 114),Z1393,Z1393⟩,⟨(R u126 Z2390 126),(R (R Z5825 u109 109) u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3351,Z7808,Z3351,Z3351⟩⟩,⟨⟨Z799,Z4984,Z799,Z799⟩,⟨Z1706,(R Z5484 u109 109),Z1706,Z1706⟩,⟨Z2629,Z6763,Z2629,Z2629⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1081,Z5244,Z1081,Z1081⟩,⟨(R u71 Z2007 71),(R (R Z5665 u36 36) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2857,Z6976,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z366 71),Z4308,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1232,Z5324,Z1232,Z1232⟩,⟨Z2216,Z5757,Z2216,Z2216⟩,⟨(R u57 Z3021 57),Z7287,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z4635 u109 109),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5410,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2423,Z5848,Z2423,Z2423⟩,Z3425⟩,⟨⟨(R u65 Z847 65),(R Z5004 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R (R Z5587 u36 36) u100 100),Z1779,Z1779⟩,⟨Z2656,Z6817,Z2656,Z2656⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,Z5039,Z935,Z935⟩,⟨Z1898,(R Z5609 u109 109),Z1898,Z1898⟩,⟨(R u84 Z2701 84),Z6883,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z290,Z3886,Z290,Z290⟩,⟨(R Z1127 u94 94),Z5268,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2059,(R (R Z5688 u36 36) u100 100),Z2059,Z2059⟩,⟨Z2907,Z7049,Z2907,Z2907⟩⟩,⟨⟨Z440,Z4464,Z440,Z440⟩,⟨Z1294,(R (R Z5359 u36 36) u100 100),Z1294,Z1294⟩,⟨Z2245,Z5784,Z2245,Z2245⟩,⟨(R Z3118 u128 128),Z7539,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z691,(R Z4929 u109 109),Z691,Z691⟩,⟨Z1606,(R (R Z5449 u36 36) u100 100),Z1606,Z1606⟩,⟨Z2493,Z6718,Z2493,Z2493⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1003 84),(R Z5200 u109 109),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5628 u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2761,Z6900,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4206 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z5288 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),Z5715,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2940 57),Z7195,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4494 u36 36) u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1358,Z5377,Z1358,Z1358⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5805 u114 114),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7627,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4947,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5469,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z6749,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1049 u29 29),Z5218,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1976,Z5650,Z1976,Z1976⟩,⟨(R u63 Z2827 63),Z6940,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4278,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1215 84),Z5308,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2183,Z5734,Z2183,Z2183⟩,⟨(R (R u121 Z2964 121) u125 125),Z7262,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4563,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5395 u109 109),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R Z2396 u109 109),(R Z5830 u109 109),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3359,Z7822,Z3359,Z3359⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4988,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1732,Z5490,Z1732,Z1732⟩,⟨Z2634,Z6788,Z2634,Z2634⟩,Z3644⟩⟩,⟨⟨⟨Z194,Z3863,Z194,Z194⟩,⟨Z1088,(R (R Z5249 u36 36) u100 100),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R (R Z5669 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2872 u127 127),Z6981,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4350,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),Z5342,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2223,(R (R Z5762 u109 109) u114 114),Z2223,Z2223⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7291,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4642 u109 109),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5431 u36 36) u100 100),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5855 u114 114),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3445⟩,⟨⟨Z859,(R Z5013 u109 109),Z859,Z859⟩,⟨(R Z1790 u36 36),(R (R Z5591 u36 36) u100 100),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2660,Z6834,Z2660,Z2660⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R Z5044 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1919 u109 109),Z5613,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2731,Z6887,Z2731,Z2731⟩⟩,⟨⟨Z295,Z4057,Z295,Z295⟩,⟨(R u7 Z1135 7),Z5272,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,(R (R (R Z5693 u36 36) u100 100) u114 114),Z2072,Z2072⟩,⟨Z2916,Z7090,Z2916,Z2916⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4474 u36 36) u100 100),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1305,Z5364,Z1305,Z1305⟩,⟨(R u12 Z2252 12),(R Z5791 u109 109),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7553,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),Z4933,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 Z1612 28),Z5454,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2503 u128 128),Z6725,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1012 84),Z5204,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1954,Z5633,Z1954,Z1954⟩,⟨(R Z2769 u125 125),Z6912,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4221 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5293,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),Z5720,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z7199,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,(R (R Z4499 u36 36) u100 100),Z493,Z493⟩,⟨Z1385,(R Z5382 u109 109),Z1385,Z1385⟩,⟨Z2313,Z5814,Z2313,Z2313⟩,⟨Z3321,Z7675,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z769 12),Z4953,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u65 Z1692 65),Z5474,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u54 54),Z6755,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3583⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,⟨(R u93 Z1058 93),Z5236,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1986 7),(R (R Z5656 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2836 63),Z6953,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4291 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1221 84),Z5316,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2188,(R Z5741 u114 114),Z2188,Z2188⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7267,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4575,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u28 Z1407 28),Z5400,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2405,(R Z5838 u114 114),Z2405,Z2405⟩,⟨Z3378,Z7832,Z3378,Z3378⟩⟩,⟨⟨Z811,(R (R Z4993 u36 36) u100 100),Z811,Z811⟩,⟨Z1756,(R Z5495 u114 114),Z1756,Z1756⟩,⟨Z2644,Z6803,Z2644,Z2644⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3874,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u54 54),(R (R Z5253 u36 36) u100 100),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2022 71),(R (R (R Z5674 u36 36) u100 100) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2876 u127 127),Z7010,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4426,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5346 u114 114),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2230,(R Z5766 u109 109),Z2230,Z2230⟩,⟨(R u121 Z3046 121),Z7428,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z660,Z4667,Z660,Z660⟩,⟨(R u62 Z1518 62),Z5436,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2459,Z5864,Z2459,Z2459⟩,Z3451⟩,⟨⟨Z884,Z5017,Z884,Z884⟩,⟨Z1805,(R (R Z5595 u36 36) u100 100),Z1805,Z1805⟩,⟨Z2664,Z6859,Z2664,Z2664⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),Z5052,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1923 u109 109),Z5618,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6892,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4083,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),(R Z5277 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u100 100),(R (R Z5698 u36 36) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2925 u128 128),Z7120,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z473,(R (R Z4479 u36 36) u100 100),Z473,Z473⟩,⟨(R (R Z1337 u92 92) u94 94),Z5368,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u12 Z2261 12),(R Z5796 u114 114),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3205 126),Z7565,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4939,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1630 u64 64),(R Z5458 u114 114),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2507,Z6733,Z2507,Z2507⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1019 84),(R (R Z5210 u36 36) u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1962,(R Z5638 u114 114),Z1962,Z1962⟩,⟨(R u126 Z2806 126),Z6920,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4240,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1197,(R Z5298 u114 114),Z1197,Z1197⟩,⟨Z2145,(R Z5725 u109 109),Z2145,Z2145⟩,⟨(R u121 Z2952 121),Z7212,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z535,(R (R Z4504 u36 36) u100 100),Z535,Z535⟩,⟨(R Z1389 u92 92),Z5386,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5820 u109 109),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3328,Z7731,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z776 12),Z4963,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u65 Z1700 65),Z5479,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6759,Z2613,Z2613⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z5240,Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R (R Z5660 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,Z6959,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),Z4300,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1225 84),Z5320,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2200,(R Z5753 u109 109),Z2200,Z2200⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7275,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4614,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u93 Z1484 93),(R Z5405 u114 114),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 Z2411 63),Z5843,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3386,Z7848,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4997 u36 36) u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5501,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2649,Z6811,Z2649,Z2649⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3878,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5258,Z1108,Z1108⟩,⟨Z2038,(R (R Z5678 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2885,Z7025,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z418 65),(R Z4445 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5350,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,Z5772,Z2236,Z2236⟩,⟨(R u121 Z3059 121),Z7480,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4714,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u63 Z1560 63),Z5440,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6030,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3472⟩,⟨⟨(R u84 Z891 84),(R Z5029 u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1815 u100 100),(R Z5600 u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2668,Z6869,Z2668,Z2668⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u114 114),(R Z5034 u109 109),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1893,Z5605,Z1893,Z1893⟩,⟨(R (R Z2691 u20 20) u36 36),Z6879,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨(R Z1123 u94 94),Z5263,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2054,(R (R (R Z5684 u36 36) u100 100) u109 109),Z2054,Z2054⟩,⟨(R (R Z2902 u54 54) u64 64),Z7040,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4458,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1289 28),(R (R Z5356 u36 36) u100 100),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2241,Z5780,Z2241,Z2241⟩,⟨(R u28 Z3091 28),Z7506,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z683,(R (R Z4925 u36 36) u100 100),Z683,Z683⟩,⟨Z1584,(R (R (R Z5446 u36 36) u100 100) u109 109),Z1584,Z1584⟩,⟨Z2487,Z6713,Z2487,Z2487⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z999 84),Z5197,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1937,(R Z5625 u109 109),Z1937,Z1937⟩,⟨Z2755,Z6897,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z310 7),Z4190,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),Z5283,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R (R Z5705 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2933 57),Z7189,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z486,(R (R (R Z4490 u36 36) u100 100) u114 114),Z486,Z486⟩,⟨(R u28 Z1346 28),(R Z5374 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5802 u114 114),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7622,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4944 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5466,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2544 121),Z6743,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,Z5215,Z1027,Z1027⟩,⟨Z1973,Z5645,Z1973,Z1973⟩,⟨(R Z2821 u114 114),Z6930,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z334,Z4271,Z334,Z334⟩,⟨(R Z1208 u20 20),Z5304,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2175,(R Z5730 u109 109),Z2175,Z2175⟩,⟨(R u121 Z2961 121),Z7226,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4541,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u28 Z1395 28),(R Z5392 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2391 126),(R (R Z5826 u109 109) u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3352,Z7812,Z3352,Z3352⟩⟩,⟨⟨Z800,(R Z4985 u114 114),Z800,Z800⟩,⟨Z1712,(R Z5485 u109 109),Z1712,Z1712⟩,⟨Z2630,Z6780,Z2630,Z2630⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3860,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1082,Z5245,Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2858,Z6977,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4321 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z5325,Z1235,Z1235⟩,⟨Z2220,Z5758,Z2220,Z2220⟩,⟨(R u57 Z3022 57),Z7288,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,(R Z4638 u109 109),Z599,Z599⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5412,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2432,Z5850,Z2432,Z2432⟩,Z3427⟩,⟨⟨(R u65 Z849 65),Z5008,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u36 36),(R (R Z5588 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2657,Z6823,Z2657,Z2657⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),Z5040,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1900,Z5610,Z1900,Z1900⟩,⟨(R u84 Z2710 84),Z6884,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z291,(R (R Z3927 u36 36) u100 100),Z291,Z291⟩,⟨(R Z1128 u94 94),(R Z5269 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2064,(R (R Z5689 u36 36) u100 100),Z2064,Z2064⟩,⟨Z2908,Z7052,Z2908,Z2908⟩⟩,⟨⟨Z450,(R (R Z4470 u36 36) u100 100),Z450,Z450⟩,⟨(R u28 Z1299 28),(R (R Z5360 u36 36) u100 100),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u12 Z2246 12),Z5786,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7541,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z696,Z4930,Z696,Z696⟩,⟨(R u28 Z1607 28),(R (R Z5450 u36 36) u100 100),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2495,Z6719,Z2495,Z2495⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1006 84),Z5201,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1951,(R Z5629 u109 109),Z1951,Z1951⟩,⟨Z2764,Z6902,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4207 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z5289 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R Z5717 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2941 57),Z7196,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4495 u36 36) u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1379,Z5378,Z1379,Z1379⟩,⟨(R (R Z2294 u76 76) u100 100),Z5809,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3317,Z7628,Z3317,Z3317⟩⟩,⟨⟨Z758,Z4948,Z758,Z758⟩,⟨(R u1 Z1666 1),Z5470,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6751,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1051 93),Z5219,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1977,(R (R Z5653 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u63 Z2830 63),Z6943,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4282 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1217,Z5310,Z1217,Z1217⟩,⟨Z2185,Z5736,Z2185,Z2185⟩,⟨Z2965,Z7264,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z553 12),(R Z4567 u114 114),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u28 Z1401 28),(R Z5397 u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2401,(R Z5832 u109 109),Z2401,Z2401⟩,⟨Z3372,Z7824,Z3372,Z3372⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4989,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R Z1734 u36 36),Z5491,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2635,Z6789,Z2635,Z2635⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1093,(R (R (R Z5250 u36 36) u100 100) u109 109),Z1093,Z1093⟩,⟨(R u71 Z2018 71),(R (R Z5670 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2873 u127 127),Z6986,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z386,Z4358,Z386,Z386⟩,⟨(R u57 Z1251 57),Z5343,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2224,(R Z5763 u109 109),Z2224,Z2224⟩,⟨(R u57 Z3032 57),Z7316,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4643 u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u62 Z1513 62),Z5432,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5857 u114 114),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3446⟩,⟨⟨Z864,Z5014,Z864,Z864⟩,⟨Z1791,(R (R (R Z5592 u36 36) u100 100) u114 114),Z1791,Z1791⟩,⟨Z2661,Z6838,Z2661,Z2661⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R Z5045 u114 114),Z943,Z943⟩,⟨Z1920,Z5614,Z1920,Z1920⟩,⟨Z2735,Z6888,Z2735,Z2735⟩⟩,⟨⟨Z296,Z4063,Z296,Z296⟩,⟨(R u7 Z1137 7),Z5273,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,(R (R (R Z5694 u36 36) u100 100) u114 114),Z2076,Z2076⟩,⟨Z2917,Z7092,Z2917,Z2917⟩⟩,⟨⟨Z459,(R (R Z4475 u36 36) u100 100),Z459,Z459⟩,⟨Z1313,(R Z5365 u109 109),Z1313,Z1313⟩,⟨Z2254,(R Z5792 u109 109),Z2254,Z2254⟩,⟨(R u62 Z3190 62),Z7557,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z703 u94 94),Z4934,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1614,Z5455,Z1614,Z1614⟩,⟨(R Z2504 u128 128),Z6726,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3801,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1015 84),Z5205,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1955,Z5634,Z1955,Z1955⟩,⟨(R Z2770 u125 125),Z6913,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4223 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z5294,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),Z5721,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7200,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4500 u36 36) u100 100),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1386,Z5383,Z1386,Z1386⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5817 u109 109) u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3322,Z7682,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4954 u36 36) u100 100),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1694 65),(R Z5475 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u54 54),Z6756,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1060 93),Z5237,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1987 7),(R (R (R Z5657 u36 36) u100 100) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2837,Z6955,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z343 7),(R Z4292 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,Z5317,Z1222,Z1222⟩,⟨Z2189,Z5745,Z2189,Z2189⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7269,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u12 Z557 12),Z4583,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5401,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u63 Z2407 63),(R Z5839 u114 114),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3382,Z7842,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5496 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2645,Z6806,Z2645,Z2645⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5254 u36 36) u100 100),Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R (R Z5675 u36 36) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2877 u127 127),Z7016,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z404 1),Z4430,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1270 121),Z5347,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z5769,Z2233,Z2233⟩,⟨(R u121 Z3047 121),Z7440,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4679 u114 114),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u62 Z1519 62),(R Z5437 u114 114),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2463,Z5866,Z2463,Z2463⟩,Z3455⟩,⟨⟨(R Z885 u20 20),Z5018,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1808,(R (R Z5596 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2665,Z6865,Z2665,Z2665⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z952 84),Z5054,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,(R Z5619 u114 114),Z1924,Z1924⟩,⟨(R (R Z2744 u54 54) u61 61),Z6893,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4099 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5278,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u100 100),(R (R Z5699 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2926 u128 128),Z7149,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z476,(R (R Z4480 u36 36) u100 100),Z476,Z476⟩,⟨(R Z1339 u94 94),Z5369,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2269,Z5797,Z2269,Z2269⟩,⟨(R u126 Z3207 126),Z7601,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4940 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z5460,Z1640,Z1640⟩,⟨(R u57 Z2509 57),Z6735,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3808,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5211,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1965,(R Z5639 u114 114),Z1965,Z1965⟩,⟨(R u126 Z2807 126),Z6924,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4264,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1203 u20 20),(R Z5299 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2157 u46 46),(R (R Z5726 u109 109) u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2953 121),Z7219,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4506 u36 36) u100 100),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1390 u92 92),Z5387,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2321 u61 61),(R Z5821 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3331,Z7779,Z3331,Z3331⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4979 u36 36) u100 100),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1701 65),(R Z5481 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z6760,Z2619,Z2619⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5241 u114 114),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R (R Z5661 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2852,Z6965,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z363 71),Z4303,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),(R Z5321 u114 114),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2207,Z5754,Z2207,Z2207⟩,⟨Z3018,Z7278,Z3018,Z3018⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4622 u109 109),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u93 Z1485 93),(R Z5406 u114 114),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 Z2413 63),Z5844,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3388,Z7849,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4998 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u114 114),Z5503,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2651,Z6813,Z2651,Z2651⟩,Z3671⟩⟩,⟨⟨⟨Z247,Z3879,Z247,Z247⟩,⟨Z1114,Z5259,Z1114,Z1114⟩,⟨Z2044,(R (R (R Z5680 u36 36) u100 100) u109 109),Z2044,Z2044⟩,⟨Z2888,Z7026,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z421 65),(R Z4446 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R (R Z5352 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2237,(R Z5774 u114 114),Z2237,Z2237⟩,⟨(R u121 Z3060 121),Z7483,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4715,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u63 Z1563 63),Z5441,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6038,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3489⟩,⟨⟨(R u84 Z892 84),(R (R Z5030 u109 109) u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1816 u100 100),Z5601,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2671,Z6870,Z2671,Z2671⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37039 ok37039)
