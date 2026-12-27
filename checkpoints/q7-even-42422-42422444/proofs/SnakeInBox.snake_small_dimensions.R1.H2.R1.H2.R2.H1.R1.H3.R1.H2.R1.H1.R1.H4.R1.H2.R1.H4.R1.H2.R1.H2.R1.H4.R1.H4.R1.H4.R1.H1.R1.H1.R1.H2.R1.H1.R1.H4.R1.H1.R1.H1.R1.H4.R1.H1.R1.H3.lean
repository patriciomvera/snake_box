import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117654858416139) (lf 57349) (lf 57349)) (node (lf 1400999) (lf 8855401025763917086774) (lf 1400999) (lf 1400999)) (node (lf 1777879) (lf 16845881528) (lf 1777879) (lf 1777879)) (node (lf 210014640652382) (lf 8781587035567761784900) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2214731789) (lf 131951865233466) (lf 2214731789) (lf 2214731789)) (node (lf 32439015923739) (lf 8043735284817523802176) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018385) (lf 909828289194442764) (lf 53332690018385) (lf 53332690018385)) (lf 3375401)) (node (node (lf 14563844233) (lf 116553870164008) (lf 14563844233) (lf 14563844233)) (node (lf 14564253893) (lf 8486511197877514797142) (lf 14564253893) (lf 14564253893)) (node (lf 9076870067985174806694) (lf 909828290133966874) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163)) (node (node (lf 11611185315) (lf 7896071249239915102252) (lf 11611185315) (lf 11611185315)) (node (lf 6107619411) (lf 138001461182484) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 1044957170749915178) (lf 958547) (lf 958547)) (lf 116558702215175))) (node (node (node (lf 1597603) (lf 1117018059967332363) (lf 1597603) (lf 1597603)) (node (lf 12953460909) (lf 1080963973644107830) (lf 12953460909) (lf 12953460909)) (node (lf 12765570287955624935450) (lf 138004682752110) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3252619) (lf 1071984268622544976) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 116558702395476) (lf 14161191059) (lf 14161191059)) (node (lf 1441187618913386528) (lf 8486484164185122619456) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 141302345375905) (lf 936849887495585812) (lf 141302345375905) (lf 141302345375905)) (lf 3359035)) (node (node (lf 120407060603027) (lf 1116998268757737512) (lf 120407060603027) (lf 120407060603027)) (node (lf 15638077577) (lf 1008926170412744794) (lf 15638077577) (lf 15638077577)) (node (lf 13355938164705535475786) (lf 104465953980448) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3359083)) (node (node (lf 15503646887) (lf 9150548925446248644652) (lf 15503646887) (lf 15503646887)) (node (lf 46734814781461) (lf 1130500273828397082) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 1071961176730878000) (lf 1859795) (lf 1859795)) (lf 819749693805658123))) (node (node (node (lf 11074183301) (lf 131951865233448) (lf 11074183301) (lf 11074183301)) (node (lf 12416606357) (lf 1035944469373550650) (lf 12416606357) (lf 12416606357)) (node (lf 6510321749) (lf 828755799051681800) (lf 6510321749) (lf 6510321749)) (lf 3195149)) (node (node (lf 14295408787) (lf 1026943870812586080) (lf 14295408787) (lf 14295408787)) (node (lf 13356277955) (lf 9150666030031676768320) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 891813891356016662) (lf 15369789603) (lf 15369789603)) (lf 3260743)) (node (node (lf 990879889489035404) (lf 1080983764853276712) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14631395522) (lf 9150612004428334268512) (lf 14631395522) (lf 14631395522)) (node (lf 16175177957) (lf 828759099465662500) (lf 16175177957) (lf 16175177957)) (lf 3473779)) (node (node (lf 1417261) (lf 9150620983040286703660) (lf 1417261) (lf 1417261)) (node (lf 47834326425623) (lf 1130514567882424352) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 999906881764573252) (lf 7986798647) (lf 7986798647)) (lf 1008906378532012043))) (node (node (node (lf 352267) (lf 954863187030343734) (lf 352267) (lf 352267)) (node (lf 9076653869361651925158) (lf 1026943867054456890) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338127) (lf 8781325796003048243212) (lf 6510338127) (lf 6510338127)) (lf 3277079)) (node (node (lf 14429642899) (lf 864785690750451752) (lf 14429642899) (lf 14429642899)) (node (lf 125908377182403) (lf 9150593983432754987092) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 7305631313796454940698) (lf 1892455) (lf 1892455)) (lf 3473749)) (node (node (lf 123158188531868) (lf 7822239236948668891180) (lf 123158188531868) (lf 123158188531868)) (node (lf 7449747535) (lf 16845881461) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 999900283486847014) (lf 62129856716849) (lf 62129856716849)) (lf 3441021)) (node (node (lf 95119232770189) (lf 8043645207327418089526) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777753) (lf 1130514568553513002) (lf 1777753) (lf 1777753)) (node (lf 1153058410315055288) (lf 130857454469230) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 963875879145439243)))) (node (node (node (node (lf 548869) (lf 1035947767908483083) (lf 548869) (lf 548869)) (node (lf 1958055) (lf 981884781439172662) (lf 1958055) (lf 1958055)) (node (lf 16711885013) (lf 16846225592) (lf 16711885013) (lf 16711885013)) (node (lf 17249018097) (lf 8781560015069509140550) (lf 17249018097) (lf 17249018097))) (node (node (lf 5435957257) (lf 981890282352754752) (lf 5435957257) (lf 5435957257)) (node (lf 11584825526706189451290) (lf 954868681233039424) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12986944728738600517712) (lf 891817189219811340) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162411)) (node (node (lf 14564139169) (lf 125351036928040) (lf 14564139169) (lf 14564139169)) (node (lf 15638077639) (lf 8486529212276024311894) (lf 15638077639) (lf 15638077639)) (node (lf 136905372803303) (lf 936853186433122330) (lf 136905372803303) (lf 136905372803303)) (lf 3490145)) (node (node (lf 15369347237) (lf 8486367059599694495788) (lf 15369347237) (lf 15369347237)) (node (lf 14698586323) (lf 1130494776001740822) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 909828291610361904) (lf 974899) (lf 974899)) (lf 10469851147))) (node (node (node (lf 1409359877) (lf 131948912394251) (lf 1409359877) (lf 1409359877)) (node (lf 131954281685164) (lf 963875879145439290) (lf 131954281685164) (lf 131954281685164)) (node (lf 122610245066955) (lf 1130534361642156102) (lf 122610245066955) (lf 122610245066955)) (lf 3326211)) (node (node (lf 12013756563) (lf 1008923974744932438) (lf 12013756563) (lf 12013756563)) (node (lf 869299194036617376) (lf 8412724209487914467392) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9445746397716005126304) (lf 6272586621870053474326) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3506491)) (node (node (lf 119857237680274) (lf 1026937269984591912) (lf 119857237680274) (lf 119857237680274)) (node (lf 1044949476048404616) (lf 1026940568922259546) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13355938164155175485482) (lf 909831589071503392) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506539)) (node (node (lf 26940786663433) (lf 8855419034664868462636) (lf 26940786663433) (lf 26940786663433)) (node (lf 102762974726246480931749908) (lf 1130512368456482842) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 991349) (lf 1044953872617635888) (lf 991349) (lf 991349)) (lf 963864884028997643))) (node (node (node (lf 73735) (lf 864785696924631084) (lf 73735) (lf 73735)) (node (lf 12349489300) (lf 1008923970718318650) (lf 12349489300) (lf 12349489300)) (node (lf 14832853205) (lf 882806691161735176) (lf 14832853205) (lf 14832853205)) (lf 3244303)) (node (node (lf 14295408773) (lf 1117015863360159840) (lf 14295408773) (lf 14295408773)) (node (lf 13624729795) (lf 963886875604074580) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 936853186164686870) (lf 1876069) (lf 1876069)) (lf 3375437)) (node (node (lf 2080595991) (lf 1080987063388209192) (lf 2080595991) (lf 2080595991)) (node (lf 5033730061) (lf 1080987063388291168) (lf 5033730061) (lf 5033730061)) (node (lf 62129856929895) (lf 1044953871812329508) (lf 62129856929895) (lf 62129856929895)) (lf 3375481)) (node (node (lf 59926672416811) (lf 864791188308705334) (lf 59926672416811) (lf 59926672416811)) (node (lf 103367511432038939215151126) (lf 101166210785318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 127556637884486) (lf 16712130743) (lf 16712130743)) (lf 1116992771199516683))) (node (node (node (lf 95118293049477) (lf 1026920781068402742) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 1117015860944044090) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087583) (lf 6493947545257412608012) (lf 6376087583) (lf 6376087583)) (lf 3195163)) (node (node (lf 10805764245) (lf 1008900880973791272) (lf 10805764245) (lf 10805764245)) (node (lf 125908377182341) (lf 9150611997831264501844) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608643239) (lf 828755800259641370) (lf 128108608643239) (lf 128108608643239)) (lf 3178841)) (node (node (lf 3422904355) (lf 8855256905078282829868) (lf 3422904355) (lf 3422904355)) (node (lf 6375989319) (lf 138001058430984) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792527724592) (lf 1044949473899970598) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 3359103)) (node (node (lf 130304007577765) (lf 9150449851752004452406) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769429) (lf 101166881873968) (lf 66526963769429) (lf 66526963769429)) (node (lf 958525) (lf 127556637933638) (lf 958525) (lf 958525)) (lf 1035933474257109003)))) (node (node (node (node (lf 286739) (lf 1035951066443415563) (lf 286739) (lf 286739)) (node (lf 35737416605737) (lf 8486511180285328752694) (lf 35737416605737) (lf 35737416605737)) (node (lf 1843417) (lf 138001998397510) (lf 1843417) (lf 1843417)) (node (lf 17248952513) (lf 8781650087062056714310) (lf 17248952513) (lf 17248952513))) (node (node (lf 1204243) (lf 105563586117696) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 8265105220901695832128) (lf 4362575917) (lf 4362575917)) (node (lf 123710025212113) (lf 8781587004781436207116) (lf 123710025212113) (lf 123710025212113)) (lf 3375405)) (node (node (lf 972878685320429716) (lf 136347495383080) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15637995657) (lf 1035945569153761366) (lf 15637995657) (lf 15637995657)) (node (lf 16175145189) (lf 8781623041275036631066) (lf 16175145189) (lf 16175145189)) (lf 3424613)) (node (node (lf 1368103) (lf 7896161321232462676012) (lf 1368103) (lf 1368103)) (node (lf 14430134467) (lf 138001461198870) (lf 14430134467) (lf 14430134467)) (node (lf 13651122103079349665842) (lf 127555698294832) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 94560953106439))) (node (node (node (lf 4630618117) (lf 100066027552808) (lf 4630618117) (lf 4630618117)) (node (lf 3691405331) (lf 1035933474257109050) (lf 3691405331) (lf 3691405331)) (node (lf 9224371956933029675210) (lf 1130525566220091472) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3547567)) (node (node (lf 151734014066692) (lf 1080981568782991446) (lf 151734014066692) (lf 151734014066692)) (node (lf 1153027619828400288) (lf 8486529200181396406336) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6913040483) (lf 855771900197208086) (lf 6913040483) (lf 6913040483)) (lf 3408193)) (node (node (lf 86322065875085) (lf 1026938369496236072) (lf 86322065875085) (lf 86322065875085)) (node (lf 6107553867) (lf 8855473103149164445786) (lf 6107553867) (lf 6107553867)) (node (lf 893035) (lf 127556100816928) (lf 893035) (lf 893035)) (lf 3375473)) (node (node (lf 1333088032240467976) (lf 1008900881645305900) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 990910679573217428) (lf 138004279803930) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 991351) (lf 108864403341382) (lf 991351) (lf 991351)) (lf 1035922479140667403))) (node (node (node (lf 1122313) (lf 1008900885000749100) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 1080981565829988410) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 972878683709308936) (lf 14832803997) (lf 14832803997)) (lf 3178773)) (node (node (lf 14295474325) (lf 1117018062383415396) (lf 14295474325) (lf 14295474325)) (node (lf 15235375299) (lf 8412697198885266473044) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418382180388) (lf 8781532967083465801750) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3490125)) (node (node (lf 53330676293649) (lf 1117018059967332392) (lf 53330676293649) (lf 53330676293649)) (node (lf 6241689613) (lf 8855473108646722584676) (lf 6241689613) (lf 6241689613)) (node (lf 7449960551) (lf 828759099599880230) (lf 7449960551) (lf 7449960551)) (lf 3473785)) (node (node (lf 90673421238059478307651620) (lf 1008906378532044854) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311441649815) (lf 1130514568285077542) (lf 119311441649815) (lf 119311441649815)) (node (lf 1117028512710705334) (lf 127556906319946) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 119852807700491))) (node (node (node (lf 139275) (lf 105563585773626) (lf 139275) (lf 139275)) (node (lf 12953526455) (lf 1117018059967332410) (lf 12953526455) (lf 12953526455)) (node (lf 123160269373654) (lf 8781343810401557757964) (lf 123160269373654) (lf 123160269373654)) (lf 3211553)) (node (node (lf 10805764233) (lf 1080958476085461032) (lf 10805764233) (lf 10805764233)) (node (lf 12027736546106338197510) (lf 1080980466318524500) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127008828350631) (lf 7674611231267590848538) (lf 127008828350631) (lf 127008828350631)) (lf 3359067)) (node (node (lf 15235063971) (lf 981879282807029804) (lf 15235063971) (lf 15235063971)) (node (lf 6510223439) (lf 1130525561388253192) (lf 6510223439) (lf 6510223439)) (node (lf 9445818464107210014928) (lf 104465954062378) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3473791)) (node (node (lf 1062946280693907620) (lf 8486457137089800208438) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709622509781) (lf 1130511270421233712) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711431637323710524) (lf 972891881472720976) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 1116998268757737483)))) (node (node (node (node (lf 1335429) (lf 1117015860944044043) (lf 1335429) (lf 1335429)) (node (lf 62126769446953) (lf 1026920777712959542) (lf 62126769446953) (lf 62126769446953)) (node (lf 51133398278171) (lf 138003206357080) (lf 51133398278171) (lf 51133398278171)) (node (lf 3187075) (lf 1071984268219891786) (lf 3187075) (lf 3187075))) (node (node (lf 5570256915) (lf 981901277469032532) (lf 5570256915) (lf 5570256915)) (node (lf 35738221944865) (lf 8855401031261475225664) (lf 35738221944865) (lf 35738221944865)) (node (lf 141302345490641) (lf 8781325800401094754324) (lf 141302345490641) (lf 141302345490641)) (lf 3359031)) (node (node (lf 1269787) (lf 1008911876090232872) (lf 1269787) (lf 1269787)) (node (lf 15638143173) (lf 1117010363385987158) (lf 15638143173) (lf 15638143173)) (node (lf 61030211084331) (lf 7231916398394055458848) (lf 61030211084331) (lf 61030211084331)) (lf 3359079)) (node (node (lf 10847144904496058220550) (lf 9150539918246993887276) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8043744303020015894674) (lf 1130534358420930582) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023603) (lf 909831590145245232) (lf 2023603) (lf 2023603)) (lf 125351036780551))) (node (node (node (lf 11074084997) (lf 117658213859368) (lf 11074084997) (lf 11074084997)) (node (lf 1466515) (lf 963886874261880890) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 828752500516749320) (lf 1810525) (lf 1810525)) (lf 3227913)) (node (node (lf 1220755) (lf 1035947771532460122) (lf 1220755) (lf 1220755)) (node (lf 5570601027) (lf 1035933474525855808) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 828759098526138390) (lf 7181492323) (lf 7181492323)) (lf 3547567)) (node (node (lf 720662262378037388) (lf 1008926169741606952) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14631395522) (lf 9150666044325327929434) (lf 14631395522) (lf 14631395522)) (node (lf 7584194605) (lf 8781623044573571514400) (lf 7584194605) (lf 7584194605)) (lf 3482023)) (node (node (lf 58827831861283) (lf 8855464070661142249516) (lf 58827831861283) (lf 58827831861283)) (node (lf 1761367) (lf 1130500274231050272) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 122058542874718) (lf 974951) (lf 974951)) (lf 100059450884107))) (node (node (node (lf 1188972292932182022) (lf 1080958479038808108) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 11437512780695877238806) (lf 1035947767908483130) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338139) (lf 7969903241739952013320) (lf 6510338139) (lf 6510338139)) (lf 3326229)) (node (node (lf 10256632915856606773254) (lf 131951865233514) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6778691653) (lf 8412724220483030745172) (lf 6778691653) (lf 6778691653)) (node (lf 1062977070778040484) (lf 8781623039076013375510) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3342675)) (node (node (lf 12953329821) (lf 136347495776296) (lf 12953329821) (lf 12953329821)) (node (lf 12249124504285802430476) (lf 9150666049822886068324) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16175194343) (lf 891813892429758502) (lf 16175194343) (lf 16175194343)) (lf 3219847)) (node (node (lf 90673421238059478307602444) (lf 1080963973643714614) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9076798002144061571222) (lf 1071947978631921702) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693419988264583256) (lf 999917876880851032) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 131948912001035))) (node (node (node (lf 253963) (lf 123155772080186) (lf 253963) (lf 253963)) (node (lf 16711688377) (lf 131948912394298) (lf 16711688377) (lf 16711688377)) (node (lf 14967062742) (lf 828755799320117260) (lf 14967062742) (lf 14967062742)) (lf 3162407)) (node (node (lf 14563860617) (lf 100062672109608) (lf 14563860617) (lf 14563860617)) (node (lf 15503909063) (lf 8486484176279750525014) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266394278) (lf 8781415875692177211418) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490139)) (node (node (lf 15235113123) (lf 94565114003500) (lf 15235113123) (lf 15235113123)) (node (lf 16107962577) (lf 138001461116940) (lf 16107962577) (lf 16107962577)) (node (lf 9445818464106941382832) (lf 972881984525893674) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 94568469331979)) (node (node (lf 1450155) (lf 8265105215404137693238) (lf 1450155) (lf 1450155)) (node (lf 15101272279) (lf 1130525564072607792) (lf 15101272279) (lf 15101272279)) (node (lf 2105581) (lf 127557845893208) (lf 2105581) (lf 2105581)) (lf 116555346771979))))) (node (node (node (node (node (lf 90117) (lf 1080981565829988363) (lf 90117) (lf 90117)) (node (lf 1564843) (lf 9150548930943806783542) (lf 1564843) (lf 1564843)) (node (lf 16711885015) (lf 138001998348358) (lf 16711885015) (lf 16711885015)) (node (lf 25636552814) (lf 8781623064364780814404) (lf 25636552814) (lf 25636552814))) (node (node (lf 3288473613) (lf 136349911810106) (lf 3288473613) (lf 3288473613)) (node (lf 1414163272303001642) (lf 8265096213702441074752) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 53332690018337) (lf 936849886958714892) (lf 53332690018337) (lf 53332690018337)) (lf 3424553)) (node (node (lf 14564139157) (lf 117653516009512) (lf 14564139157) (lf 14564139157)) (node (lf 15637995717) (lf 1008923971389489238) (lf 15637995717) (lf 15637995717)) (node (lf 132506789404901) (lf 936849887898239002) (lf 132506789404901) (lf 132506789404901)) (lf 3342687)) (node (node (lf 125905692565667) (lf 8043645201829859950636) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839151123) (lf 909808496441638932) (lf 5839151123) (lf 5839151123)) (node (lf 958515) (lf 104465954111536) (lf 958515) (lf 958515)) (lf 116558702215179))) (node (node (node (lf 106663500726404) (lf 126450951569419) (lf 106663500726404) (lf 106663500726404)) (node (lf 16174686381) (lf 1116992771199942710) (lf 16174686381) (lf 16174686381)) (node (lf 12765561280206010400794) (lf 1130514570432561222) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260675) (lf 8781650096957661364312) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 1080980469271363668) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389089) (lf 981890278997311552) (lf 106115691389089) (lf 106115691389089)) (node (lf 9445746397716005191888) (lf 909831588266197012) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3391803)) (node (node (lf 10470252690) (lf 963886874261880872) (lf 10470252690) (lf 10470252690)) (node (lf 15638143113) (lf 8855446081551400173658) (lf 15638143113) (lf 15638143113)) (node (lf 13355938164705535475754) (lf 936849888300892192) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3391851)) (node (node (lf 126456052375714) (lf 8412697176895033917484) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933972254741) (lf 138001058578458) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 8191246178216592326704) (lf 1859763) (lf 1859763)) (lf 94561892663307))) (node (node (node (lf 13221666949) (lf 136349911810088) (lf 13221666949) (lf 13221666949)) (node (lf 12013838485) (lf 116555346772026) (lf 12013838485) (lf 12013838485)) (node (lf 794717) (lf 828759097586614280) (lf 794717) (lf 794717)) (lf 3244301)) (node (node (lf 1286293) (lf 1035951070067343456) (lf 1286293) (lf 1286293)) (node (lf 13624713411) (lf 8265105231896812109908) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 936849887629803542) (lf 15504007363) (lf 15504007363)) (lf 3293511)) (node (node (lf 2214846491) (lf 1117012562409111592) (lf 2214846491) (lf 2214846491)) (node (lf 5436432453) (lf 1035951066711900256) (lf 5436432453) (lf 5436432453)) (node (lf 16175177901) (lf 855780697229885476) (lf 16175177901) (lf 16175177901)) (lf 3506547)) (node (node (lf 26941055131685) (lf 1080958476085968940) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 138001461313572) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 127556503666756) (lf 7986667575) (lf 7986667575)) (lf 1026920777309929483))) (node (node (node (lf 614411) (lf 963870386285101110) (lf 614411) (lf 614411)) (node (lf 9076653869361651925142) (lf 1035951066443415610) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338079) (lf 6051225687487578062860) (lf 6510338079) (lf 6510338079)) (lf 3293463)) (node (node (lf 14429905047) (lf 954857684640038952) (lf 14429905047) (lf 14429905047)) (node (lf 15369674949) (lf 8486529211176512684116) (lf 15369674949) (lf 15369674949)) (node (lf 61029808136231) (lf 8191075029336124031002) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 1335331) (lf 8043600165833586163756) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 1130491476527284232) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792662171728) (lf 127555698212902) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3473789)) (node (node (lf 130303739125925) (lf 8265006136212335362102) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332287348821) (lf 1130517867088445482) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531562716496056) (lf 936856487383924804) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 981890277923356683)))) (node (node (node (node (lf 155659) (lf 119853881704459) (lf 155659) (lf 155659)) (node (lf 1958079) (lf 8855419040162426601526) (lf 1958079) (lf 1958079)) (node (lf 1777877) (lf 130854232694894) (lf 1777877) (lf 1777877)) (node (lf 17249018081) (lf 8191291226307494019142) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288604689) (lf 1008911880117026880) (lf 3288604689) (lf 3288604689)) (node (lf 1414162721943142426) (lf 8855392024062220468288) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12986944728738600517664) (lf 909831587729326092) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3195179)) (node (node (lf 14564139145) (lf 126450682773544) (lf 14564139145) (lf 14564139145)) (node (lf 14027382921) (lf 1026938369899003990) (lf 14027382921) (lf 14027382921)) (node (lf 16175145191) (lf 8191246166121964421146) (lf 16175145191) (lf 16175145191)) (lf 3514795)) (node (node (lf 125905692565637) (lf 864785693569187884) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295916739) (lf 1130496975025029142) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 936849889374634032) (lf 811091) (lf 811091)) (lf 131951865233419))) (node (node (node (lf 2483101701) (lf 136347495776267) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 981890277923356730) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 1130517869235929162) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 14161240211) (lf 1026938373254447190) (lf 14161240211) (lf 14161240211)) (node (lf 1153027620231119024) (lf 1008911876761583680) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9445746397715736690848) (lf 855768601662275606) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3522875)) (node (node (lf 14631002258) (lf 1080980466318344232) (lf 14631002258) (lf 14631002258)) (node (lf 1044953874094915720) (lf 8855464095949909688410) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1941613) (lf 936853186835775520) (lf 1941613) (lf 1941613)) (lf 3539307)) (node (node (lf 26940786647049) (lf 9150566939844758159404) (lf 26940786647049) (lf 26940786647049)) (node (lf 102762974726248130400518164) (lf 1130514567479771162) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958565) (lf 8781623053369664536624) (lf 958565) (lf 958565)) (lf 981879282806915083))) (node (node (node (lf 188423) (lf 954857689472204844) (lf 188423) (lf 188423)) (node (lf 101167016476820) (lf 1026938369496236090) (lf 101167016476820) (lf 101167016476820)) (node (lf 14832853149) (lf 891813890416492552) (lf 14832853149) (lf 14832853149)) (lf 3260687)) (node (node (lf 1745045) (lf 1035953269090599012) (lf 1745045) (lf 1745045)) (node (lf 14161600707) (lf 8855401042256591503444) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418382426180) (lf 972881983183716374) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391821)) (node (node (lf 6375596059) (lf 1117015860944044072) (lf 6375596059) (lf 6375596059)) (node (lf 7315529797) (lf 1117015860944126048) (lf 7315529797) (lf 7315529797)) (node (lf 7584211051) (lf 1071984265669754916) (lf 7584211051) (lf 7584211051)) (lf 3408249)) (node (node (lf 33538124898341) (lf 954863182198292534) (lf 33538124898341) (lf 33538124898341)) (node (lf 103367511432038389123694614) (lf 138001058676774) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 1071965575314260038) (lf 16577781975) (lf 16577781975)) (lf 105557411708939))) (node (node (node (lf 94568470126724) (lf 1035927980323160118) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953526455) (lf 1035953265466703930) (lf 12953526455) (lf 12953526455)) (node (lf 6376054815) (lf 855768600991186956) (lf 6376054815) (lf 6376054815)) (lf 3244315)) (node (node (lf 10134659209) (lf 1026915279751708712) (lf 10134659209) (lf 10134659209)) (node (lf 1026937276495052932) (lf 1035944469642133588) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777095) (lf 7231889373497756303386) (lf 131407277777095) (lf 131407277777095)) (lf 3227993)) (node (node (lf 11208532131) (lf 9150404810258172526636) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 138001461084168) (lf 7449731143) (lf 7449731143)) (node (lf 132507192074449) (lf 1044953871946547238) (lf 132507192074449) (lf 132507192074449)) (lf 3383707)) (node (node (lf 130304007577741) (lf 8043735279319965663286) (lf 130304007577741) (lf 130304007577741)) (node (lf 1549291054346977364) (lf 138001058758704) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 893021) (lf 1071965575716913222) (lf 893021) (lf 893021)) (lf 105560230330375)))) (node (node (node (node (lf 548883) (lf 123152416636939) (lf 548883) (lf 548883)) (node (lf 62125695672361) (lf 1008906379203444790) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711950553) (lf 111063426048074) (lf 16711950553) (lf 16711950553)) (node (lf 17248821441) (lf 8781587038866296668234) (lf 17248821441) (lf 17248821441))) (node (node (lf 1543675923) (lf 1080969474155085888) (lf 1543675923) (lf 1543675923)) (node (lf 12953575607) (lf 8412679173491640680512) (lf 12953575607) (lf 12953575607)) (node (lf 123710025212065) (lf 8781623033578455236620) (lf 123710025212065) (lf 123710025212065)) (lf 3391789)) (node (node (lf 972878684649324680) (lf 954868679756480552) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14564335813) (lf 8855473100950141190230) (lf 14564335813) (lf 14564335813)) (node (lf 16712016101) (lf 828753601639006240) (lf 16712016101) (lf 16712016101)) (lf 3457381)) (node (node (lf 30239321546787) (lf 8265096202707324796972) (lf 30239321546787) (lf 30239321546787)) (node (lf 14430134419) (lf 909809595953266710) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 1071957878195994672) (lf 2056439) (lf 2056439)) (lf 94560953106443))) (node (node (node (lf 4630683653) (lf 10469457960) (lf 4630683653) (lf 4630683653)) (node (lf 3959840787) (lf 105560230330426) (lf 3959840787) (lf 3959840787)) (node (lf 9224371956933029675162) (lf 1130534362313244752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3383707)) (node (node (lf 1243039678052057092) (lf 1117010365802020950) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1597507) (lf 1026926275271098432) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 828753600967917590) (lf 7181475939) (lf 7181475939)) (lf 3440961)) (node (node (lf 121506572230797) (lf 1035945568885194792) (lf 121506572230797) (lf 121506572230797)) (node (lf 7181393995) (lf 9150621008329054142554) (lf 7181393995) (lf 7181393995)) (node (lf 7315742765) (lf 7674728328156437577760) (lf 7315742765) (lf 7315742765)) (lf 3408241)) (node (node (lf 1333091880732491784) (lf 8855446056262632734764) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 972894631594852500) (lf 1130534358689366042) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147495) (lf 111063426596938) (lf 8121147495) (lf 8121147495)) (lf 94565113888779))) (node (node (node (lf 9740061023700435124228) (lf 1026915283510263852) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 30239992635415) (lf 1117010363385823290) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008927827197329564) (lf 999900281473581064) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3195157)) (node (node (lf 14295408773) (lf 126454307045478) (lf 14295408773) (lf 14295408773)) (node (lf 8338874188302428700867) (lf 981901274113589332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 8781541974282720559126) (lf 128108474179749) (lf 128108474179749)) (lf 3178833)) (node (node (lf 1297071879269629968) (lf 1080990361923141672) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12249124504285802479684) (lf 9150621013826612281444) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7449960527) (lf 1044931881713664038) (lf 7449960527) (lf 7449960527)) (lf 3506553)) (node (node (lf 90673421184014633310388236) (lf 1026920777309962294) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122609976533143) (lf 1130517866820010022) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 972891881070067792) (lf 2039929) (lf 2039929)) (lf 125351036928011))) (node (node (node (lf 253969) (lf 116558702215226) (lf 253969) (lf 253969)) (node (lf 136902151184567) (lf 126450951569466) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160269373654) (lf 8781370831999322030092) (lf 123160269373654) (lf 123160269373654)) (lf 3244321)) (node (node (lf 12416458903) (lf 1116987273641295912) (lf 12416458903) (lf 12416458903)) (node (lf 12027736550504854511622) (lf 1117009263874359380) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407143297191) (lf 7969759136447480545306) (lf 131407143297191) (lf 131407143297191)) (lf 3391835)) (node (node (lf 12013854883) (lf 1008900880973905964) (lf 12013854883) (lf 12013854883)) (node (lf 7584096337) (lf 1130494775330652172) (lf 7584096337) (lf 7584096337)) (node (lf 9445818464107210014896) (lf 936849888971980842) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3506559)) (node (node (lf 1062946280693907596) (lf 954863183674900534) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564384981) (lf 1130512369932877872) (lf 14564384981) (lf 14564384981)) (node (lf 2105595) (lf 999913479236993104) (lf 2105595) (lf 2105595)) (lf 981901273039798283)))) (node (node (node (node (lf 1597573) (lf 1035953265466703883) (lf 1597573) (lf 1597573)) (node (lf 11215908654132547092496) (lf 8855464076158700388406) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 52232909840411) (lf 122058542325854) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 1044953874765119568) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 1008922875233304660) (lf 10134659219) (lf 10134659219)) (node (lf 175926223011888) (lf 9150548936441364922432) (lf 175926223011888) (lf 175926223011888)) (node (lf 123710025113761) (lf 828753600833699860) (lf 123710025113761) (lf 123710025113761)) (lf 3408183)) (node (node (lf 50031738740763) (lf 1026926274868150312) (lf 50031738740763) (lf 50031738740763)) (node (lf 14564237449) (lf 9150666042126304673878) (lf 14564237449) (lf 14564237449)) (node (lf 59930564976683) (lf 7305703374689027883040) (lf 59930564976683) (lf 59930564976683)) (lf 3408231)) (node (node (lf 10847144912192706764806) (lf 8265105209906579554348) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1744981) (lf 1130491477735243802) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 936853187909517360) (lf 2056419) (lf 2056419)) (lf 7113867271))) (node (node (node (lf 10000375941) (lf 119857237147688) (lf 10000375941) (lf 10000375941)) (node (lf 12282388643) (lf 981901273039798330) (lf 12282388643) (lf 12282388643)) (node (lf 6510321755) (lf 1044925282630533128) (lf 6510321755) (lf 6510321755)) (lf 3260681)) (node (node (lf 14295408787) (lf 119857237278810) (lf 14295408787) (lf 14295408787)) (node (lf 5033746499) (lf 9150620994035402981440) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 855780696290361366) (lf 6913024035) (lf 6913024035)) (lf 3162439)) (node (node (lf 990879889489084564) (lf 1026940568519524392) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663170) (lf 8486529217773582450784) (lf 1663170) (lf 1663170)) (node (lf 893029) (lf 8781650066171335786528) (lf 893029) (lf 893029)) (lf 3359091)) (node (node (lf 10994520700901422022666) (lf 9150611975841031946284) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 52232775721031) (lf 138001461280800) (lf 52232775721031) (lf 52232775721031)) (node (lf 974935) (lf 15570813112) (lf 974935) (lf 974935)) (lf 864791188308672523))) (node (node (node (lf 1122437) (lf 1116987276057837612) (lf 1122437) (lf 1122437)) (node (lf 105015777091735) (lf 119853881704506) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690001999) (lf 1044953869933281288) (lf 53332690001999) (lf 53332690001999)) (lf 3162391)) (node (node (lf 10256777031044682629126) (lf 136349911810154) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5704818693) (lf 8486511196778003169364) (lf 5704818693) (lf 5704818693)) (node (lf 1044961022799544484) (lf 8781650060673777647638) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3375445)) (node (node (lf 15100813469) (lf 1117024657037197352) (lf 15100813469) (lf 15100813469)) (node (lf 5436465227) (lf 1117019159479009382) (lf 5436465227) (lf 5436465227)) (node (lf 16108085478) (lf 909828290939273254) (lf 16108085478) (lf 16108085478)) (lf 3375485)) (node (node (lf 97318390292645) (lf 1116992771199549494) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076770979996205891734) (lf 1130500274902138922) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 206716307144792) (lf 127557845844056) (lf 206716307144792) (lf 206716307144792)) (lf 136347495383051))) (node (node (node (lf 647199) (lf 125354795368506) (lf 647199) (lf 647199)) (node (lf 2039993) (lf 136347495776314) (lf 2039993) (lf 2039993)) (node (lf 1843297) (lf 855777397084340236) (lf 1843297) (lf 1843297)) (lf 3211559)) (node (node (lf 10805747849) (lf 1080963973643681832) (lf 10805747849) (lf 10805747849)) (node (lf 127008023044291) (lf 981902373625217110) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 7305703371390492999706) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539291)) (node (node (lf 1351717) (lf 1080958476085575724) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 1130514566540247052) (lf 1728595) (lf 1728595)) (node (lf 9445818463007429755056) (lf 7969885246033140170794) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 100066027552779)) (node (node (lf 1450151) (lf 8412679167994082541622) (lf 1450151) (lf 1450151)) (node (lf 136904298930391) (lf 138004279984176) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105565) (lf 1071975471321563224) (lf 2105565) (lf 2105565)) (lf 1117009263874179083))))) (node (node (node (node (node (lf 155653) (lf 1117010363385823243) (lf 155653) (lf 155653)) (node (lf 1958059) (lf 8265123229802647207990) (lf 1958059) (lf 1958059)) (node (lf 15101272277) (lf 138002266783818) (lf 15101272277) (lf 15101272277)) (node (lf 25636552798) (lf 7969903275824812474438) (lf 25636552798) (lf 25636552798))) (node (node (lf 2214731785) (lf 954868684588482624) (lf 2214731785) (lf 2214731785)) (node (lf 1414163272303001626) (lf 8412670166292385923136) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 53332689952801) (lf 999900281742016524) (lf 53332689952801) (lf 53332689952801)) (lf 3457321)) (node (node (lf 12416458889) (lf 119852807700520) (lf 12416458889) (lf 12416458889)) (node (lf 13356277897) (lf 8855446079352376918102) (lf 13356277897) (lf 13356277897)) (node (lf 136904835916005) (lf 1071957876719599642) (lf 136904835916005) (lf 136904835916005)) (lf 3408225)) (node (node (lf 15369281699) (lf 8265006130714777223212) (lf 15369281699) (lf 15369281699)) (node (lf 102157552558725185994768402) (lf 1130488178931875862) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974947) (lf 882806693846089776) (lf 974947) (lf 974947)) (lf 125354795368459))) (node (node (node (lf 1089541) (lf 1080990361923141643) (lf 1089541) (lf 1089541)) (node (lf 16174817457) (lf 9150666024534118629430) (lf 16174817457) (lf 16174817457)) (node (lf 12765570287405265141786) (lf 1130517868967493702) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3285391) (lf 1071984269562069086) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 1117009266290393172) (lf 12013723795) (lf 12013723795)) (node (lf 106115288670369) (lf 8855419045659984740416) (lf 106115288670369) (lf 106115288670369)) (node (lf 8302034753247350751392) (lf 936853186030469140) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3440955)) (node (node (lf 119857237680274) (lf 981901273039798312) (lf 119857237680274) (lf 119857237680274)) (node (lf 1044953874766020804) (lf 9150593986731289870426) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 13355938164705535279146) (lf 127555698163744) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3441003)) (node (node (lf 26940786663461) (lf 8486484153190006341676) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762974726248130400632900) (lf 138001461231642) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1728691) (lf 8781541988576371720240) (lf 1728691) (lf 1728691)) (lf 864785690750451723))) (node (node (node (lf 13221798021) (lf 819749700650844204) (lf 13221798021) (lf 13221798021)) (node (lf 12416491669) (lf 1080980466318344250) (lf 12416491669) (lf 12416491669)) (node (lf 761941) (lf 1044931879700398088) (lf 761941) (lf 761941)) (lf 3162383)) (node (node (lf 14295474325) (lf 123155772162144) (lf 14295474325) (lf 14295474325)) (node (lf 14161584323) (lf 8412679184486756958292) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 972878684648833046) (lf 15504007331) (lf 15504007331)) (lf 3342663)) (node (node (lf 2214846487) (lf 1026943867054456872) (lf 2214846487) (lf 2214846487)) (node (lf 6241787979) (lf 8855473106447699329120) (lf 6241787979) (lf 6241787979)) (node (lf 15906676909) (lf 1044931881579446308) (lf 15906676909) (lf 15906676909)) (lf 3539315)) (node (node (lf 33538393350187) (lf 1116987273641803820) (lf 33538393350187) (lf 33538393350187)) (node (lf 65427317907479) (lf 1130496976098770982) (lf 65427317907479) (lf 65427317907479)) (node (lf 16712130791) (lf 1071964475802632260) (lf 16712130791) (lf 16712130791)) (lf 100062672109579))) (node (node (node (lf 1155085) (lf 981884784794615862) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 123152416636986) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087639) (lf 6125012663782550487052) (lf 6376087639) (lf 6376087639)) (lf 3326231)) (node (node (lf 118209782145171) (lf 963864884028997672) (lf 118209782145171) (lf 118209782145171)) (node (lf 14295801989) (lf 1026937270387376212) (lf 14295801989) (lf 14295801989)) (node (lf 13208400242012121219110) (lf 8781370839695903424538) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359063)) (node (node (lf 2885984291) (lf 8264961094718503436332) (lf 2885984291) (lf 2885984291)) (node (lf 6375989323) (lf 1130494775062216712) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662171696) (lf 1071957877524906022) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3506557)) (node (node (lf 130303739125901) (lf 8412580088802280210486) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426882133) (lf 1130525563669954602) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058409375531192) (lf 972886383914582086) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 1008911876090232843)))) (node (node (node (node (lf 286731) (lf 1080983764853276683) (lf 286731) (lf 286731)) (node (lf 1071961176731369638) (lf 9150566945342316298294) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 16711885013) (lf 138004682702958) (lf 16711885013) (lf 16711885013)) (node (lf 17249018049) (lf 1044949476047454278) (lf 17249018049) (lf 17249018049))) (node (node (lf 5436088337) (lf 1026926278626541632) (lf 5436088337) (lf 5436088337)) (node (lf 4362575931) (lf 9150539929242110165056) (lf 4362575931) (lf 4362575931)) (node (lf 12986944727638820388896) (lf 1071961174314958860) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3244331)) (node (node (lf 828750302433935496) (lf 7114014760) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15638143175) (lf 8855464093750886432854) (lf 15638143175) (lf 15638143175)) (node (lf 16712016103) (lf 8781541976481743814682) (lf 16712016103) (lf 16712016103)) (lf 3375461)) (node (node (lf 15369281669) (lf 8855301941074556616748) (lf 15369281669) (lf 15369281669)) (node (lf 14295916691) (lf 1130500273559961622) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 972878686393663536) (lf 811059) (lf 811059)) (lf 136349911810055))) (node (node (node (lf 4630585349) (lf 1117024657037197323) (lf 4630585349) (lf 4630585349)) (node (lf 3959873587) (lf 1008911876090232890) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 1130525565817438282) (lf 122610245001371) (lf 122610245001371)) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 1035945572509204566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1153027620231119008) (lf 8855446067257749012544) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746396616225063072) (lf 7674539171474529533974) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3350935)) (node (node (lf 88521223397525) (lf 1117009263874179112) (lf 88521223397525) (lf 88521223397525)) (node (lf 1044953874766020744) (lf 9150612001129799385178) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7584194667) (lf 972881983854805024) (lf 7584194667) (lf 7584194667)) (lf 3285391)) (node (node (lf 10920688686960707141640) (lf 8412724198492798189612) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 121510330671253) (lf 1130517866014703642) (lf 121510330671253) (lf 121510330671253)) (node (lf 958549) (lf 1071984266475061296) (lf 958549) (lf 958549)) (lf 1008900880973791243))) (node (node (node (lf 319495) (lf 963864888726962220) (lf 319495) (lf 319495)) (node (lf 11946721428) (lf 1035945568885194810) (lf 11946721428) (lf 11946721428)) (node (lf 15101305045) (lf 909828288926007304) (lf 15101305045) (lf 15101305045)) (lf 3293455)) (node (node (lf 10537312389) (lf 125354795417700) (lf 10537312389) (lf 10537312389)) (node (lf 15235342531) (lf 9150548947436481200212) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426148) (lf 127556100734998) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3440973)) (node (node (lf 6375596055) (lf 1035953265466703912) (lf 6375596055) (lf 6375596055)) (node (lf 5436383245) (lf 9150666047623862812768) (lf 5436383245) (lf 5436383245)) (node (lf 7584211047) (lf 828755801064947750) (lf 7584211047) (lf 7584211047)) (lf 3424633)) (node (node (lf 33538393350181) (lf 963870381587251254) (lf 33538393350181) (lf 33538393350181)) (node (lf 122610110881991) (lf 138001461329958) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 936859785516154954) (lf 16577781943) (lf 16577781943)) (lf 116553870163979))) (node (node (node (lf 10470137988) (lf 100066027978806) (lf 10470137988) (lf 10470137988)) (node (lf 1515703) (lf 125351439925306) (lf 1515703) (lf 1515703)) (node (lf 105784551419033653416149022) (lf 7231817308207136849932) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277083)) (node (node (lf 12416376981) (lf 1035922479140667432) (lf 12416376981) (lf 12416376981)) (node (lf 1630279) (lf 8855473099850629562452) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 7305676349792728727578) (lf 131407277777063) (lf 131407277777063)) (lf 3277145)) (node (node (lf 11476967587) (lf 954857684640153644) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 1130512367248523272) (lf 7449862223) (lf 7449862223)) (node (lf 141303419314353) (lf 1071984265803972646) (lf 141303419314353) (lf 141303419314353)) (lf 3408255)) (node (node (lf 130303739076749) (lf 8265096208204882935862) (lf 130303739076749) (lf 130303739076749)) (node (lf 1549304248486510676) (lf 104465416757296) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 892989) (lf 972888582937837642) (lf 892989) (lf 892989)) (lf 105560230330379)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080987063388209163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62126769446957) (lf 8855446061760190873654) (lf 62126769446957) (lf 62126769446957)) (node (lf 2040025) (lf 138002266832970) (lf 2040025) (lf 2040025)) (node (lf 1157561459784024256) (lf 1044953874362466378) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1812111379) (lf 1116998271174115392) (lf 1812111379) (lf 1812111379)) (node (lf 12886466742) (lf 8486466149786613104704) (lf 12886466742) (lf 12886466742)) (node (lf 123710025179345) (lf 1071984264059142156) (lf 123710025179345) (lf 123710025179345)) (lf 3457325)) (node (node (lf 972878685320429704) (lf 963875879145439272) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 15638077637) (lf 9150621006130030886998) (lf 15638077637) (lf 15638077637)) (node (lf 16712081641) (lf 828759099197227040) (lf 16712081641) (lf 16712081641)) (lf 3506533)) (node (node (lf 56628540153895) (lf 8486457131592242069548) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698569923) (lf 1130514567211335702) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 882809992380973104) (lf 2023651) (lf 2023651)) (lf 3892641803))) (node (node (node (lf 4630814725) (lf 105563585773608) (lf 4630814725) (lf 4630814725)) (node (lf 1499315) (lf 1080969471201902650) (lf 1499315) (lf 1499315)) (node (lf 9224362949183415074970) (lf 138004280311896) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178761)) (node (node (lf 1243039678052057092) (lf 1008926173768187994) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4765294659) (lf 8855464081656258527296) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 7674611229068567592982) (lf 6778806339) (lf 6778806339)) (lf 3473729)) (node (node (lf 88521223348365) (lf 1080981565829988392) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233317385788735498) (lf 1080983764853407834) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194661) (lf 8781532972581023940640) (lf 7584194661) (lf 7584194661)) (lf 3441009)) (node (node (lf 1400875) (lf 9150593961442522431532) (lf 1400875) (lf 1400875)) (node (lf 990909030104334484) (lf 1130494776672829472) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147479) (lf 114361961480272) (lf 8121147479) (lf 8121147479)) (lf 1080958476085461003))) (node (node (node (lf 1188959098322862084) (lf 1035922482765021228) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1396180759362289702) (lf 1008926169741606970) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1826911) (lf 127555697967112) (lf 1826911) (lf 1826911)) (lf 3227925)) (node (node (lf 1237015) (lf 1080990364876013670) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 8855419056655101018196) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 8191291199919214952470) (lf 130307497435301) (lf 130307497435301)) (lf 3244369)) (node (node (lf 1297089471455674384) (lf 1117019159478976552) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12249124504285802479628) (lf 1080989262411546724) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7449927759) (lf 104465954029606) (lf 7449927759) (lf 7449927759)) (lf 3539321)) (node (node (lf 90673421238059478307651596) (lf 1035927976698921014) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9076798002144061571270) (lf 1130525563401519142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693419988264583256) (lf 127557308973136) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 126450682773515))) (node (node (node (lf 647185) (lf 117658213859386) (lf 647185) (lf 647185)) (node (lf 16711622839) (lf 1080990361923141690) (lf 16711622839) (lf 16711622839)) (node (lf 15034212570) (lf 828753600296828940) (lf 15034212570) (lf 15034212570)) (lf 3277089)) (node (node (lf 14563942551) (lf 981884780365135912) (lf 14563942551) (lf 14563942551)) (node (lf 14430036163) (lf 9150666041026793046100) (lf 14430036163) (lf 14430036163)) (node (lf 135805189808295) (lf 8191120065332397817882) (lf 135805189808295) (lf 135805189808295)) (lf 3440987)) (node (node (lf 15235080355) (lf 1026915279751823404) (lf 15235080355) (lf 15235080355)) (node (lf 12396716473473078771728) (lf 1130496974353940492) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8892402629997261095088) (lf 127555698245674) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3539327)) (node (node (lf 1062944631225090188) (lf 9150539923744552026166) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136903762043093) (lf 1130514568956166192) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056429) (lf 127557309022288) (lf 2056429) (lf 2056429)) (lf 1026937269984591883)))) (node (node (node (node (lf 1335443) (lf 125351439925259) (lf 1335443) (lf 1335443)) (node (lf 11216124826914660876304) (lf 9150611981338590085174) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12765570287955625001034) (lf 138003609010270) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3219847) (lf 1044957173300052048) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 1026937273742819412) (lf 10403094675) (lf 10403094675)) (node (lf 175926223011872) (lf 8265123235300205346880) (lf 175926223011872) (lf 175926223011872)) (node (lf 123709890896033) (lf 855780696156143636) (lf 123709890896033) (lf 123709890896033)) (lf 3424567)) (node (node (lf 10404368998033136959498) (lf 105560230330408) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15637979273) (lf 8412724223781565628506) (lf 15637979273) (lf 15637979273)) (node (lf 61030076801067) (lf 7969786161343779700768) (lf 61030076801067) (lf 61030076801067)) (lf 3424615)) (node (node (lf 10847144912192639614982) (lf 8486466138791496826924) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933972369477) (lf 1130494776270176282) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056403) (lf 972881984928546864) (lf 2056403) (lf 2056403)) (lf 7113867275))) (node (node (node (lf 11074117765) (lf 123155772080168) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 1008922871206674490) (lf 12282388627) (lf 12282388627)) (node (lf 6241869909) (lf 828753600028393480) (lf 6241869909) (lf 6241869909)) (lf 3293449)) (node (node (lf 10537312403) (lf 1080983767806247002) (lf 10537312403) (lf 10537312403)) (node (lf 5570617411) (lf 1080969471202246720) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 8191147084731138834454) (lf 15504023779) (lf 15504023779)) (lf 3211591)) (node (node (lf 990879889489084556) (lf 1035947767908483112) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1786059) (lf 1026943867457142880) (lf 1786059) (lf 1786059)) (node (lf 7315693613) (lf 828753601907441700) (lf 7315693613) (lf 7315693613)) (lf 3391859)) (node (node (lf 10994736873683535806474) (lf 1035922479409578028) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 52232775720983) (lf 1130512368859136032) (lf 52232775720983) (lf 52232775720983)) (node (lf 974903) (lf 130854635896942) (lf 974903) (lf 974903)) (lf 963870381587218443))) (node (node (node (lf 106507) (lf 100066027585590) (lf 106507) (lf 106507)) (node (lf 101717107859607) (lf 1080983764853276730) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338135) (lf 1071984263790706696) (lf 6510338135) (lf 6510338135)) (lf 3211543)) (node (node (lf 10256777044239291965446) (lf 1117024659453182064) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14295802051) (lf 1008922871877861460) (lf 14295802051) (lf 14295802051)) (node (lf 1062975421309026468) (lf 6493974574551758274586) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391829)) (node (node (lf 123708011454621) (lf 819749694074175532) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436465223) (lf 9150666050922397696102) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 936849888703545382) (lf 1974385) (lf 1974385)) (lf 3391869)) (node (node (lf 97318390292621) (lf 7822284278442500816950) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061472918) (lf 138001461362730) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315186392) (lf 1071975470918910040) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 954868679756480519))) (node (node (node (lf 9961593097067841011718) (lf 126454307012666) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 16711688377) (lf 1117024657037197370) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051161) (lf 7453250294686092181516) (lf 53332690051161) (lf 53332690051161)) (lf 3227943)) (node (node (lf 14563942549) (lf 1116992771199516712) (lf 14563942549) (lf 14563942549)) (node (lf 126458200121538) (lf 9150566962934502342742) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076843046387410583718) (lf 7969786158045244817434) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244383)) (node (node (lf 55528357437477) (lf 1116987273641410604) (lf 55528357437477) (lf 55528357437477)) (node (lf 5839167571) (lf 1130491477332590612) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 1044946175633473578) (lf 974965) (lf 974965)) (lf 10469457931)) (node (node (lf 1564849) (lf 8486466144289054965814) (lf 1564849) (lf 1564849)) (node (lf 15101272279) (lf 1130534360165761072) (lf 15101272279) (lf 15101272279)) (node (lf 1941725) (lf 130857454518382) (lf 1941725) (lf 1941725)) (lf 1026938369496236043))))) (node (node (node (node (node (lf 286725) (lf 1008926169741606923) (lf 286725) (lf 286725)) (node (lf 1564839) (lf 8412697182392592056374) (lf 1564839) (lf 1564839)) (node (lf 15101272277) (lf 138002669437008) (lf 15101272277) (lf 15101272277)) (node (lf 25636487262) (lf 1044946177512521798) (lf 25636487262) (lf 25636487262))) (node (node (lf 3288473609) (lf 963875883843240000) (lf 3288473609) (lf 3288473609)) (node (lf 1414163272302936090) (lf 8486457142587358347328) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 53332287299617) (lf 127555697999884) (lf 53332287299617) (lf 53332287299617)) (lf 3522857)) (node (node (lf 14563942537) (lf 123151745237032) (lf 14563942537) (lf 14563942537)) (node (lf 14564335815) (lf 9150593984532266614870) (lf 14564335815) (lf 14564335815)) (node (lf 15638257893) (lf 909831588668850202) (lf 15638257893) (lf 15638257893)) (lf 3440993)) (node (node (lf 11611185285) (lf 8412580083304722071596) (lf 11611185285) (lf 11611185285)) (node (lf 14430150867) (lf 1130491477466808342) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 891813893100847152) (lf 974931) (lf 974931)) (lf 126454307012619))) (node (node (node (lf 872488965) (lf 1117019159478976523) (lf 872488965) (lf 872488965)) (node (lf 132504104607917) (lf 954868679756480570) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610379350219) (lf 1130525565549002822) (lf 122610379350219) (lf 122610379350219)) (lf 3318163)) (node (node (lf 14161207443) (lf 981902376980660310) (lf 14161207443) (lf 14161207443)) (node (lf 141300197695649) (lf 9150566950839874437184) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397716005191840) (lf 1044949472692011028) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3473723)) (node (node (lf 14631010459) (lf 1008922871206674472) (lf 14631010459) (lf 14631010459)) (node (lf 972891882010476680) (lf 8486529214475047567450) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13355929156955920744490) (lf 1071957877122252832) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3457387)) (node (node (lf 22542605918217) (lf 981879283881033772) (lf 22542605918217) (lf 22542605918217)) (node (lf 102762974726248130400632852) (lf 1130511268944838682) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1126035161941164210) (lf 1044949474571059248) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 954857684640038923))) (node (node (node (lf 7231862348606289805445) (lf 94568469446700) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12349489316) (lf 1117009263874179130) (lf 12349489316) (lf 12349489316)) (node (lf 15101305051) (lf 104465953783816) (lf 15101305051) (lf 15101305051)) (lf 3211535)) (node (node (lf 1220741) (lf 1080987066341130336) (lf 1220741) (lf 1220741)) (node (lf 15235326147) (lf 8486466160781729382484) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 1071957876451164182) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3195211)) (node (node (lf 6375612447) (lf 1035951066443415592) (lf 6375612447) (lf 6375612447)) (node (lf 5436432397) (lf 9150621011627589025888) (lf 5436432397) (lf 5436432397)) (node (lf 1957999) (lf 127555698196516) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 26941055131661) (lf 9150666019036560490540) (lf 26941055131661) (lf 26941055131661)) (node (lf 65426780905495) (lf 1130500274633703462) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130775) (lf 936857586492899398) (lf 16712130775) (lf 16712130775)) (lf 1080963973643681803))) (node (node (node (lf 9887652990688889487364) (lf 1008906382558887990) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653869361651826838) (lf 1080987063388209210) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087631) (lf 6272586616372495335436) (lf 6376087631) (lf 6376087631)) (lf 3162395)) (node (node (lf 117659959222418) (lf 981879282806915112) (lf 117659959222418) (lf 117659959222418)) (node (lf 15369543813) (lf 8855464092651374805076) (lf 15369543813) (lf 15369543813)) (node (lf 13208400238163494748198) (lf 828753601236353050) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490135)) (node (node (lf 2886000675) (lf 819749697295401004) (lf 2886000675) (lf 2886000675)) (node (lf 7449731147) (lf 1130496974085505032) (lf 7449731147) (lf 7449731147)) (node (lf 13577312605488510795824) (lf 1044946175365038118) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539325)) (node (node (lf 97318390243469) (lf 864791191127326774) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 1130534359763107882) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 999907981678854214) (lf 2056411) (lf 2056411)) (lf 1026926274868150283)))) (node (node (node (node (lf 548875) (lf 1117012562409111563) (lf 548875) (lf 548875)) (node (lf 1450033) (lf 8412724203990356328502) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 138001864179780) (lf 16711950553) (lf 16711950553)) (node (lf 17248952545) (lf 8781623065464292442182) (lf 17248952545) (lf 17248952545))) (node (node (lf 5436219409) (lf 1035933477881299008) (lf 5436219409) (lf 5436219409)) (node (lf 4094124077) (lf 8043744292016778559552) (lf 4094124077) (lf 4094124077)) (node (lf 123710025212121) (lf 8781541968785162420236) (lf 123710025212121) (lf 123710025212121)) (lf 3260715)) (node (node (lf 972865490509791368) (lf 131948912001064) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14564253833) (lf 9150611998930776129622) (lf 14564253833) (lf 14564253833)) (node (lf 136905372803301) (lf 8191327230915257237530) (lf 136905372803301) (lf 136905372803301)) (lf 3391845)) (node (node (lf 1026915284114751620) (lf 9150449846254446313516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698602707) (lf 138001058545686) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 999900284157935664) (lf 679987) (lf 679987)) (lf 136349911810059))) (node (node (node (lf 1409392645) (lf 94568469332008) (lf 1409392645) (lf 1409392645)) (node (lf 3691405347) (lf 1026926274868150330) (lf 3691405347) (lf 3691405347)) (node (lf 120410684874907) (lf 1130534361910591562) (lf 120410684874907) (lf 120410684874907)) (lf 3482023)) (node (node (lf 1220629) (lf 117658214023254) (lf 1220629) (lf 1220629)) (node (lf 1153027620231053472) (lf 9150593972437638709312) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1859683) (lf 8781343815899115896854) (lf 1859683) (lf 1859683)) (lf 3375425)) (node (node (lf 88521223397517) (lf 1008923970718318632) (lf 88521223397517) (lf 88521223397517)) (node (lf 1663051) (lf 1035947768177016922) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 999903581619077152) (lf 7315742821) (lf 7315742821)) (lf 3309935)) (node (node (lf 1333091880732508196) (lf 8486511174787770613804) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 990910679573217476) (lf 1130525562596212762) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023543) (lf 107764891713604) (lf 2023543) (lf 2023543)) (lf 1026915279751708683))) (node (node (node (lf 581639) (lf 981879287236476972) (lf 581639) (lf 581639)) (node (lf 12349374612) (lf 117654858416186) (lf 12349374612) (lf 12349374612)) (node (lf 15101304989) (lf 936849886690279432) (lf 15101304989) (lf 15101304989)) (lf 3326223)) (node (node (lf 117108525670533) (lf 1080989265364385892) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161633475) (lf 8265123246295321624660) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 1071961174986047510) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457357)) (node (node (lf 1318945) (lf 1080989262411497512) (lf 1318945) (lf 1318945)) (node (lf 6241787917) (lf 1035953265735155812) (lf 6241787917) (lf 6241787917)) (node (lf 7584211023) (lf 1044928583178731558) (lf 7584211023) (lf 7584211023)) (lf 3449251)) (node (node (lf 90671650296583557193433100) (lf 981884780365168694) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122610110881943) (lf 1130512369261789222) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577650871) (lf 999910180299456586) (lf 16577650871) (lf 16577650871)) (lf 117653516009483))) (node (node (node (lf 11543879812) (lf 1116992773615976502) (lf 11543879812) (lf 11543879812)) (node (lf 16711622839) (lf 1080989262411497530) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195735) (lf 7305604284502109274124) (lf 123710025195735) (lf 123710025195735)) (lf 3178785)) (node (node (lf 14563860629) (lf 94565113888808) (lf 14563860629) (lf 14563860629)) (node (lf 12027664488512300269574) (lf 9150621005030519259220) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805324288167) (lf 7453250302382673575962) (lf 135805324288167) (lf 135805324288167)) (lf 3342681)) (node (node (lf 12013838499) (lf 963864884029112364) (lf 12013838499) (lf 12013838499)) (node (lf 1712209) (lf 1130514566271811592) (lf 1712209) (lf 1712209)) (node (lf 141303419117745) (lf 828759099868315690) (lf 141303419117745) (lf 141303419117745)) (lf 3441023)) (node (node (lf 792728653582860428) (lf 8412670160794827784246) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1549304248956297302) (lf 138001461411888) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 761917) (lf 999910180702109770) (lf 761917) (lf 761917)) (lf 1080969471201902603)))) (node (node (node (node (lf 1204357) (lf 1117015860944044039) (lf 1204357) (lf 1204357)) (node (lf 35737416572945) (lf 9150593966940080570422) (lf 35737416572945) (lf 35737416572945)) (node (lf 1794139) (lf 138002669486160) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 1044957172897398858) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 963886878959517780) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 963875880487796800) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 7674521155976508391444) (lf 123710025179297) (lf 123710025179297)) (lf 3178801)) (node (node (lf 972878685320413320) (lf 981890277923356712) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 14027366537) (lf 1080981565830152278) (lf 14027366537) (lf 14027366537)) (node (lf 1117024664621465828) (lf 855780696961450016) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3539301)) (node (node (lf 10846928731713944436742) (lf 954857686116761644) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14698569875) (lf 1130517865746268182) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 891817191635730480) (lf 2023635) (lf 2023635)) (lf 123151745089547))) (node (node (node (lf 9463472261) (lf 116558702215208) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 1116998268757737530) (lf 1466531) (lf 1466531)) (node (lf 9224371956382669815962) (lf 1130534363252768862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211529)) (node (node (lf 151738241949700) (lf 1026940572277702746) (lf 151738241949700) (lf 151738241949700)) (node (lf 5033730115) (lf 9150611986836148224064) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 8781415873493153955862) (lf 6778806307) (lf 6778806307)) (lf 3522881)) (node (node (lf 121506840682637) (lf 1117010363385823272) (lf 121506840682637) (lf 121506840682637)) (node (lf 14631395522) (lf 1117012562409242714) (lf 14631395522) (lf 14631395522)) (node (lf 925805) (lf 7969930276531855818784) (lf 925805) (lf 925805)) (lf 3457393)) (node (node (lf 58827831877675) (lf 1026915280154820652) (lf 58827831877675) (lf 58827831877675)) (node (lf 990910679573102740) (lf 1130496975696117792) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147447) (lf 118760007991384) (lf 8121147447) (lf 8121147447)) (lf 1116987273641295883))) (node (node (node (lf 9740061023700435124228) (lf 94568469839916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1396180759362289686) (lf 1026940568519524410) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 53332690034775) (lf 1071957875511640072) (lf 53332690034775) (lf 53332690034775)) (lf 3277077)) (node (node (lf 47830836371475) (lf 1117019161895043174) (lf 47830836371475) (lf 47830836371475)) (node (lf 6778560579) (lf 9150566961834990714964) (lf 6778560579) (lf 6778560579)) (node (lf 1062977070778040516) (lf 8191327228716233981974) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3342673)) (node (node (lf 10625756967207516225552) (lf 131948912394280) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12249124504285399777292) (lf 1117018059967381604) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 13503521126143666995278) (lf 882806693175001126) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3187075)) (node (node (lf 90673421238057828838834188) (lf 100062672142390) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8191327264458147414166) (lf 127554489851942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 206716307161204) (lf 1071971072872398928) (lf 206716307161204) (lf 206716307161204)) (lf 7114014731))) (node (node (node (lf 90119) (lf 119857237147706) (lf 90119) (lf 90119)) (node (lf 1581241) (lf 1117019159478976570) (lf 1581241) (lf 1581241)) (node (lf 15034212566) (lf 855775198061051916) (lf 15034212566) (lf 15034212566)) (lf 3326241)) (node (node (lf 12416376969) (lf 1026920777309929512) (lf 12416376969) (lf 12416376969)) (node (lf 15503777987) (lf 8412697199984778100822) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394310) (lf 1044928582373425178) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473755)) (node (node (lf 12013887651) (lf 1035922479140782124) (lf 12013887651) (lf 12013887651)) (node (lf 16175079633) (lf 1130500272888872972) (lf 16175079633) (lf 16175079633)) (node (lf 9445818464107209818288) (lf 909831589742592042) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 10469310475)) (node (node (lf 1062946280693858444) (lf 8043744286519220420662) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564384981) (lf 1130517867491098672) (lf 14564384981) (lf 14564384981)) (node (lf 2056413) (lf 999917877283504216) (lf 2056413) (lf 2056413)) (lf 1035944469373550603)))) (node (node (node (node (lf 1597587) (lf 1080989262411497483) (lf 1597587) (lf 1597587)) (node (lf 11216124835161333628944) (lf 9150620988537844842550) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 12765570287955625000986) (lf 16846225598) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227907) (lf 8781650092559614853200) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 1035944472997576788) (lf 12013707411) (lf 12013707411)) (node (lf 1441187618913386528) (lf 8412697187890150195264) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123709622460577) (lf 104465953882132) (lf 123709622460577) (lf 123709622460577)) (lf 3522871)) (node (node (lf 85232590957989897410068490) (lf 1080969471201902632) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15638143185) (lf 8486511200076538052698) (lf 15638143185) (lf 15638143185)) (node (lf 61030076604459) (lf 8781442900588476366880) (lf 61030076604459) (lf 61030076604459)) (lf 3457383)) (node (node (lf 127005875298467) (lf 8855401020266358947884) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132995625029) (lf 1130496975293464602) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056371) (lf 127556100948016) (lf 2056371) (lf 2056371)) (lf 136347495235595))) (node (node (node (lf 13221601413) (lf 125354795368488) (lf 13221601413) (lf 13221601413)) (node (lf 12416606373) (lf 1026937269984591930) (lf 12416606373) (lf 12416606373)) (node (lf 761947) (lf 1044926382142177288) (lf 761947) (lf 761947)) (lf 3326217)) (node (node (lf 117108525670547) (lf 1117012564825276506) (lf 117108525670547) (lf 117108525670547)) (node (lf 6644359235) (lf 1116998268758081600) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 104465953898518) (lf 15369789635) (lf 15369789635)) (lf 3227975)) (node (node (lf 990878240020267148) (lf 119853881704488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14631395522) (lf 8855464099248444571744) (lf 14631395522) (lf 14631395522)) (node (lf 892973) (lf 1044926384021225508) (lf 892973) (lf 892973)) (lf 3424627)) (node (node (lf 11544125602) (lf 8855473077860397006892) (lf 11544125602) (lf 11544125602)) (node (lf 48934106488855) (lf 909815093511405600) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 936856486981271620) (lf 7986798679) (lf 7986798679)) (lf 981884780365135883))) (node (node (node (lf 221195) (lf 864791194482769974) (lf 221195) (lf 221195)) (node (lf 7010591510958326464662) (lf 1117012562409111610) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690001951) (lf 7674521151578461880332) (lf 53332690001951) (lf 53332690001951)) (lf 3227927)) (node (node (lf 84023517546408279781031942) (lf 94561892663336) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15369543875) (lf 8855446078252865290324) (lf 15369543875) (lf 15369543875)) (node (lf 1062977070777794724) (lf 855771900465643546) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424597)) (node (node (lf 15101075617) (lf 7084369473998944649260) (lf 15101075617) (lf 15101075617)) (node (lf 6376005711) (lf 1117024657037197418) (lf 6376005711) (lf 6376005711)) (node (lf 62129856946225) (lf 972878685722574886) (lf 62129856946225) (lf 62129856946225)) (lf 3416479)) (node (node (lf 130304007577771) (lf 7896071254737473241142) (lf 130304007577771) (lf 130304007577771)) (node (lf 9076798001593970114710) (lf 1130512369530224682) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186360) (lf 1071978769453793374) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 954868679756480523))) (node (node (node (lf 1140957193) (lf 10469851194) (lf 1140957193) (lf 1140957193)) (node (lf 33539064422427) (lf 7896161332227578953792) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690051105) (lf 104465953816588) (lf 53332690051105) (lf 53332690051105)) (lf 3309863)) (node (node (lf 12416360585) (lf 105557411708968) (lf 12416360585) (lf 12416360585)) (node (lf 14027382981) (lf 8412724221582542372950) (lf 14027382981) (lf 14027382981)) (node (lf 9076870068535266164902) (lf 104465953931290) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277151)) (node (node (lf 55528088969221) (lf 7822284272944942678060) (lf 55528088969221) (lf 55528088969221)) (node (lf 6107603027) (lf 1130496974890811412) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 1044949474168406058) (lf 958563) (lf 958563)) (lf 105563585773579)) (node (node (lf 1958065) (lf 963870382929657910) (lf 1958065) (lf 1958065)) (node (lf 16711885015) (lf 12752191605) (lf 16711885015) (lf 16711885015)) (node (lf 140754267504860) (lf 8781541999571487998020) (lf 140754267504860) (lf 140754267504860)) (lf 1035945568885194763))))))
set_option maxRecDepth 524288 in
private def p29340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x874043808b16e12ebe5cf851f17552e6e1058207181a18645e581a916d23024107859b0b2617cc2fa83210aee301c18885610a023c2a5c3c11b08d22eba5c2c09d1c812df65e0814517292d9e5cd8b8502862e1a34bcbb7028605145cf8ec717151a260de807d1dd21a2a310c7570d1118661368ed68aab179c5f08e7317bd087e026807d0c92188433e86450c321a5c78d8ec104a20a5414b854d043d096e3a3867c81db096c7628295052e080c07680f71e6103b67638eff0aaa2edc07b80ed16ce2dfc0a98b7316db19cc5b1c7470c71155607b80ed0aaa186431a866f02a62d8c5b98b7c8aab0134322867900fa0d9c1b58b6d0352155478d4b6d8bce2dbc7398b6c96e701340d48f2e96cb30341038f3b1e723cf45b98ec704b63b145ce8295176a0a5c0a180f716ca01247704b73840e3cf479c8c0d0bea17cc2f38b891e6605140a4814d176a2e745ea8e411dbe395c101801f1dda2dcc2bb8bd3178a0d040e3856117a2147c4e14f3d80c2080c5e24f3981163ce45da4f33840e2e24799804b181a3cec03e86450c921864310866f0cbe3cf45da82a3052a094406c4f3d9e66012c2f380d901b609441dc8295052e055c23d847308ba2f5279dc5e706ce0dac5e88e73179d037e025807d1e06037a79cc087020a2d92799c091012e3cca79bc08f00f93cd63b586a09e6739045ce4f318116021c5b14b9b828a05245cd4f2f8052014a75ecbd109c6308a320c7590c81087675e821c9e5b179c5ce8bab09c639cc5d44e4f8b2217c4727873a9e531814792c5f11c9e1da2768ce3d0e1930c66128f1518612dc65b88b62843713342c88ed10e1901ae01e806a8337018c794804d1e2a2f940a58f2500fa086c32482970c420a5433e825103353ca60458087176e03c45b34f259e2a2f9420d814b00c6013476381c10c3a01f4043808316ce2dd47928f288c3b018c02686470c92187431086690cfa0664008811c9e57013478d4e6f97a22dbc78d80871cdd3ca601b806a9e4f152c5394f258bee03c4791c0eb02753c061b3836b184518ae362807d0c56193a313c6790cfe186431386350d863c02790c64900f93c0678080569e3f1d1c35f4f1d8cfe1c043614f1b82ce066278cc5e706793c5e2f9859f0b26099415882949e2b179c7884f0f84a23c3c14a4f139dbe2ee2788c3d308f13c3e1518bea9e1b179c1b3836b17ea39cc5f94f0b937e15444e14c279ce6309a784c0970c493c1e029800501b11896312807c9e0b1d1c32f4f038cbe1d1c32446258c4a192a780c00905e13bfe02f8061173d3bf65d0814917193bee5cf814917153be63ab865a9db7012c76d4ebb80fa3aec31a466d8e5a19b277bc8ef0aa223b2330c3a315851896312866101b13bd60a480d89de7081c1324edf825e3b7a778c0fb04913bbe3ac86689ddb17d410181f29dd71d5c35d4ee98eb2191a773c6191dcb19bc0aa4ee381163b860a9807d1d7619ba76fc5e7024d3b760fe82b09db7025c03e86450c8e192430c861d0c4219bc334865f02aa047422b80da9db30364029865b0eae18d276bc27705293b563388ed38eb2194a606ced304ee3032769c29504da3032768c76b0e753b3e313867e9d9b0a342f84ecb8ebe1c8a764c67f00fa189c3264ec78bce3afa762c25b05460a52761c6430c4219540584ec182ce065a75fc0a30255086e10d8ebd80fa1a5c75dc7570c893ae62f3836906ca3ade6148e73185d3ad61fe83d88e6f1dc42b2862f8c5e1cda71fc5b10c0638fc2ea4e418bce04aa34fc5b11c8118c6318869e82eb05cc0ba85a69d6714342ee4eb18d5e0a72757c0e304c93ab62d886049d0b3a143504eab846a0922754c5c904de1782753c5c90c1a09cc2f04e979d2e122a741c6091d053a9607183da9d4705c401146338c661aba1fac38707ea3a42750c5bd0c093a7e1c38e929d3b0a7412b8e9b8d5e1a663b586989d3309ec1244e978dba1d7c3824e95870e0fdc749c4511d2303141d8462d8c5a1aca747c2771d1b032c1244e8b8b8e100c30682790bc11cfe39f85908dbf1d3c36f4e898df21c2c35446f18ed61bc2743c6f11d0b1dac3a44e838a121772740c5150bb939fe0ae84ac9cfb18b434e82568dcb1dac3724e7b8baa122473cc74d0e9e1c1a73bc4d70bfa0eba73ac5bd04a939ce16483409ce3182c2f24e6f843a19e43ab869680030024002800106ba0efc17780db1cdb1b04735c72d0cc139a62d584d11ccf17c4388874f0ec105c60b781710b4d39962b881ff0af5398e30685e49cc317142f14b71882e395c5b84e5f8d7639763ab86d29cb702e4250c18100450f762c983d9149d0f5e1ee859707ad12762f985f709591266250849d0bfd124624c84910bfd2dc65b7841b16e1396617f83d686730b0c19c4e57893611d272ac5f105361d743af86b09ca706340c280229ca310fc1998531083a17c43788e4f8ed61d6a726c5a90bae1334725c74b0e1f1d7c3874e4983a2391e2f886950e721d8a722c43f0666108a721c43b083d39062eb86031c7f1d2471ec76b0ed138ee30582751c73104c2f04e378b42165c27e820909ed38d671a8adf07ca2c1271ac3e707d22b2a719c5a90b6e1762718c893051a2202717c89305222162716c38b071a008a715c22d051a0a0a714c43b08ae0e0420e43538a6e110c1a94e27832a06ba2eac5a90ba9) (ReplayFast.packedGroup 6 0xacc15d8f67182919fe35d86c30eae1c04369867f06ea06642ae84e10ab530de0fd8c369ed719243a386bf05dd397e2708e5e986f2e1c02f804903fe30841b58c371d721afc3a3864900fa050c7b581fd17753dae2f38e5703fa305a75cc36b05da179c23c83b900923ae415982bb1ece3af41794f678bce0d0275cc36b0bce11e41dc804905dd30de0ff8c21186e138c0fe8bcc986f01245c385e708f20ee423a847b05da07fc6108c37066e0dac2c9859b0a02017c75c8f2786d63c9c72fc2f31cbe0dd219bc36b05da179c32487470d7e0bbc17982b3066e3af261bc2ed03fe30841b585930b3614042f38b8708ea11ec23c83b900be012415d82ef0d761afc3ab87470da619241ba8c371d73046c03e4c378aba15345f24c3192a615444ab4bd58c921d1c35f86450eae1b4c02485e705763dac17784e307722f1c239856117a930b62718b99178d2f967938a749773179c5dc8e5717ed2e5e6188b9689d701242708ec9035213aa5eac47b06e91c8e391875f0eda18025c3cf19170d2e662f985f506de15842bb855114f12e1e75c8b87010e2fe40fe8c1c970f2e6475c8c37185a0d9c60e820317ca147c5c3820717a92e1e5cc8eb9186e080c5f2805f023207f45fc81a9043e2e1c4864f4f8e9a2f2a75ccf1908362e6475c814b00be30bc7a78be1182a081c0fe8f671edd3d3e20d8f4e9ecf021c7b34f6f97a22fd47b6c1a9043d3d3e1018c1497332e647a74f6b86b6012415d82f09ed301241784b77810e01fc5bb4b9984162e627b3c1fd17e93d3e1058c1c9733106c7a74b9597320d9c5ca4be78aaa0d9c5f34eb78bce3ada7b2c5e718223074739841b18293d8e02480da9ec304345d7cbaf17650cd628f8334984330346104f5f890a39727aecb630da93c067808c2906c630ba7adc20117b93d66322807c9eaf3bfc5cf81671d9113ae5fd84eb17e53d562f3836506d230547a9ce731821309e6138c2c9e0f147c7834ec99d920662783c335002604725e0c5e706ce0dac5e0473d8ebe1cf42c84ed9810a3aee02480588cc73aec02c463d8092015431cc6390e8e19cc0aa4007810a06a4003419780c2018c78c8be0800f012431e87010cfe065c00880071db118f6024863d0cc63c1a75cc36d1d712f065e08e7317793d4619e8c149e9f3c6460a4f4d9e0a19aa0edc16d03b51b1635686c49cbb01f41ba8e5d0c893d2e0148049010a01547a4c6530161076e0ed81be9e8f012403f806700aa2d8c3214f4580c206ea0d7c683035e2d9634287508d0716a45b2410d974603642f3859f021a049c096826d049118b631686829e870a3414d410d81b22e8c028826d1d8e2e140864f418eda3cfe3af86a29e7b3c143394f398bce11e25d1c0d904da2e8a799c1e700d53cc60fe8ba09e17057c2564ee99dee1aca75ac17b04992e3e2eb87c58be21d2c3af875c8d0b1ce4342479b81d20ab21eec2f907bd08ce73c848a81b31e6c2f380d914b6167430c8ee116c2035413d8a7b16ca1d243b587691d5a11542328459149e0f741fe8a6481b303643e2823313cd2d962d885d68f8b0364119829518023b8406a8b610b7a09ec55f87c508aa3ab477487688f8b179c55185930b3a30742328459152e3ad4555474d96ca2f1a379c277048d1a863b682a38ebe1bca119c2770f35036614b828d052a3b845b080d51802036411682850d421aac3b586b90e921dd4119827b0545176610c829a85473a842f38b370b26167422a846508b22c6475a8b4a846716dc2eb40d98bce28243e282a3052e0a5477080d516c20a342c9859d171e288c2d88f0b050a0a1c0b4823301b21acc35b874f0d721d343ba85d91d5a0f8422a846507b227fa06cc04b05360a741088145037a0364797cf050d193c2e2d88297052a2d843508ee98ed61d242eb4b8f852e0f1614a827b18010a8e48683c5029e0a8c48e828d171e23e4758cb710d421dac7584b8f878a2434151891d051a2e3c06a814f0b3e164c7858ee904c53c2e1e2890d054624741468b8f01aa053c2cf8593040e0994774c29d0d621d7c3518ee885470f147858ba505462e8a785c3c50bce05640934ef78e9e1d325c7cef7171d1936326807c9def1864770cba51d8e2e42766c0af04912e3e5c78ec717451b9e373870b0ee51b763af86dc878b0f1430c879a976f030c124479b8b3e09245c28ba2878b17cc1e2820f0f36247413b82ac8f372e94763890d0b3e164c146879b16e223e477482628f3724341468632878b2eec5d28b61121a179c49f85f3055e2fbc48e829918020f140e08ec117ba072477486a10ed61d6c76643c597de300414c808b174a3b1c5c881450bce24fc3ce85f511de3b840f98bb71702024c77486ab0f361ae43ba83c49dd324345b8826d11f10f1630186070b7a0f1423380de9dc324340da82870f360814610479b8d561ae43ba86fb0d421dac3ad85e7127e1e6c1b683670c0a161c212479b96c224342f3893f0f3a1e6c10e855f1d9b10fc7664633853618cc3504ed78b7611743024ec5982a0d9c6104ec1837e00747204bdf82c606fa5dbc5e717370274098812896e308b414247938ed61da475646538ca61d6431b47918406083c2f3859f0b36164c2f985f50c32082c60682071736237c47388ef0f261e4477b854b0aa613e428088f11ce615dc1908b71175e2e141244b718236)) (q (ReplayFast.packedGroup 6 0x1f432487470cfa0cd40b18bcd184206a42718f1a82c7164c13f859b05da14040088157066a001c02f80490bce2f345ee8c210352138c5978ec902c6152c0df81c1043909fe008827f02af050c327815684ff09fc275833500be012403e8bcd0c921d1c33e804903523c6c270855b0ad6307a275c011182d0cd606f81bb0c322faa08fc207178e2ff42f3859b0b260bb42718501165e0cd428f8f1917e900462f3801106ba0d841ad8eb70416047c15ece731829047e1ae835b1e32308a008c36f01be001c2f385f30bea0af42bb811f040e3034008856112820a060d48f4e8023004406f82bd023e081c6068bd500be0464024828100fa052c77e8f1517f10a0632387590d8e0a0419ac20317b50a062f38e7317ea001c02f8335056e2fc41818bfa823f0dbc06f85f30bea0af42bb8011000e06ec32f81bb06de037c2f985f5057a15dc00880070bce147408f814909d6055a08fc2bd03760dbc06f85f30bea15dc008800700be01246108bcd023e158414081a909c2087476481c117bd197e100811f8bce30846088bdd0ac239cc08f451d8b36164c614850105010af610582090022179c15e814902ae3044275cf1117210af600881bb01be017c0248bcd040a06a45ee816709d6156c2ae821d0382071c0e18b791786016601e806e80230dbc06f80070bce166c2c985f30bea0bb402c85770022081c60685010502197c5e384e30a962cba008c36f01be17cc2fa80590aee001c02485e717de00440ab8c2108f211d42b08281077211ec72f401180b20af4100800701be0dbc2f985f50aee00445f742bd86de037c2f985f500b215dc17680070b36164c2808c2117de0a062b0865e80b3082c06f82090bce01640ab847908ea0ee423d867e80b3017c024807d0c8a1d5c31a81bb179a06a402c427f840a2f720ddc0df17dd047e60a851f1669004602f80490bce01f432286470c921d5c3ac87470c6a1b4c334868b0d7e2f74008828104fe30845b08561166a0dd428e85190aa2110c7b482f30b760af47274011800e017c02485e7023e2974002801100ae084c0dd465f8bce2cd42a88b3081bf07ec06f449585760cd219bcb2108ba2bea0abc14b1839037e0fe80de823716a434f40df800e179c06f81ff1d8a046c7a940df81be001c02f80490bce055c60e864f028607fc23c811b077201f460886491e2a1d1c5c8865f1779055e003805f0092179c0a581ff184201f432387590cd21b1c08d8c111ce630540fc8f0717b9046e6108bcd0bce166c2c982ed09c614045978a590a9607e45988bdd044606dc4d240ed8bce0cf478040df81be0d741b0835b03fe3ada06fcbcd01da001c02f80490bce11e423a81ff077211ec6108b990bce166c2c982ed01be138c28086bb165e1d5c2a58be481bf012406f40ed800e017c02485e701da0cdc60e8c11029639cc60a81ff184201f432387590d8e046c0ab43378bce0d7c1ad8c26843f0d1c5bc4157866a014a08dc5e71ce6305415b8c0f0606307a076c00700be01242f3859b0b260bb41ae81ff0a0230745e68c210296138c03e8b2f0c8a19242a587570e8e1b4c35f837508ba037e17682ef05e60acc15d8f671d7a30ba029c1f917b900260248008800f2e1c0038085010e022432781fd1771001e00382070235001e06f83370bce2e1c23a847b08f20ee422a81190cc6151c08d8bb5172e395c24a80ed1ce63c545b38f170e9a014c5e08f0d172a025c0038f6304a2196c14a8757052e19bc0ab405380be012403e86450c921d5c3a386350cbe080c5c681a9043e014c5c5800501b52e365c68bbd812e3d8a076c5930b3a2f3c5de8bf307b6050c0768c02972f017c2f38bd317ee30945cb81a91ce605246158367043e080c5f14bb583fa046a331cc210416046e5c385e708f211d406f833708f60ee4608864f1e2a050c5c880971ec63b9c32d40df81be08246108361040e2ed206fc36f066e179c5c3847508f611e41dc85f70be617d43318c2106c22ed40fe857717aa3c541e684ad01be1584616814902362e240d4890e985b15841b0805f009239725f2c6d306e9037e02f81191dfa2e3404b8f0f01bd2f561b785f30bea15dc2cd8593179e2fcc28081a90ac230c25dac337170e179c23c83b900be01245cccc111e2a2e4404b81490daf01f478180da8cc707fc19b85e7041630443318e7306b63052331c337170e017c0248bcd18222fbc0d48f15172205243314337970e179c23c83b900be012419b86d704123084103836b0c9e050c03e86450c921d5c3a386350d7e002602a800905dd1b5e19b8c3705da2e1c02f80490bce166c2c986d7184214041b58eb90d7e1d1c324807d0286046c5dc8b991cae2ed427181a912152e662c982ed0b3614042f985f517a615dc2718be48c9f179c32746d78dae0d8c2f3820b1ea11b5e19b8c37170e179c23c83b900be012436b807d0c8a19243ab87470c6a1afc17782b300120aec7b3805717ea06a45e846d7970e179c0a1820b0c9f305c72b8bba866f30dc2f38b8708ea11ec23c83b900be01241ae8337041230841038bef0ac20dd436a86d70e8e1ab435f864f05e601f408d8b98866f0d7461b85e7170e11d423d84790772017c024867f184230b408d807d17aa0cda616c59305da166c2808c2d1e4d19fe1ae8049041608145ee8bcd17de059c0d4867f05de) (ReplayFast.packedGroup 6 0x1ce438f465b8e721b3a32bc7390e2514763b5851c8c9f1dac390464b8ed61c621c2c6ad0709192635687028c8f1ab437746458e021cba314c72d0dfd189e39686ec8c471cb433a44958eb212522f8c7670be1187e3b285f08c3b1d742f8461b8eb617c230cc7630be1185e3b085f08b231d142c845558e8616422a9c7410b21147639d8590870b1b641c240158c52005228dc623002913ae30f8014892b186c00a44378c2e005221ac09700963bd21fac45107e910ce3048e808863179c21943658bce10d219ac5e708610af62f38436856f17147414007800e2dba13fc67302a5066e39c8694821b021c5b940df87fe171c2ee40d98bf60aaa03ec7570ccd014e6008007021a001c06f8b6b0216306402981191dc22eec06c8bef01163054031800716d60514025819b182e0c5c185827f181e304403e82b7077e3daa13fc209066a0c2c78040df81b2014c7638119000e3b845b58c1517de042c60c8bbb000e2dac0a280df033609fc60b419b8116018c0cd84871dce191206cc1fb01b1055e0038b6881b3014c60a81f902323b1c2cf859304d203645ee851f03fe308208fc48702a9037e025804d1711014e6008157057a3054029820117ba047c1048c210a3e2fbc0038b6b0be617dc2fa8577182e158460080df11b10d160b5818e866b0d6c1b38c3282c70be41ed411f83f6014e5d2811f00a5055e003810d820a2daa029c053182a04340b18c1f000e2dac190815682c730540038b6b183a106c13f8c1d18422eec5f785f70bce17cc2fa8577182e12a42428561164504366008bcd000e2dac08681570bce058c23a41578bee179c2f98156821b043415ec00716d609fe1908c1e821b2eec0a1805f17de022c0268c1d06ca01f4325872d0dfe106c2a385f3055e2d842fb85e7182e12a40868485153a295423682990b76180c3b4876d0ed61d7c3ad86a304fe38ac1368a0484ff146c1a285f082c7166c2c9830b06420ddc0b141bb8c9601f20cdc35b1e6d058e27e855a82af11d423c83fd0959047e0038b6b020a3002076c4110959037e07f813a80a7037c0da805281bf001c2fb85e70be607fc06f8bdd01da2dac60a8c210a3e3004082811f08ea11e41e6830b0959047e0038b6b05da3d9408f40ed97ba07fc06f859301da001c2ce8b6b182a308428f816308363074600810b07b63ce2076c05701e22f740ff80df01da3c541768057182a3d94610851f023f0c2c086cc1d177617dc2f385f30952305c2428b2081db015c07885930b36140402b85f7182a2f346088c2109c6147c79188d281bf2ebc5d1405796d6001e07682070bce037c14080ed000e015c1018b9e80af047c0038ba1173a06a42f380df1ce62ea4197805700f601cc076804904fe303479686271e35037e076820301be3b1c08f80ed000e043413f8c0d0376066c76f8eed0f22055c28f81c716f5055e2f3812b01222e1408f805700e62dfc0ab80291e91087e39686568337015c003810d0d2e147c5be405781da066c10380568337066c0764057843e179c02b82818256007c1a04057843e047c2f38e7301da001c0248b9d17522e840d48057181a0dac27182031ead087e076820701da087c0cdc28103fa066a140c08701da001c798421f843e03b4003810d04fe154c606427f841603b210fc0ed0406087c030806317c1087e003810d023e03b406f8203041606ec606804900fa19143ab863502ae147c7b68bd081bf03b4101820b01bd047e0fe80ed800e179c5d2812b003e03b4003810d023e2f341008bdd0a3e0824610411f800e3b845d2811f029a051460e8bbb0c9e3b7c10f411f823e2fbc0038ee1174a179c095809d1702066c5b986350eae196c32280630122012403e80db06ca0ee423c8c1c80af179c7398007009208147b3801f058639045d38ba117522e7477f8b9f005a021c0d480570c6a1d5c322867900fa3c6c1ae84e1175a156c2b58bb083772fd45ed851f17f9066e04280871e262dda0abc5e7025602745ed8b7f16e62f1208fc007021a179c0ff8ba5184204ac00f80530a3e03b61a08c1481bf001c7b040119dd618d2003c0070022021c04480ed02ae2fdc105811f01be2fca0abc1fd01db00440438bef03f6055c00380ed18423c6460a851f02c600440448c170612307a0b1cbcd1842179c2cd85930a0230442718b2e82af0044043805317dd03b6008808703fe2fba06fc30917f5004600380df002203b40b18c0d040e055c1b58f3b04062f9c0d4819a82c7082c076c01102c6179c0764163841213ac0dd801100f601242f381631eaa2f3460e8c11035211e41e983b91722025c7b1865b0eae18d413f41638022179c1b18f5081db30841b382bd01d9055e7868bfc8023037c00383350022055c606820702c60a040cdc04900a2179c2cd8593120a24fc2a881b70a3e152c49e8e6f1ce614020b1c01102ae081c6068335000e017c08c80490bce166c2c98203178a06a449f8551127a1404176855503363bec30e807c82af082c008c011000e017c02485e702ae01f432387590cd21b1c28e8163092a30846088e731e0e305224ac1630a3a00440ab805f009201f432387590d8e001c2f38c21092a3d420b1cf5b02c51476104816382c600440ab805f009201f432287570c6a0cd460b8c11179a06a413fc2ff181e00b402b41638022055c02f804904fe))) (q (q (ReplayFast.packedGroup 6 0x37e3c380df084a1ca43b2879110491d96212872900c601843f4442581be14ac5d78811089e2dcc3d8880900be018c02e86670cea1c7c3fb8ba5075e0b5421f835681bf037c40d8baf1022113c5b987b110121d94413805f00c601842128515104a14d44118b9909661c94394869f0cea132c38f82d50fee2e941d74425975e20442278765104e182c5b985dd0b2617fa06fcbaf1022113c3b288270c162dcc3d8880900be018c28980df0bba1ffc2c9838108ca109437b866311b12ebe5b987b110121d94413805f00c6018421d84210dea1bdc36f865b0cc62ec43fb837f17ee2ebc40d8bf90c121fa44124bf98eca209c28980df0bba1ffc2ca83e309ae0b541d24baf8f62202421d806300be108437b865b17621fdc02e853b175d2fde2958791134a20925d8c06300be1ec4404843b08421bdc32d8b7308a203445d84bf5875e168426b4bb180c601741db8bc105aa206c29d835696e71d9420a88268f63030c3d847d587120eba3d8c765104e1ec43ea881108821fdc2068bda8fab1ec43b2882717ee2ec23d8c44b0bce1d9441387d5104a18242ff852b0a8615043c887b11036198c5b985ab0c311f5622585e717ea1f542ff4bf58a562fd45fc89a510212fe65fa852b0eca209c031805d00c2208c5cc866317ee1fdc2d6861916e60d5c3d882d90a8a206a5fbc40f17b52fd603180610d92193c3f4cb9910451f563b2882700be0184305860d10221fa429b89a50d923cd43ea8bf3851a0a1a5f8c5ad088a18625f7c69f0e492fae30485fe97cf2f7c1d54be5972a0d5a5f1c6190c5e15a25f0c5a309b92f7e334861e97bb182c2ff4bdb88920e241d847658eca2f563a586828ecb1d9440d8ecb10462bee2978afa97a71b7438784cb0b160e925dec445175f0b641ab4ba580be018c1bd8389070e20243ff8ba388ca10925ccc52d1745236646c85fe96cf0e241da47658d061d2c76588d91e7e1d942f78b9891b3018c030852b0a822e9441247658d061d2c151876510222d9c34b8ef7175e16a4031805d177a185c1ab82d511b217fc30987e9051a1f525e7c1890499236602f80630b3a179c1da88090e3e1fda3b2c6830e963b2c1518697175e23643fb8bcf177a1d925e3c51109ad1d9616a8441178e018c02e8355134a209428884d7095e1d925e8c277049d2f3e5d786830e961a5c15188d90fee1104031805d177a0d5a46cc05f00c6110c46c84211012112417183b48a4b14cc30d864f0a492f362e78262978f018c030852b0a82209441189a5172a2e8a5e2c2e317870e1c1d94bc185c60eda5dec53110452eee307837709592ee630c86630a4d2ed61c383b0849708d41254bb1888a1fda5d7c0c30f0d2e665cc87d4975b11542184ba79dee175a5d2c8231747152c2924ba18c1e17fa5ccc05f00c20a1a5cbc61302ba0ab25cac64f0d912e461718e768843116421048d980be018c1bd838908462022383c8d90e0d2e3633487530ba92e2e36f83a6971316c42ea8b878e922e1671e86048ecb018c030834b0ec92e063a585d496ff18442ff4b7d86e614dc1aa4b7b898212fc0114b798c9e186a38fc43d0e3d2dde774829c96e70a3c3ea4b6f81a209323c8c52b0f212dae10a81d496d314ac2ff4b6780be018c21c8447089a202438f87f696c319d42114103820604ea597c7c50ba92c8e2048432934b018c02e89a495f7018c030876a94ab3bdc39249a586e60d5246ccef70ba91e4603180610a82206c411876b8966149a3b4c6130bfd1d9e116828a8ecb149c411471f86fe108a2a9c4e50cbe154a0a9c1530e3e019a3b1c03f00d91d8622781408ebf00b4178875d802201523adc0a3024512ae20884a5895617ec252475980ce1c7c0aa47578152048a3a7c38f088e11bc19a46f9813a04b4091456f831e08dc12442cd88a217fa165c2cd0596169a01dc03b0df1126609b85ff093215bc1bc41eb83d601ba3a6c03700dd1d1e1bf841c8e8b115c0aa46b7804e1ada3a1c235048d1d0601380548e7f3a6c14d473b806e01b2397c03d0e5d1ce601d806c8e5f079c037472d856a0bba393c09b01cd1c8631785528e3f1904338471d888a17c231cc4870c723aea38cc0950161146e06d8e6b0a351c4e0f685fe8e233cd430d470b82e2063a384c483077a055479e80da8e071a2c7724701874602ca37fc0db1e9a047237cc13500d91bbe34385f08af70ddc2bd46ed8a6a1872375ce67099d1b8e32880b08db31bc420e46d19d86019a367c2550c621642365c5f10d0e0a72163c63b00a90b1616382c50b4d099e30485e484bf097c2cc82668d8f3c7417846bf82963b6a35dc0c71cb51ae604a8f4a8d6f01747a346ad828a3d8a02ac04900a9133e2d584ce837b01840de411d80be0472178c04f05e1019e02e806685df013c17742f3809e0bca0cec04d03390666026819881b7012c06d40dd809603721a9c37306a50eae2d683aa875316b41d443a78b5a0e9a2ebc5a90bad176e2d485da874b16b41d244d18b561342265c5ab099513362d584cc8d571d3c39f46a38e9e1c7234ec74f0d391a7e3a787108c3b1d7c30e46978ebe1b2a349c75f0d2513ae3a384ea8d2b1d1c37546558e8e1952345c7571eb110de3ab84368d0f1ae435b467f8d721aaa33ec6b90d0d19e638587088ceb1c2c37c46698e161b8a333c70b0da1198e39c87268cbf) (ReplayFast.packedGroup 6 0x3f5e2d184fc9fab15a460185da9fa716941324fd18c6a0152393c727022d3f3e439828d11093f3614688869f9737446f0851f1ae93f2616c8c1096ab14dc298853b16a93f1e22683b09f8b0b645774f2d9e5a1592215c0ab08553f0e24383749f83214c16c884a9f7f05b40c74fbd871210c27ddc4c5004520962d888249f7318442bb4fb78c1209ec2ef4fb5889e3ece3078f8e8c571534301876f0d3a1a8c12a858d09c9052e02f804f0776052c315872c9f6314ec2654f578b6612c47ab85d69f5f14ec726419989c606627d6c12f00d902d606d865d1da602d27d5c42d0249054e04081529f5311543c94fa7853a3e963598fa39dee1a0a7d0c14d0786036a7cfc21505220a827cec47706693e6e25e84d69f3318bc34385650bda0a6a7cbc10902813e560db8e2a9f2715346134f918b6a17523c9c7930d053e3e2a185fe9d7710f475d48258baa20943a4400b8d823c7c7358f210016036a7c6c4b30a5e13327c5c4bd09b131162d0859507b530fe6228c3e89ff12c426544fb89fe165427d4d85835236127c4c5b10c013e1e1dc84769f0b10b423a4c2d829230b27c1c4490bfd3e06220848a9eff150426b4f0f8a7a3c3a7bec22705613dee21d8f289ef317241398f229eef15142ff4f7586fa0e923afc2b50ebd3dce7508f7185363dbe3438774988b06946224f6d889617fa6a0c1a9034e35027b5c54503122f841234f698a8a137a7b2c4bd09f9002631d86c100113a760a48e9c9ec7112c0a04f6191560f9c460442b885604aa7adc2d10b4d15e62168e728aeb15d42fc85789eb304c43c346f78cc61bda7abc74b0e1e132a7aac5cf0b4d3d4e25984ca9ea3113c2544baf84da3aaa391c52d08b22ebc2c585870e4614825d7c4590a5a2ebc7a543a18b160e84267481b8882206a78bc4bd1e2d3d3e33387149e9b186432d8358818308e4060824c9e9710ec22c841c9e93152425c85209e8f0b7c17380229e7b14f4148817d0422076279dc40717b53ce62a68dbc9e6f15442724f319a9a356c28f8d649e5b1a7c39a4f278b8a3c8e30685de9e3b0dcc2b44f1b85aa0eca78cc3431aad3c5e28384d69e2b170425c8e4e9dcb11042d68ee49e271364788c5a3048d3c3e0be84d09e1b12c42d58e4e9e0f0ffc72b4f038b4a09221fdc3fb1cad3c062da83e5165d3bfe3a585d69dfb057c15842ad82be0ab277dce3d0c0515562aa8ef58cd20e92774c445165d3b9e2a085fe9c530ccc7144ee5845a3a0a770c61d0e96176a738ce710be13b7e20283ae9db717f40f94ec98b6e175a763c5cb02c53b1622683f117692e3e2d48b8e9d8712cc2664ebd8666107275dc37f074d3ae619985269d6f18643178562851314cc0db82890a46198c3534e9b8c32195c2654b7996f2148a74bc5b7045a095c72f85d69d233c943014e83851e05e2740c6190c5e159a73ec5a3049939be2db8e6e9cef39f43b74e718cfe2dc2737c2570baa397e31887549cbb059c21b4e5b88b2107a72bc5c70bc11aae355876e986f18bc30c4b8b9716185a5efcbdf074930c62d48b2e985f00fc03741798a6606dc30d8f35050505de0bb81790b4d1936030864c985b025c36b4c2b818e093a614c1dd00dd309e2dc8602984b14d45b947938f261d22611c4b31c9930862688c1d9c96175a60bc2910539305622783f1070e3a42608c4b3099d1f162d48e3305221f12607c291042a3952606c565180718bc3a8475d8eba0bba5fec6a1083d1c0601987008ca70e8c02a865301652fee054812a8daf012c36b4bf9808a008a5fbc4c30b9a169a5d8c0a301cd2ebe33a87730dee198c2a585210b0a18025c3cb871c652e9620884a68e4316643908e98904b38f430047ff882639c2390c7210b92171c2e285af0b3209ec40480cb048e05ec3ff8ba5051a0a3c442885f110e2124116837d031220944464ba5852a09ec438885d0522211c0c08833034606546aa4b73896213324eac37d07c60e9a46cc70d11ab38f476b47ff8c1a09ec3ff88d39dba0ab2435c64b0e19209e2f7881b86fa206a3ffc0cb0b32202439080af0b8e17bc0a7815f0ffe21d4439887906fa0f8c22e8e97074d1ffe2cc827b048e05ec06588090b8e17b414787ff112e212c44d81891dae22743b684b10e1e13323ffc28f0b3209ec123817b101217242e385ed0b5e1ffc4268189115612c4266870d1c7a180c2a888ae8fff209c3ff8866904f0df4147817b045a1ffc412885103122302412c5ed0bd2086e258821a8fff17bc41247218b92171c2e285ef0b5e16643ff828d051e09ec40480cb048e21ac42a888f115a227c116860d06fa1c840a7815f118620961f1845d1dae122c411c6790ee51c860c488cb0bda17a4158820f044e2354469854b09661c842b2481b87c63b5c1d386df0edd2046209844f094d1ffe2e287ff019629023ffc5991d321ffc2e38a4d06fa17244ea85ef015e0e9c36d8e3d1d42171c526859708aa119422e8a5914c6111c218860b0df2103c25347ff8ffe29dc2cc887d101309ec5db47ff87c216643ff8a4107ca0fa45268a630b9e21f42e9844f0186056c124824d0ec22eec13b8a7514620a544858219052225dc0c481e70a2e367a3ffc3e10b2e3a4c43e47f7889a17fa3f4c44d075d1ec62e4850f0c12177a3c8c38f08611e1e04e81228ecb152c301435586de0d52212c5991d31)) (q (ReplayFast.packedGroup 6 0x3b0e2a581ca9cb714f429789c4839b110422c8e5b0d423a820e5c53d0b56072c30e861b20561ccc3278565038644220e5c1cd0e661c3c7658ec303964422888c08f0ac20872823c5ab208d392e2ea8e4b1d85389e38786dd1d8644441d347178a4e3b7a33ec7170cfa389a36cc6d90e193bee77d8730a0bb152c82e511984de143473051178a5e08647968ec297fb16ec1c0846517fa1812219c4150865445634f8c24a227084449350598c1217241379058a22302bc75a510f8b8e0ffc219510d843215927fdc3ff0bc507362598565038a07347fd9108a217031420683b0a21312cc2915107897217042a49105832a1392881c6f70a4144061d485271ea5411e8238616a08b14c482242cb85960bf287fc5ab205543f629384d0a1f70b6477a50f9815e0f841d350f788ea0f6287ac0c30499406621e837f049a13740579018a1e70e447294fd584323f5282ac2150426244a740c21505223a02382c7050eda4152878c2150426245a5dbc277176d398e2898e62a1df084c2b250ed8722169a875c37304263f52874c54b1819439e76986bca1cb09bc75550e3819a43860c6824ca0ab16ec22e90549cc7105413ec27d1cc5405622e901491cf086447350df86e6159a86ecf4709ad436e2a5902482130b9c26d41038212040a86bc21521ad43661088f72a1af084c48c50d58a9616f430050a7897a434281ac119214d2f1e2a08bc69e8b082481a468d82ca13ac3468f44a1a712f426d50d185f240d2867c3470acd40de2a09036a19b150426f4acf888a2b3a4cbc53f0a62265a865c06f027d43262a58562959f110c21f8ace8e4f0ccc3934e5b86fe396a863c5310a7e26c2315c5bd0c5539660748e58a18b084414d50c388a20314860cc2f027d42fe25c85490a4537ce85f8df3090e34ba85fc483090234aa85ecd2d1be212146fb50bb8b6e16d44ef4ed58b6a16dc4fc40b381663b540aa50b98c361bc472250b785860cea391c3330e45270e29889c29e13012c78450b3a16642d659a8533135142ce2968539134d428e85185330a5a271a858c5310a7e27126e7c5330a5a25a26e0c451018a102c1db4c859b9e37041a48c84a15f3dc43014c0d981a1a0a856c54d0ac5209622e83e7104942ae21f8a04a153152c29085850c05429e0a7813aa14b105473050a396be14e44e249c38a6e14fc4e150a1887622ea84fc5470ae54276466853d10ad426e21f8443164913162e684c50b4d42662328459160d425e21f8b1ca12b222421d888aa1270b5460e50919c961752847c541097a140c26b508d8b96169a845c52f0a66214a835c52f20d5422622188c8a10f102c1d85085853a3dbc750508388862302840c443111541fe1088e549f73150c7dc507d913210ec44d507b8a8e083c2bb4c1d8a5e30747a94ef59ea61c5677a8714a0f30dfc83bc37d15f941563009055091141d629d82d917bd41ce21e8441116941c62a885b90c0141be16c8bd2a0db05f4726506b8a66261a834c3770955419e28a84150bc941961be851ca0c7117430050618c961d2282fc4b10b663932827c547209d41767b89024a0b717341324f8188ba3e025efc5ad17bd416628485dea0af172c17c83d4a0ab0dbc2a38570a0a716cc2eb505186de151c2bb504f841e15d27adc2cf1eb5413608c8430a0970f941f48afea09312e42a88520a08f1a7c76f50458a7614fc4db50438a221362820c4450886226a81fc03d00d940f610781f0a077069414d503985a2131a81bc4bd0a0613627abc53b1ead40d62e584f6a0670b2419d503187ca22a2817c5b10b722d4a816c3e5160540ae259852f1ccf399c26650298b961402813c5bb08ca3ca2411c82309111c1e383848a965f16d4597476b8a5e1daa812c5bd0c05408e2e583d4a04312e42d9873d1dfd407e744871e9fcf0ea4293c6690e29108e7f3857f0b02149c37b84229fcf186c5dc86f11fcd407616882c309ad406e1c98022a0330b541d4500f8a0a12f48074f9b8a0a3e6a80bc7330ac540562dc854d0c01404e6128565034a1392806d00d15e140462e383ff07a9403e2e284f6a01b15345754b458a9615445a24f4b8a961544576472786fe3d2c2d88726a0170e4c2d3500988ca2c02803c4590f2540165a58459166d3a1e30784a88e4f3a1c2eb46ef8e4e045214fc6ef053d400e2978c229cf3123473c85da8a5312e42a885289f033b5c4118f80a003143427c4fff8a9638fa5bbcb771c653ee61138fb89ffb12cc7fb4ffb97de13327fcc5b1171d3fde2d88e4c9feb29545cc4f7d8b563df27f9c2050ae53fc62dc81950c553fbe2a88a629fc7152c08d4fc99e82180a7bec52f09662ee2597c3e7165d2e1e2de8b868eb302043ac4709828e1c2231cc0890c71052e1b4814a801302240044289851e0a227a4c08502a93b7e2978fc88e47152c391481182b62042608c02f00cd2e8e1c08ba2884310ec21049a58a6e26922bdc60f0af52ece2268ede975718447be4ba98a5e30425cfc52d1e91275622089d4973b017c2f38063175639cc5d48061173e08045ce82051766166c2c98fe287f7182c1fd4fed81862eba7f5c06f1fd3006c19d4fe78b16108a7f2c02106753f8e271850101bd3d461b984889c8f05747a841d59c8e07527f0c3f3075d3f7e34981d49fbb10041eb4fdb82fa14f45b942a5854a05827ecc16b0345) (ReplayFast.packedGroup 6 0x6247c54d458a8a136269fd17d004530fe2db8c3f1cbe1a0a61fc19523bd30ee69f8c3f187534fe69f81a9034e351269fcd3f0356354a0ddc049010e06ea752c5cf1d493e0e2f38f829f1311647c446e786fa16ec76b845d07c61b9a059c093028a02ca36cc43d06fe12cc16c8fb106661b62912c22d05053f861c08ebc9e4b11441da4e19870e3f8267bc06100be33da703c52d1c0e198c29090a90afe3c92703c7710c3215f430146338c6638aa6b3cd671c0e138c70c419986d60ad40cc4c03980615a2015c02b00a9009e0138066a447025c06d5221812e047290fc42d0671029e05380e6a43b018402f8c669b37151426b4d17993a345c6ce8d951b360e8c2438926a17b182c256411f811a047a6f9cdf32179486e433883d032a230a90cc4bd0a0a136217ec2c905f9485e1a29215846a09ac0208248869f0d3c0ec4f998a9a3e4c10c87711f321dd2909c2d106ca42dc26d521186da0d8424442598096013412c520f8a8607c27fdc5c71ff548368bb8023017209228c7c235231d482e065840b076518062d985510c010b462d0836505a20cea355c6ab0c0948262f3844b17d5481e2d2859907b148160688bdaa407152c80b8f8ca403197c3b851ff87260f6a612cf931da230928fec41122b547ee1358eaaa3f309ac3a142af844e18441575199808a46628c7c26d231d47de305840f0bb9476e1f291db0bb547d62718dc8a3e714ec5ab417582ea068a8dec029012a021408e91bd00a947c61b4872ca3df0d741df872ca3db0d8c15d82ee9e93120c0a38f488147028c7d546538052194a7dec4491f793b3e767819ca3d73dbc8c5438381260e0c1e44f5188863d42843c451018a421a8f4c40b17b5479e1718bc68e0f11041f487069807300c2eb51e5877a0efc70851e3987a138c62551e1845614728efc22d04a947762a18611044e15ca8edc74b0dba3dd28ecc54d1f26404e25885350eda1dbc3b8870f0d4618bc80951d7834a15928eac2130a7230328e9ce3d1f2546d617187d4a27708647a1400986ba0022885c52f22754426228910aa0fb14bc8844e478c26391a839d07320f93d4e2978f529023182c4084c11810230424d2c4431349452e225914a9d3b15148da47d588921f5271dc5c91c75189602586248d8f050c74e46bf80be1afa005c04b0015066627186c703311d760a291928d5b00b402a4005801239ac3568013000a1d72616c05f18593a8e01c8ea2a3a345dc40451cf8b5618727eac43f0c2d23e67ea88f8a39b086472a51cb82f613428e4c4071f8d471e298853716bd088611081f6a38b1164750517da2ea45f28e1c5970b3202b28e0c43f088a2a028dfc5a30b2a098a8deceef0c6d44f62d8913ca377115425351b98b9a13f28b6c2e922d946de2988b2f88862cba8dac4c1030613628b8d09922e22c928d9c33d00a546c62609042a1db0e441694d498b9e43b262dcd4918b6069c6b551af844607da6a0c18d1a812fde11a8bf6a35b06dc0e851ab818a3cea143c1b502320a1a0e1c1c3053546a6170838b0769469e2c48604a017172c80551a5888a110c57050438a82410a8d1c0c3028146862f391751ea9467e220848ca33b11543c8514b8242452a7aac38f1ea9466e0db828282db05b40df51998586008a8cbc27722b94656493819515b5464e04980daa323089c0fb51878b3e2eda879c51f03793d9e7b38052a18b43148c341cf8522073a862d17d21e5363614890c498a331446c681a91abd44f62dd913ca31f038c7578207179946361e18c2ca3170a3414e5189851a2dc28c3c2351ea946161478b70a303112c8c0518381c2043a8c0c39702420cec1b25077a25e41dc56b4d419ca645dc6a04e778b9a45d42d34d41817a0922621c5bd1cee3a82160c2c122ed30e66218c391a8234f20e7c211039d45fe13280a70b4d45f62e7900aa2f713642d184bf098209348bcc0bd004545de11b823900453b862d48ee0a2eb08ec8ba50218b5240828b4c38f22a5310e8b48c42a2eb08f401151739b6a121c690517188ba2bf28b7c45522a53d0614686051e820a1a8b6c2e1018a45ae060824d046e008a8b4c1ab034a30f25bbc28d16ed459e068824ea2cb11743c9516398aa36440d48d629743113c5d05161825604fa8afc18903ed3abe2e78eaea2bb030c127515b82b612928acc27b049d310e6a88d411885455e6dc841b19fd455609b85fe97bb1a743b740a1889e2f7204fc09f0142169a89ac5b122693e5e2288f970761454e2258334a2a308b473ac1951ce9453e10c8f72a29b252c0ca8b46a2970e5c21851498a6e30c28a3c537228b111472a4ee98b520f9477451438a6e2e3a8a0c2eb064d424e84983b6a27f2ec4087513d8b722c5289dc4b30a4144e621f8ad4977710445dd513787f22eea80bc70f202d44d62dd85bd14053ace2e2860b081e3aca899cf251f2544c621f844515ad3a1e22a8e86a25f0dfc1c08acca25b111456c512b88a20ec283fc29120fd1bde37b8e44a25312e4291512787ce2b12597c5a9165d449622c85bd1d421db479482a30b02390a85cc43f2171448e2e585a71f77130c7dd5121898a008a88fc5b720d91b9e37383c8a0db12cc297906c93230f9c1f48990a23b0b541db50d985224362725c52f1c95446e1f98bb48dc710dc3715065a0ca1c32846c6930d6140ae1c884c32119)))) (q (q (q (ReplayFast.packedGroup 6 0x48c1b252db88b22e2296cc0bb0192008a911c143244541be29d906e9e6f16e479b41638b96058a8dec14323792db60168b6ca4db02349364745811a1d12831c5bb20c52f4e2998bd29fc310fc7f041bb80c206ea1d9c40b07650e1630983849f0718447c145e384ea178a870c35d0e59034e06990e0a51f172c947474180fe1d0296bc227241d47c61dd91f0978b0fcc5e251918a86464290ec12d254545fe02e921ca24b10ec8924f018b5a3c022aac5ad0aa908f611e917ea35f150c8d750fb8a5e43ea888c3612221411e29d9046a15314b48544e818a723a02875c53f21d53bd62978ef49f2f03147cb4f55851a0a125bec5e71ea913162218b7c847708ec26252c3885a11c2911c08102a9446e0a49222804f071c0134fd38b2e3f4a807c60d25853ad675a84d09703110c16c83e917013e46065911a9cf3110c29d861c9783102c5e04299853239e2246c44309190b362a182cc9ef31a7412a4f658a1e3de2383c45d1e5108ce1198f908793171480782091ec90e0e06a83de84ff0df42da83e908821754383874b0e921d4c36e86e50cf249647ba83c90706122401981450162023432a827e9e4f143479352d58712421a1d9c0c905ca0eca5b2c53716c92e2e2d68b8aa5a716ec7a18f6f0c093b7671d80e6972f184c76e8b96875f0b741d752d1880e3a4a73fc44f1cfd46d620291b4a0df1114837510585f2172c1c383d4870b113c1c2455f8abe0a6a3f4c54d0c8b12c488244a389461fa22abc6450aad429628690a4a503184494052cf8a0a3de2966d2cd16ba15445af52cd8a9615345ad52cb8b960f6a964c52f0a7a262a8b9c26d241a031c7554f3789723cda796c2131e59405e29a854b202e3d4a77dcefb0ac51a2603086889cb345cc6db44a38946396425344e58a9a3e4c90084e4a58f143c96342639de6098a963c54109b14b161378742a58709e4960c2470b32178237bc3330dee148295fc54d16c94af646a86daa57712c494950c5846a431295cc0c3022d4ade116873ca56b05ec3a152b38e6a1a8c8824f8187c63e02958cee10bb62e243aa847f0d0e462a894c551225149d693a84f8a55f0f8c1d252ad888a3ca2002c35d00092f9e0a281548b2312c42df859090e321c4424828d108d21c6148828f10e11ba62d68be68d2b033405e8fba80eb0fac37486951dd619cc177807b00ea0552917c36909060eec177922f07d51af635e863705de01d402a40b7874602da5b6cf4916da3d7a955c0950ca54aa6020803d027d4a9e0db90bea2030b648805121846a2fdc8904f838a863e0a952cb7b03122e9a951c09d02494a861158eb4a4ff06245f0c5fd24fe2f84126529f872e0e54729529da2ee3d9c2d341638802058a4d1c53f0a76268a94dc53f1355424684884d0a5330fa46185297803a005c0c74f2d8a7215347968fda96cb0dcc2b1493f927e12cc49d41a79ada352c0d38c5c8bc710542e485e28363175c5b281b0a52b45dc1264e7d9cfa136a949c2d91f6143862d290e0821312f42838108a42b48548fc5291830e0334126528b81c60ff4757819f251a4a2c1c882fb07b54a361368742a51709b4946928aa51f130c17d84f6a51b010401c8112a517008c05c8bae9d5f08d41368eaea5130be47b25287851a21da942c5f905552c7e57c845d163d4a0e2cb85a504c54a0611382aaa4ff0b8417483ad875a45aa93ec239017a2f3a85fc52d217d49ee17183b30b422f1a5d3c54509b91ace5d386b28dff025c37f4283836e08b41478282975b461408c8bad1711472e16a91caa4f30f941d2c37d05b211141d250cb802e02f48655277830e034c12652758b461654130527381163c82938c5fb028149be1f383e914fd493615d924ca4db0d740a283bf24da003c92f526d828a0efc005526b885a11e21a0c42d068146361b4918ca4d302a4055926789e213d42d3526586d6138c1784f5f810a0152005c00b05dd18ce146863297f30d7c7af42c5858a2fe2931c1e7185d418655483e91509414e82990610962139a5e6d175179949867e28b529f8705141df80dc8e8b0d747e1466d829239ac336862301b61d1408e4f5d81120dd47ae8054a4bf1b5c0058d4780260bba62acd471ac6069c62a525d8a7e075a85cc5312171496e227815b1775092e136824a82f30a3411681789dd316d4774448d86e6123292cc37d07ca0e9a742ce331d0a38aa3fbc60f0fed495e1718e18853f0a3414f5103866614c4881841ca4ab09ec7fd52538bce111c2ff52518b32168c27b4c0f8a72303a7ebc5991fad493e2238364a49b3c7c178524b871e0af2924c54b23a9491e2cc824683ef150c5f541f583ea07e40fb5245a1223d4a921c8a508822322920c441113948fe43b843d10e548f622188789643110c21f8b20a47701b40fa50a1a142231291cc52d186148de25185fd0ae148d616c8f52a4670fe423784a2a463024c0a680da984314d46104f4f8a760d647a784d0a45f3bac3744011802247b21c2c15d094d00561c28014a45b12c474d46ad81121ab27a6c53b1e9940a617c90289da31d947688f8ca20b1704882522b841207ec2b9501da03a0cea3d8c26f0f6148a604e8faaa07b0a34715829b036a40f2913c28d1ca905ce0b98246a35b05f47c64429859e10a41a04bd3851e46b25c0cbd3170145f610385009cbf08dc1234d538a8a) (ReplayFast.packedGroup 6 0x81c0fd8277194e092490680d902b216943ab82d308620cf2178c08f05e2334c66c8caf02963342033c03902d61b5c36a813f1986081c0fd84ed0a1a142c191832100ce09dc1558ca704920364309815908ee16943ab843118211b56716920a80cf00e40b5813f198613a418883210dae331c03386d5020a2c3623c84aa8dab05ac124920d0b4a0cf41694067998e11ec0b58207007208040fd813f09da13a427784e106220c842f38cb9072e169c94e823f0eae0acc39d8cbb0daa0bc462f8cad196a019c64b46d5993231846578067196d0bc60478361161a1b5478f82f11981331e01c816b027e330c0fd84ed09d2143428584ef06460c8460885e719720584088823f198b169c1cbc3971a49330e0b18391203532f60ad844f027530462388cd719aa32f46088cda997305ac01c81fb027e13b4274850d0a1613bc19183211a5a0414650815b0b4a058c6618cb9198e30446624ccb999232ec6658c11199d34b622585e7022204ec11f81210b4e34961ca8022827f00e427484ef06460c4436b80f1040e03ac07b8baf049208040fd85a5014a45dc07390ed07aa04fc39d8427867a109c216813a9a0738c48398e59169243fc59f4cff87d224aa5fbc8c9107a219c2db81b0827f04fc3ab8c9f1ae233fc6c1806718fd0b3e1678bf699bf0bdc7b38cde99fb08649694cdf85ee49a40114cb1840207ca055c01f01564a7236bc31d0dad32ae1f283e9125d329e13b82a899430414778435b86ba0d841ad8e088c9b2a6449a8a0121b2267a2abcd2d1bf6332c1b0808d009605146508e051af6193428f855699430514025808d1bda35e492692f6990749b46d24c4f8956493c23c491d9242247c489891d122a0f942a58dfa980f446c68446e392b623cc10a89208daf08243718baf0dc61b5c7ec8c07060a49441244c118ac213aa603c20701ee3332586c3610ac20dd236bc6d7040e34c40828dba8daf0c1418d86d7040e37e49368de88daf0514371831b060a0c5c6538e1b1c1a024c1df820103f635fc6d3820900c2022c36b836b1c411b8e371831b060a0c5c10380eb01fe33346e48df524da37e2371c0fb01fe3492368c43f097215248814643888620f2275ce35169a2c6c1f18af4886f2cfc22e8b0c8697059c0de42c1a4da33f210fc21f0292051466f421f9956050c658416f872e02b2086c3bd2235020e1a583430a4101ae22288a480cf00bc04181c7086d0136650810d05821d6c68180951d56093c124816f047201ac6c58f3303b607ec6418d731aba00bc0b3804d09d6019c627821f0566008c0228dbf056a371c07383d10ca6374a10fc09500be1b8a033cca1058204343ad8d0300be0254127824900d6362c7998c8303f635740ed8d7302ce0134033823902de16642d28c0700723a8c07c856f0566374c7a3821f1b7d13ae04086d080cf00bc0e0818722ee0acc275864300ce3044368c07f0da101ae124824f058204343ad8d03194236d40358187040e45dc6ae82b31cba3734043808b0da31b446274e5d821a3284017903f1905373602681c1012a017c21b8c8303c235cc0b386e28da303c46914437812a1b42035c2c11b6a093c650810d0eb6340c04a806b0406320c6b9802f0106071c36842c1821a0b0481f824e8583397497d8c831ae6071c0418ca1005e330c04986d080d70434035413fa5fe04e2086cdb5021a092411c824f058e0b0409f42c782720504225812a827f3aac14a410d827e0432160c72f040e09242d18599007a056415886110c1a082c8bb80590312375428b82f70a0104fe650824f049203c466181070126374c1608c83027e00bc0e080b10ca2195477c864300ce01cc8c983bf1b8e0c446ea42c1820e374c0788cc30126012c11c816f007204bc0118d0305661d340f08d73043e36fc8cc82c11b9a371c1df91ed1cda446a10fc05f00661c04328843725f2059c6ae410d989e04346508029049208e4127816f1d560b1c5d8812f01ea0ee46418dd30e8218d431b8eeb1da602dc6df9199008a0b0497e8dcc821b328462780291986024c058821f0c764be46ae810d1cbb36d40fe8d8a858f3284681809500be00a402482490472093c0b780b10ca20b1c03f80871906362c01e81fb03b6008c6ae8d7305663972163cca10052340c04a80b1043e0b1a97ed1ed1b8d04fe1248239049e04fc9808ca1190605bc2d192fd0282112c5fd52fd8072063c7a38159178e4bf41148d8a827f320c124824f02de328409c813f01e217f42fd8cc30072063c0ac92fd1b1608a4981c5111cc94c0666180f125ff3d8c75f52fd8126020c01780b10caa190c03381c71ae64bee1018db4a5f3081c6da52f780c23c82977c5450a224bbc74e8f469cb7396c4dd853316ad4bd629b861aa5e716e422c86048e7f1cfc8a84e439e7e0a8c142858f1c853a2674484209d773aec3a54f8b8a0e3e2a978c53115e1469e37d86750cfe1dcc8d352efa5de135a976c5cf25d94bbe5bd818b09bd437674e90dc9de73bcc33952ed87b64a0e94182071fa52f368ba8bcc9de73c1488d4bcd8b9e3bcc5e651bb829e46ea75dc6dd1d754bae30d8f291e6a16247aa51a7a34e3d52829c5b320a54ba671e8c269b7b36d46c185611b794b9e442844111154b96543855115114b8e22a80d518854b866f9830b021d4b7e2cc83daa5bb0c4c17f8c448247)) (q (ReplayFast.packedGroup 6 0xf0c00580dd011e02343328d1d047e346206cc0d9011e13d206cc35f029a012c2788d0d05823384676856100c22fe2048cdd71b16371c1b6814d0786002c06e8071011619947828d370d8a139a007c49d06220c8405280ff027e03ec03386d702d60d6c06c81fb1fb208041038091001e362c0458d22843f030c3c3400f843e371c6e9836b077e002e92f800f0015087e0a28d2a812303fc06a92ed2506151c07d803906c201cc0a2821f012234bc04e8479885a04aa1b0c0ff01f60d841bac08f011a34521b0c0ff01f6035497680c306c20944278804b0e761e1c8bf82c10d161584369837508f611dc6718d0f0e8a342a06cc0390dae019c052849d09de13a40b580c304861cec06a80d901fe330c1788479190913c602f8f0881b302940b58039093a090c27484ef01b10d6e24e8311064204fc05280fb00ce1b5c1ad84ef09d213b406182430e7613c46198e1f1c0232442d383490852384a278c4f10c4a49b4701834d192518966ff834d191d13c669a834d18e50d6e24e83110642029407f813f01f6019c06a86d7007205ac0fd8fd90402081c104928325da375c3308ddd011e094407f809106b60274095842d1a7649b4708435b811e035410f835b09e20d746e544f18096189479080971e0a34347e18ce486b7018402f8cf8812303fc06a91bf04a20b4c1ad80230122027410f8c4f0c4a11dc2784661980e36aa326c2f1254513d60468d1a89e3018402f8cf489cf012c1b583bf0e5a49cc69942c199f60b0466e449d814a03fc1038dba847f1b148f841b18a96381a09fc101014903de32584e68157173c1ed8c450b3a169407b40a598c2029413b80a502d61b5c05581fb027e0dbc11f8207020a019c06a803903620824085827b198615d4192849d09ea13c417884790c9a4b84557464da5c2252c5838a69169a45c467e462d842208644e344f78b5616b457441b1814a042c0d844ad80c201740318c7c836306c405582071bf106c609f836f014a05ac36b80ab047e081c01c83e1064a0bdc7b39267072e0294103806701aa041401c816b0dae02ac09f836f07c20c9466f821f05f2127425683450382012c0bd819100a213dc09d813908a2079c136847325c23b540d88d170f2e444408d44f78dae02ac09f836f07c20c9417c849d0ba60294103810500ce03540bd819100a209b423892e117ed12b62e9813f06de029436b80ab020a05ec0c880511e2e423c0c4852b0bfa1d340a084ad064a0edc24e82f909ee13ac136837317ed13de82088711dc112b608580a4893b04fc1b780a50dae02ac11f810500720c94252849d24ce10ac25685fd089e3c5c39d834503f632c2256c6d7027e0dbc0528105007212b409d81fb0bf23c5c1a2873b19610c8e20281ad889a0eda09fc0a502d61b5c055820700ce035401c817b021609dc13d820103f6330c36a8323061606b4847837708ee0d142a181f300ca13dc316813f1522193453f462d89ee04fc3168a49147219361f48df88c5b0a343168ac3158a2b2422190fe8c5b0a342d48557051a2bfc8258b0b1c7e35e428c92b08aaf111416c8f4c89ef469409f8acd14a62a6c5878b19051a411a0d6c323061600e40b586d70156029413686d500ce0354661820703f609ec13b810b020a06440288557035a13dc89a862d027e1154302876f0d3a193451b91df13d1193632682191222477c47e464d944a477c53e462d9f5204fa27bcd9d077e365a0d6c17b032213dc89a862d035a245449189030b5a111429b9226835b06b40d886811406294c34c91de8c5b2a6449a8a511e8618b40d644f7841205ec0c884f7226a19345aa8acb1532294458d8445051a2e3a326c6611262248c49b82d9184113de0bd8f17097a06242fc85fd09ee2e942d784550c9a198448e821511c9198610c81b11535155e1bc8323807205ac36b80ab014a019c06a8cc3021608fc103832509ea13c466f82f11be211e42ab83bd1c3903de6a48d3e815702940b58039047e13b4274850b0a1a13bc19183110642081c082806701aa1b5c0fd8cc30daa0bc423c84ab015603dc5868661180e47940478deb24da0d746168ce4980f320c68f466189d615846038df3193a19846ca4c07877e0ef46d14b0d8aae0efc1de8e0a8aaf301c32e8ed3194a024c3808de2815702ac09540f789da13bc052820702d600e403380d5198608fc27482f108f20c8408281fb04020c8c18884e11be203dc69c8d111b56383c711808b00be463207bc32301aa0cf42ab85611b39029605282490b4a13b4188832100ce035436b83230a1607ec1038163241603da09fc13f07860ef46f2413f9bce0efc6fb40f7993e36dc6d78dbd1b620efc1d18aca814b00e4124820918bd019e0b5803900ce2c3407580f7027e09240528235241a082494780e698c32ebc7ec4c5fa4a2304617b9176961b019c1038ccc8eaf0824928413f9fb203ac5d7406780ce3f645d7820701d603fc65f40d985e20cf2033c13f007205ac27684e90a1a142c277832306421b5c0fd820719861b5403380fb048603641788b0d18210bc62f38cc481b311543ab4067807205ac36b86d5027e330c276820703f613a4286850b09c20c8c188832100ce115406c82f119421d5e2558cca85e30c8c190803922ee08fc159811105e2056c66542f182c21d5c23d8cc905e232ea06cc45502d6) (ReplayFast.packedGroup 6 0x425a784c33b02453b565678ee09b933b5470e4dc79b9211146e344efa39613ba1cfc5a9096630741cf851c9e0705ec7254efd85f6140277ac43b116d3bc62218a0e9dd31db43b24ed59fc6387a75ec43f1175346617282dd1a3134d62d48617171e1a7c2c285b50b6e132c4fd48339a6a20ca74dc87b051e214a73dce7b10f53a3e440828f10b139ee146888c9c8f111422189269ae703445628f25031a35ca71fc5511c7d0e167238313070939761f99104821306340844c1198220d82716c6131e15389e21f883a9c47111444f4e1f888a228266ec44519b9387622288a29c3714c458b4e1385f212f47a28d969c23114406883b505ca0b748b58181075f38b41d74e0f819609321d7c40b0762102c1d792d89c17295c22b8a4a9c130fa41f38ac89c0f4bbc0c48dff131302e4126497793120a4414689769c0b35fc6184289845a0a224c3c445147d25d64ba89869c072aa42208a849c03111444e4cd9a09633626c4c5b31b112c7e58f8459201137fe2d18237047237ee7a38bc69bef0dfc75e4df5888644b26f9cce5111921f642a828f10f937c641a8291105d27c650883e913e137b61c78791066a1d6c81983d69bd70a3c5164de981a213bc1248de785ca0b748bb4de5a302394a6f1c44513b9374e221844513d92e06509844113e50336123824f019a45da4e4cb810499257e5c09177049125764af8291051a25724afc9c9051e257a6e6c4451109371e6e3897e9b9338cc3aa86871c7e413c14d4dc7944e0a0c5444dbf819647a26ded2c920d62aca6ddd08b213936ae06391769b4f110c43348c5888623126d2c44510c1368e22288369b2f172c9444d8b86c203848914d898b6a16dc4fe4d7f8a7e14c44de43f188de0fc26bdc2051a17342c0f84d79889a3e426b9c1851c592b0e22880d123522b0c1d8838d1ca535260918bda9a7f10fc45e4a35887e22da4d6c443135927662218a6092f72764146829112f527664c6828f146925a64b4828f13b134ee0ad8c2f0ec134e622a836f22b52ab65a48aad142a26cc6998a669a6f10fc4f5457184ee483227dc57105fe13ea69ac28f105d25d6146829112e934ce0db8e849a63184411282aa99af080466b4d2f8a6e4bc201ec03d00820502696cf710ec91da62a287689a57110c2228ada9a4b11142218ade9a3338b468c4d23803e45ca68fc33b0e9d34762a2915e99ff33fc4a446d5830a063436a4d1b8a8a437266bc1fb03e132ae6558cd69a334b648e44575a5ba15d268bc2e31b8128e651c83e7147915662e685591a2b068427c4d11a4de2a441f28a829a1f431c1f489969a1b40c444d4d0ba07e07ca67ec5a319f9340e04d824c99fb16541314cfb9ca612fc8624cf5a3ba082c9404ce58522214a518c37d20e9261e4c3828f145d26264c4828f1461338e010801b031d33860af8bba99bf03a412f412387121124091809d06c9337621f889899b7169c2fb83b0846724144818233120d33668938ad899af248c1f3892699ab0a444b94cd39faa2262668c5b10876116473d45738bfa17ec2b94ccf88ba09fa055c0e5015533360578bae999708447a14cc9887a22da663c5cd03fa07fc93a4cc5872e4482660c765156532ee29c8215244d1aee11a8baf04da1aec1234cb9a04a41ec14d4cb78722448a65ac54b16c9128e36591bb1e510fc61c3844d1d8a0fc42514cb184b63caa657c53b1ff132b6797911a989f183c6274ca59c7a3cd4750845519322dc2650c4591ef5326608c8fbc992f11647a84c938c263bf2648cfa30d492e5e13b815d82ba2e5a647c0af17a105de0bb81be990b16ac74d423387ce08ca641c26d18e5092e065824a98e7032c75543b5876a10641c6838b030e1282630c1b70c65317e1148d90989f114496880c5080e056c253842b027519f60be8fdb042219f2119c457046530ce2988ee88e2b111416c84f50b0a161c38a8fb098433aa487c90e4980f08b478a4bf9851e466a5fbc37d1de92fd61478b8e97bb032c1da4ba587ee2f6a293d2930a4e0e925c8c0cb17b52e06066917896cf0df45c54b0d8312151478942ad84ee184c1564aff8b4a4b7a565c8d50e91106620c824c958b03445b785a51e492b0e0688b6f0b4a0ec24cdc6111dcd264618f8d62923b09342d28fc6915311245b34757823246223a2c35d05dd10662d283b4802b106400a41c38522070c71546d78a622e3a369c5b7171d1a0620586619d2616945b746258baa41bc3a545dd8a8a028227ec07300a913d629d8b8089e314ec91644ef81a23c0c79244ed8b8a1782274c3770aed139e2978e26893b032c79d4399851e216a1b0c5a30b321d5c27e435b9d1e169413b835b06c10dd629f8ee086c30ecc90682dd0da90d6e11b8e8e8583144c17184090bba17e42fd8bf4848711441db40838a92020c2b1423f8b2a165c2048b90827f04fc0d1421f881649ea0b5cc3f12c904fe260816b09b103764c8899b07ca264a06cc8b508ca22a2052c51f1b110246223844d0731019e59684591681003e5ee8ea08017081c100849d0642029407d800f08aa12ac188806701fe04fc01c816b02f6024427785070a1613a427680cb0186090c0fd82f11b6a0aa40058d031b9615846c3400b86be05341e183750015024624e831100ce003c0a68321014a03fc09f80fb0dae07ec7ec820904a2087c048835f01b2))) (q (q (ReplayFast.packedGroup 6 0x47241c6838b1c52394c48e4e298196101c24e8deb146a0c8c672d04519ca2e3a6f5c44d080e032c0ad814102760c8c68cc74d227d2f062db8d191a2e030436b8d19019610e45e04419a3521064174916a8183032c0604c4d989a292a68ccd19019616dc2eb874b054636fc2058da91156230471488b69b5316a44478e4a9a3316dc0dc4c4d9dae29820dcc0cb0bae1d2c3878dbf08163704843866105aa0b74022838d183a3c2c0118a81037131066e486d2977716dc2eb8ef70b5214c47ea86d3088622d24d6cc4d18ae147c62048938112015214cc3730532300a41ac9d91a6626b20dcd0450131054e0a981b91776346406985b70bae1d4432f8411106921260c48f6b048e0b7c1739176906b221c4428893106a087c1f285071aa6212411482131b51034e203844d01963f1c8d4838d01a6394c8b54d19837233045dd498da4b20b54057898d174d1fde0658fc70b3a1fda660c5410c1e0ddc9814bbb9776054c4464bbb8b6e12cc2978e4d02f6175c3a58bbb02a616a4660824d04561cf468c88869983054c44385b7177602bc0a985d70e961b746e69259198134661be8cc18a5e37347e78b8e977706e40a98407019611341db85b7177530ce0c082c497770b5460e888c9503060494a498d8b462f3a060c87124fe06240608bcf23520ba48bb41b99502054c4c68d111776221c97385b70bae1d4432f874b0dba30cc0dc86dd25ce30cc717888b106a43ac4244c33831230cc5e785a304724602619c0af018e02e492c90dc97774b9c2db8e07156314c4558498d9502054c2db8dbf224e032484a898d156321c45c74a8182a616dc46a8d1125ce2a02556c19520a52a062eb87490e9616a4443888d09ce221246ac5d70e960a8c38785a90196102c6df915b1f1a223e95082da843f20d44499107111d032610f91e7019202ec5bd42db89661c3c39e8f5306f63c6a0a9c15314560b6a22fc0c3089e056c0a0841111a90b6e2db845f02a6113c0ad8bbb0bae1d243a5844505b50c8e1918d1903022472515c44f130b056c20880c3028204ec5d888d5821e46343a64457889e03145e042db82a61c3c15184570b6e16a416d83e5246a2a4a16dc2db1c7a139c255ccc11569117e0a985b70bae1d2c38782a308ae2a142db85d70e961c3c7c6817b1ea60b542598a7f0ea2197c227815b0b522eec2088a8b018604ec5d8810f00b6093448985a50456168c8bb91070e7a2a1c1c082f715020b4c1b0842d064212aa22bc44f02b64b4406284071e760dec09d824302320b547a98e45153d0b6e8378a9282a723548af8d1102a62a0c5488c330b6e17543a586dd0bde4964057918d04ff37ac4c241538b6e457c0a9827f0a623f3213fd1b714fd054e46a85b722be34442ea87510cbe030c8bc918d22da46342f688e10bde17543a586dd1eea0df413f82d505b6115422f84571562054c515828f1305054e0c685d50ea619e43a58697208e4a7c5bd9153178e0cbc556848d098a43ac0a94ab1849a39f4115850720422ac28c6c18924fa2f3c2d19181846e45ee7a38ba6a2f3289c0c4927d21ba01a402d82e7008d43762a28b7b25de437454589130a0e441c54348d5a2be23542db8d1115061894554516d94520a3c4c048d5a2be344446a8a85199e2a4a46ac5b70baa1d2c3a488d520df41bc53f515f8b6e3bfc6e082d525aa1c3c1518f5322bd459e2ea874b054603142058bdb04860b54922915f9a2e456e5548a931c522a7a896c22b1c1d449e0c482e301813ece2f384471f65448647781c312192b9629d8ae489df13bc8b35111a2ee091a7e0c211133d23fe109898091c3246448988e111fe0a3c7e64aad951625ec5564e138a0e384a78ac6251e2938160ca8f3685c30b848bb4ab192ee34ac70240cf851a0a4446f40bf819e02fc5bd4a3f8a6228fc14686d292db06a46c142b98a162ac201acda302fa3f0200ac5b7248a38cc3a585a909661cf415c86251c661d2c7658afb0b6e49147258035096614bc51386d3002a391c0be896ca20b44140be862512fd44163128912a207110c56e510194662e3a742c62514d92636299852d13192ab64c68aad0a663f320dccb8f247214cc4c6409992ea2e3a00ace330e921a643a58f3f0b6e16a411691891d0a06e495b82590132005287fc5310da525be2a284d90b46429a3e2c7c51dc20a344b750fb88861b4a87cc2911095429e871917aa13b49f4977508b9faa2192839c28d10b941ae1488844a09f14fc4bc40c181824a945d385a324ed331e0fd8cc68e2b0fa438a402780fe009a002c085000935ce8b68d72a097141c8534d978a0e365a73fc6131cfd08fe289823ea08f007c8c044f78b5213da818c5cb2515406e2d58616853317bc14c50098a7644027e6c441253119b604b866c879314141e446f78a621bda05bc033016d16462d585909f87183c91b4fbd8a6a480a7d4c44521f53e8e22290469a8335040664f7b888627e2686cd0d07d20f9c44b487390e60a3c4254f7190ae0a3c43f4f679f9a21d2513cf4d12fe0a3c5134f4d85220a344b644e789660df48f084e694673d144c5828f14653d16148828d12f12fde5fb90bb0c4a22125fbc4c90bde0a444268fc117ee212a799c8910522215a797c6251f9d3cae521828d15113c56522828d15153c4e146887e9dfb172c2d18efd22ed3c2e5908f530886) (ReplayFast.packedGroup 6 0x58c2d380e11f750ae671f8a6a843f14c422286d2813316dc10f8531013242044388c30813314c401a85b71d2a17543a58099186205fc2218a82813316dc10f80351d2a14c404c88e10baa1d4432f813f12f6441c7098976827f15042008e130a2225dc0ca813f1ad5087e15c8099006a16dc2ea87510cbe381c709821e85730b5c04c417f8b52111430e4153950614c42218b8e813300d42db80991b7a054c554844312ea30c20a9c5b702a64204438805682a716dc74a91051c9502662db80992102015c04c80351cf616dc2ea874b1c9605ec79783f705b5026601a85b71d2a02640a98e0300ad054e01a85b7248a392c023c2d502f6011a04cc0350b6e030401a8401123616dc2ea87491c7a12ac5178295187e0ae46fc40478802030c8ae90f5008e16942cc85a301324a52060c5d50e961c3c2f680c30966132c7c682d502f6457487a85a50b32168c2008099252a011e034805b008d026617a83db07aa0b4c079842680af14c461840358a62054c01a817f07c2030422f805701a608c462080990da508c614890f907ca2132060c17f006a16dc0a985d70e963cfc06080dd1a1e0a447ca86d3088a28e2060c057006a0f840658bdb158603045dd405782fe00d41f085b702a6175c3a580570716117c118810b0dae3802118c70f0461117e0ad844f01861d8468c813a8717032c714844d2125015e822805719b2037488f8caa80af0f842db85d70e9616a406580571ec212cc4478e4c80af0f842db805708be19820bfc03507160f940bf85b70bae1d4432f82d71c0e15140c488b110723e2c88388ac871705fc2db85d70ea2197c16b8e07224e15140c4856c85af030c8c6417f806a0f842db81530bae1d2c387817f16aa0b5c1c584e7046216dc2eb87491c7a436c45144e781962474714845f82f6308a1c5c2d702fe00d42db81530bae1d2471e874b1e7e030c6f58cbd023246241c083e521b629421c0d0db14890b5e01a83e10b6e0e2c21c82d709ce3d8216bc035071617bc0bf83e10b6e054c2eb87550d0e030c02b8c1d05aa090c65585d91c6905fe0e0803507c2054c2a1845f1f66496c3fb8cdd02fe0a3487f417f8b6e175c3a5870f02fe08c61f29235115505fe2db85d70e963b2c3a485a90a621e0444b889d106e22642598c1d1c9a05fc1c0833305ae08c428e445f806a0f842db838b0872117c84184e7a0823074065911c88bf00d41c584450bd60f842db81530bae1d54343874b1e7e030c02b84b3183a393416a817b048640f451c438b806a0f842db85d70e960e2c7b0852f096639340bd8d0d05b716a4065912d05b50e2e01a83e10b6e054c2eb874b0e1e030c02b852f096630745c782d5051a090c9498a3880af16dc0dc8cd8806b054c22f8057006a16dc2eb87550d0e0e2c7ff8d8d10810e2e7ff88588133183c21c8cdd0bce3b9a01ac03519820262085c99721f22e3a01ac45f0716139c02b85b71c02491401a8e4a80af117c1c5815300ae042c6e485b70bae1d2c79f85450eaa1a1c0c4903d0dba15dc24588748aef15140c485b70bae1d4432f856d914620dc8838f8b113d042e70380578132139c02b845f0716372202bc4390c1e3e3c14a8c011832042c02b44e788be0e2c2738576846308c42b6445f8132056c061844f02762ec422f81530b6e175c3a58f3f0132056c061844f027604648c4838b0e9220d44c38e4b02f643d492d822b073e1cf241ac1530b6e175c3a58f3f0132056c061844f027604648c4853107162e3c2eb87491c7a496c3b287c59e2a29ba39ecfff1489122e0c4848a8daf20dc88f884a8ae7392c0bd903c89cf16dc2eb87490e9616a429786d31f9e139c7b342338bde176204cc38b0b6e02641199041156241042db85d70e961b7436b81891f9e3d9c245c98d1ee908ce04c838b0b6e054c2eb87550d0e08cc2b985310da63b547239047091616dc2eb874b1e7e14446ff829521c6371c5bd8df906262f1a2b9c23302a617b42f787c505220a342db85d70e9238f476b89728467030c8c680998716054c2db8233208a00548208ce517ee2e3a00ad0450b6e005441a8098802b030c2db85d70e9616a42598e4b02f6093411580150e7a0df47a686d31c8e447c597899284670e2c2db8233208215cc2bbce7b21fd15ce2978f2f171d08ce1c585b702a6175c3a58f3f018608cc2b9857723122ddc08c814f02761a3621c90fe8aef276487f4573818616dc2eb87550d0e1d2c765852f1c962e3c76a817b1c8e09345e0848b8bb23492119c5b702a6175c3a582a3051a31341198a611496295c7058fe0846731340a9828d071616dc78d82331e163c52119c5b71c964914061817b049a168c2d282d50a8646bc03491770466122c722456d95f61a343b5448b8bf6150c10281dd0ae615dc19e830905a508ce06181530b6e392c0bd824d235e01a48bb85430472168c2cf85a522ba0a342f78f8f0256040c09d814f020a08cc24581f10ada07ec62d448b846616dc725817b248a0b542eb87530cf21d2c76581b5040241f43b58c5b065e142c1698fef05da122c5568b1e989b054c146838b0b6e175c3a48e3d189a030c14685d70e963b2c725817b049a2f0478a8f0b1e37189451e4f0b8bda0a625e0c5a50896150c5e08e45844607c25e0c1b50ed60cbc7ce438b82a62f042db80cb089a101c1db82d5183a)) (q (ReplayFast.packedGroup 6 0x46248c5811b1d423d0c12b808b06da1afa01ac015006a16dc0a985d70e96011c79f85450eaa1a1c0c4903d10fd011e0a98015006a16dc2eb8ef7008e387c466853b1e26406a023d127119a011c29d88c51e261b4a0a9c035002a224209fc3e5171a122a085c70f0dba132c2c583a8808f101c0658322806b00d42db85d70e963cfc0238015018632f408c9189021614dc92d8a7882170b5c0238015006a16dc2eb874b0186056c3b080651e7e32f408c91890e9238f434b810b07fa04fc2228a6d05b23a8469c8358827f3a54521410b806a16dc2eb874b1e7e011c00a80c3197a04648c486dd1bd6290c527927914d9011e16b80471d2a005401a85b70bae3bdc09f8b3d15ba14ec222810a827f011c74a83b90b6e00d42eb87490d321d2c79f81c1002a04fc572853b07d229b411691891c56477c7378cad069504fe22180471d2a00542db813f07d2054a09fc443008e005401a85b7027e13d4770828d14d904fe74a85b71e5630c2023c047088a04fc2db85d70e961b7400a817f16060f94245417f888a00d400a83e90a8a16dc2eb87550d0e1d2c36e8f3f0312122c81e8a4e827f16dc2eb874b0dba011c00a813f160649e459e413f8b6e175c3a48e3d09ea3b5c58540478b6e175c3a48e3d002a011c8938add1dae2b22023c015008e2b745648ae5027d054e7958b8e827f3cac597410b967a406c1468a64808f114406285b7006a175c3a48e3d002a011c1da813f02160f8474986610b2e16742d2838d186504fe2f78b2108863294532410b9dc20a3453285b70bae1d2471e8ed7149d011e29d8b0b1dae2cf201ac2d7002a011c74a8a89088a00d455e8537027e0ff42db8ab305b2030c65e8b8f1d923d5c3a58ab90e1e042c75a82f91d7e1694965413f802a011c74a8a89006a2af43f687eb0b6e2aac1f484410baa1d443a9862f0cf20dcc29b8b65091a3d442b49211028e3b8a023c015152e011c555813f08ae2a241f284450bb61d2c36e848a827f005454b8047155616dc5598deb151203ce1f28624808f005401a8abd0fda1fac2db83e70baa1d443a9862f0cf212341b98f510a6e051c2b4845b1dc500d692d85b7002a00d474a8a8915560fa43128e07156500d600a8a9724b6005455585b707ce2b2c2ea4015806a00540798047021e054c4e185b7171e00d400a804710e2043e1fe815b089e030c3b0813b0e9a043c75f8feb0e9d03ce00a80351af2011c1fe85b70b52496c11985d71dee21c409f4047808e03cc16b817f0b6e175c3a58f3f0a8a1d543438189207a1d2471e90db110105fe70380f2827f087c2988cd281e716dc2eb87491c7a1d2c3878035002a35e40798b55027e054c3698fcf246a436c46741539af2372209fc0f3002a00d46bc85b7008e175c3a48e3d0e963cfc38780c3197a04648c48381246a1d9453740f3802a496c079821f0b6e175c3a5870f02a503ce01a801524b63ecc30785431af214c47e786d3087217fc04cc2952365011e04c82d7008e373407990fe813303cc02390ff1b9a005401a804701e60ff429885b7027e175c2988098827f113c0ad83fd0c1e129c23791c10da503ce0bf813f0bda00d400a8e071c6216dc42485d70e9238f43a8862f03120ff42a590d5181a158c22a820f06de3474252873901e6481c1264233888e11bc6f6417f827e011c2db8eff0e1e3f3c0a9d2351cf504fe061918d006a00541fe925b0bda011c76480998e961c3c04c8a8b246a2ad2085c69702b6030c3b080650bde17b43a7846f065e0d548fe40998e9238f43a8862f0a96435469c856280af10fc4444047802a35e401a4015806a0054023805710e2026468790410da502660658f9108721b4c5e2904480af011c00a80350b6e3a5406780570bae1d2c79f8099043e264c7ca8a3c80af011c00a80351d2a033c2db8056819f289c1f480c184fe0a3466a4047806a011c06080cf208243fa067c68d1f2103060238015006a16dc2eb874b0ea21c3c32f80c1019e226c91a88c1107a381c70988c7220e230a067c3e91f9d03061f080cb17860b548938c1d1cf5011e01a8e9501860304023918d0b6e175c3aa86870e921a643a5870f013214c43698e47043e2b6451e8f8d2076477a023c0c3231a030414685b70bae1d2c3878035019e011c91a8a60808f3a540238ad8819f00541f480c10bde16dc01a8e95147e011e2eb874b0e1e30740238f8c8183005401a8e950186463483084b30a5e00d42db8c1d008e393204cc53121f5015e2eb81530e9614c40bf4015806a16dc04c8057002a21c414c9041043e042a00ac09900ae00d474a8015018214c410f86d30886264c6998a3c818316dc1468291019e25cc785813f12f5015e04c8e330eaa1a1c3a58f3f0b6e030411985450312449c81e904100ae21e47858e071c6108ce06080350b6e08cc14c904100ad0a660658ba5177508ce06080351c661d2c2db82331e5e39ea119c5ef0bda070434b83f701962e945e18da905aa0ce445b83331c2a0d5c35b831d18b10306061918d006a3a5404c8e330eaa1a1c060829916aa1b4c69282331c8d0a6606080351d2a02642a18e330eaa1a1c3a58f3f0b6e14c410f86d308862b642b98f1a818300d474a80990b6e030415c829885b706545934299851a17b43e2829914c10ae614682b90b96100428582f9186a0d8487a81871c6e) (ReplayFast.packedGroup 6 0xa546d7470794e206dc4dd46e9872e10c236bc06f22c11b1e1478291146d1afe57a8b6716351ade4be828d131d0d565798355148d1a3e7a5900c8d1b179c7b6466d8a6e14ec5ac43a18c321ba45ef8657074119862de86031ef21dba118c2310522216a312c54b15e915de20683b10bf617822b9d0f9110915b689a8e908ac70a4444a44f58a6a44ca277cb4708ba2c52276c5ab1ccd139e5a183e915d512ae66f82a886570bd419541c5838a353a246c5370a7614fc4dc41ef8bf207ba245c9c716be29f45a68a251dca2bd21eec5990b4a0f72244c0cd0302061c4af445f851e1c448c243998732220a052c0a51e61116e17d836088af2f3c0c485a31a89109e8058cb7004502d604980b488332f8420c440784ee056495c43fd8672014c81f8eec83df4a14158803b040607ba1fbc60d09d90f9e13c92471e45029605281a9135902966b780a51b250f6e1a48d5a876f150c11383ab8406342a1cfc34d18e90aae0fd820705550e2e3a586dd1dee0eac43986168123024471643819c4a360428f8e1686e32c3c2328b2c86db0ccc4a14355836e26621a5c2771bc10c8e2e1870685af0df44138b8a85732c5c40d8af085334acc5b2425985b2042a0e1c5e708963dda0dec445227106e6221843f116905fe21f884e827f10fc43b410f99922272079c5eb209241c4197916e806b0b645414015802a00d4436813f006a0054079843f088a28248d589f281e700d400a813f01e605fc0878a1882ff00d400a89e70a7616c45c7828d13ad03ce09f844f130a00d400a89ff027e16c450c80f3053227ca09fc015006a04fc5108a1313ce14dc1b9817f13fe3a544f983e911f105fe1b9853707ce23e209fc015006a04fc74a89f314261c5450c8b810186463412c89670a7e3fe209fc015006a284c2218035002a27fc2da8015006a284c1f385d50e961c3c09f89f31a2e03148438dc11432169416a853b1d6904fe00a803514260f9c2da85d50e961b747ba82d50e2a28642a0851109be005401a8a130e2a28640c482591e0214fc4b3403582fe005401a813f038606e40878da482ff005429881bd0b6205fa0dec035027e06e4087c2d7021d04fe15c81c3002a369415c81c30372005409f81bd0646373c7fc4323806a33040dc413f90c2218c2da813e82ff05fc5c742b9837228ac01a41c3837200d400a8457038612742988ff9053b10fc43241b9802a00d40dc829d1b4a005401a81b9053a0ae422289ee8573030c01a815b002a06e414e8de3087204ec08c84b30bd616c42eb8e4d0e961d240bd8f3f049a08ac1cf8f5513950a7621c85eb0bde16a4203849d01960edc16a829910d23d4c34f908a853335e46f5421f888a34da0dcc21f006a0054023853103722794434925b143623dc2a58219181906e62d88c1d05b206e210fc035002a101c22680cb076e0b546bc85311a6a35e46f5817e8373277414689ca806b005401a82990872374c6d381b9018a087a14cc047002a05fc01a801504b30b5c4ae41c3a24e06f201ac015006a374c6d38e95018a3dec2da81b917b622a41f082d5248a3bc20dcc443215505fe839885e806b14c47fc8035002a05fc0dc41bda0d6217a0dcc86710d21c54430417f806a0054065817f07ee2f0c83982d513ca16c460e417f802a41cc85d88d4806b00d4023c5311ff100d600a8035051a011c4e589d10e2a274a023c5b1037100d64f289e30e2a277474a89df21760f9c8b34015806a06f402380150b6e05fc2eb874b1e7e070c70f849d1d79070e21c815b0186070c0e4c7570275070e22b8445148505fe21f8445154622448d58a88806b16dc2eb8ef7006a00542d481c31e6607240238541037a183c00a803502fe070c79985b70bae1d5434387491c7a0ddc65c41c99386185a0e1c1bd006a043c208845e837b00540de88c5006a00540de8f330b6e070c2eb874b0eaa3cfc34386d3209e38ac14d81c910ad070e0de8015006a262c29f81c2837b005402380c3037a10e413f8b21043f35cc8d48de4837b00d400a8a33018605fc2db85d70eaa1a1c3a986790e921a643a58f3f0da6413c863822d231238ac8ef8259053a0a6c12b81190d8e059c0a78151039206f409d86890d1e11441b8866d1a1e12220bfc035002a28cc2db898b02a714fc5c7404782fe011c0a941c39e661b4a0bfc17f0b6e054c2eb874b1e7e00540ad844f018604ec08c918914da054c2db85d70e963cfc061817f02b6113c09d811923121d840328693006a005414c417f82a600d400a817f119a3ccc2db85d70eaa1a1c3a486990e963cfc6dd821f2142105c43f822d231238ac8ef82570d8e025c42b811d03863634335905f1961087e79985b7043d05fe2db81530bae1d54343874b1e7e00d400a80c31e8a05fc53689b7231238ac60b829b023207240a78b8f087204ea0bfc035002a05fc0a9429992f23cf4486417f9e8a16dc822817f171e09fe222910282ff41147a280c30b6e175c3aa86870e963cfc349870f09de1b4c590838911522f6c7cb82d521860f840329091023244848c48f3d12f1054e00a8ab3006a36f400a80350b6e05fc0a98a89088a18941f28a97021e3ccc10fc5d71dee406a0a9c015006a16dc203849d1af2117c02b815282ff16dc55584432201054e7998b8e808f16dc00a85d70eaa1a1c3a486991c7a1d2c79f887f045a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c5b8811b187e08b43c982550232151c22a81910f2205fc0be8f0f1c9a0b542578e192052388a09fc13f247a211c1c7846f0c260fe41f88fdb20ae388a119c6830e9216c474d8233208a2e3a0afc83302be0d6c6d14233946a21ec7008ca510d1057e2d88b8f024714ec26740f78106005407b829902be08cc09182e11ff2369461f8e2285c3217461f887c8247048c4e142338b62175c3a8865f0e96020c00a80f70532057c2d481790466187442e8f711c0a21f214cc1090de508ce820923f07f208ca0bcc531209d057e6d188331ff223e4091cdff0de503de0658be11f21020e04180f702be048c1cc84f71cb601ac30f866917a20ab4057887e824701ac1cc8e5b09ee44d474885471e521154091817908220ddc8348fc3029e142c36588f681ef44d4041839901ee0b84035837b17a20ab40848dff015e428c35f92cd09160a641638ee907150dee04182e100d603dc8588dff052a0e64114862d17da39543fb8ac085c303dc2d185a505c213742fe8bdc855b09dc156408382be00542a98bd1015e020c2d8837a8aa709dc82082ad992607f415644cf8a7e23aa0afc0f70b4a1702041c0f7047208dc2d184cf002a09dc0848f471bfe13744e180830bf2057c46944cf86b6005207bc98901ee383c26786f30aa6396c0358399024644d472d84f700d60e642b68f290a8e11540bc84110a160ddc7e1417980d60e640bc4553852a01ac1cc9037045218b48518bed0be219fc72a874c899f1bcc00a437b8bae1d2c8228b8f10e6096474d41798b222632091c4f7052a08a435b85c30c5a350c72a817d131d03de2e880f7049a048c2a986f3208a21c441a8179002a111c03584cf12aa24441bd88fc8b2301ac72d88710b21154e37985d101ee093414a80150aa646c406389d88247179c091459191aa216c10888628aa708a42ad862d259a368207bc0f7049a02bc06586f308e60a5400a90b122e2306c44040f78de6154c7078015106a411407b85908aa71bcc2a946e38a2243322a9c24d019633042a940f7a0ee210c07b87348c5b18b437149ef961e2cb47f08b56899f411427b86190cae133c4e084f1133127665bd82f0936f03ec196486389ee39544c6462d8c5a2b0431689b68db32cb41998b568b8723cc496895b13b224820e8c29103a242346c645238172031c01141d38426074a0bcc0150a46469427b817905d242c436c861f0c36170c334869922a2218a291d1a511c2148c488455588960484865452391fa254449b892d12b208b416c855486ab03441da82e505ba2a0401142c79d9618742d6857f15e60d5429142b1976e030c0ac827717a208e4158872f058d279e1b98adc93cb0a3475849d98b5a303a2d9c5b31dc1274e29891f2939714ec29b894e8b6716cc5c749b98a762d4242ec85d051e21124dbc213131d0eae2a18223075526b60d28254931b2a3455b8aaf15360df41f19074930f10fc45f49858a0e354a084c1090a0e304246ac8e111a925de0be84ec92eb28644f987151425247611385430312144468e876309bd217e7428a428db3294c53d8a7114d2291c2dfc37d07c63ea207bc86f0b7e03dc42f88d681ef0b642598a7714a6297c0ca84ff1f521b6438683bb01ed217e2d684b9256e1a6c8a84553802a471c03585bf10c2229483b85ad123a1cd446b886f10c2217c11681950972154c2a488dc90bf217c53b491d802a25644aa88fd180e244242fca7d10be441a433c1a31fb2397a2e1c9f5143e13c616c84f08b83379c90545bf8b82280c2df8a1e8b8317042e18b14810741046c48bd1015e020a35fc91d126d1a8e8168adc87172c645a583e315e50a66851829916322d9c5794299a1461afc14c86a310ce2bba041cd0d0b5217543a587511d9618bc5c78e8f10fa3dc41c584b9010523de27b8ab7124223dc546495d830a231248ec8e116ce24b247cc5370a7e23c239ac01511b5133e0be84cf1fb6498214cc96b13820a644da46a3842615242b287330e6a3b2c35192a7220e276a47bc98f13d22aec54d8a37045a170425890651fb52386655894b126e0f8c49648d592a224dc518892c918b2dec6fd48c385c6482a458c8c9114a0f8c459489786f20c9214cc54909720a62448cef51181223e16c8ae08daf1b5c8b045558b860df425985548b23164454648819102218643088949103490c30b86df10ff229445989d5119121b688a861690cf14e42d6861b0c9e2d9c58a8a53254e2c62375c5ab0dd5218e58a8aef255e2d1a0bccab716ae29c450e817913751c1e3838b5682473c247ad81228b2327d456b8acd15de2ba45238863225e08b433f859090c727d457989991f2a291a267c4cf175212c45ad4861851a220a1d2c5d50e961b743878e4b16e62c441d28aea8463174c2b9823107ca221a42fc64b0c3516de2c284ec8b6716cc2db89f08daf00fc36b4859888a28f242bc20f213d0dee11685bd0b5617c47948f0d0cfe11541bd904d16e1213629d85f0906b13dc00a8e5b16ae2ba45a98a1d156e26ec2a884450b820a4474848278b5648b22b1c56310b51fde00a8abf13d21d342a585bd1f911fae146861d0be21ac433f903c8f8b388c2a68e1c8f030b647f392928d6f1adc4dd4757957e0a3453d474d802a2afc4f4898f050628da363cd950746327235bcb59181e2ada174c6c70d6d0b8617482e08e7b) (ReplayFast.packedGroup 6 0x183c105822281db235c0768c1f1f6903b6274860f0ad603b2274c60f0a86088e11184e889df2fb4913428b851629da255d09d12390a2e14588d6883716b48938aee851713bc14584ab143e062416085c10a2216f45ae8ba70a6e4b3477d40bf8a2202fa145c4ab05162d745a98b5b0a5e287c4aa8517259a156c2de87651bfa3b443b882070c5e475c6b6428b8d9a0d6c5778b5b16a612ac50f822d09de18442a18bcd0d4a1dbc2de86050c06235c28f868d0516106c59946cd86b62bbc5a98b5b0a5e13bc5e08b5d044e150c5e686cd0e4a1dac88581b50a8e07cc7dc806506ee3f144ba8356979b1a7c91a4bc196a615745e0835b16b61a7c577923516a52f065ad8725259a442a5ddc5bd194113be46b8b97168e27042558a1f16b629dc772828315de19fc74a877509de279a255cfed11ad076e10091fb04d647e40ed820309552e9e1b783731cfe2d1a2e0c2990b812e960428702971b2d8c3a04b8b87762e2a411c45d1046418a5c5d1f10d82189c1f74b818ce23bbc3398f05012e446c08e83b9082e11ca1a7c5ef069d0446057814f01aa04422bbc0cb15e215da5bcc60b1c712dde29c90ee96cf03bc628473d84f61cf25a4c27b18e5133e20184ce801f16f40078254965f47ac76b4b17831203da47bc5510a5e23da284c5c50a123eda581cf8d02f64a3239bc73721b52bc62d28e9895d726a4108894095cb14c482448b19a1a22c2565c54102bd02a62d3817101524662561c04f00c60d8c79046d785ee0d82121c45117b644ac121838d0dad2af60f7801490db14d4436421b86fa086a55cc5ad25590d4616c901683b316ac29f870f0d261874787835103b12ad61468618956305f447e4491852a014a0f6c05903da12421b4cef91dd60f0c1b48d471f412a062008bb083d307a411448ff91fe239448a8215126923fe54088ff1531074610881d0955b11441da4aab8b5616b44944a8184323f02539cd5906d23582535ceab0082061430f90c4949f06243a14a2194423aaa525c2e705be292c7a3416782ce1a2205fc2e3017e135a0fac54503e9187e25f861e931311644c4461f8b9e45d430f8022949703945e644dd8a8a13040c184dc89cb16e42724a4389722de251cc5390a9a28e22f1c5130bc528fe29c8a39986e43ba3cdc55b259a36b212fc79b04bd28c62d58e78945f1dd476b46958d2a06041784a218b9218242f080ef04c5284e20a8ea684c708d413149f388ba16ec79443a18b560e824f8c6090a2a177a19fcf5b067d279e89e860492eb110c5a344f18b561114278485f8a9a3ada351c443088a264a10dc5ab0435067e07181631986067c7e9456f8bce33121c0c47307011406101820104c113e65e682f525d9139e2228a82880f309469540c59b82031469d40ed889e056c07642218c220ac20f7c1ef0c220ac44b741ef92de2e5c1ad808302f625bc110853b0b621a0c726874b0ea212bc259870f0c5e05ec29d84d107c207bc27383a505b22b745b28547080e002c81443a59c121a8a110c4c912de1404041817b0bb61d2c3878f8d074a25d42d88277176e122442f85a50b320bd411043a5810614042d8817b12de1324061827702b20ac45db92710bf616642d181e70276329c5d882070222082c27c8b5507491406264896f0106030c13b8159056215bc2fd803c89f3140418684f8939329cc14789bc89cf2dcc7c684e692ef14f44bb498d8de636ac5e8496f92de00524c5c8710b6d25be1ad896e93131174453496f909605ec29d86830e961c3c26882d90b623ebc25988a08fef083c3fb48f796e64ba438648d58166095a42bc52b0bda1d243aa8e3d0d0e180c42b829a91474a3400a48818e7207d243fcebb0bb5218e16c83a890974a340418014908f11144254835815e042a3a6c2f91fad1ba622586e88033006454046698c1e19a2160c18912dd08fe11f82c08c9b169432646bf851a4baa2abc5ad0aad0e0e14692b084b311148044083a32e020a110cb871d2e11541c1408381061afa0f7cb490e2a2bc2041c0f70e9a2d54341874b0b62020c1ad827717a202bc1569041044207bc107883521d2300c12c89e6906b231c38a88a284431ce411047f784ee324a3a6c083232e464439c8bd08e6b3e248288cd08d7f47e41568083232e1a0c3a8862f01ee1afc46788c1196a233235fc0f7044e4b5c8c882010e7620fc434887b187630fc28588ca8b6f16dc5c74083a3f2020a35bc2d909a108ce1bb82328107174c5e880c3010519a61bb84472465187e07282628ba314fc298898a8b8714dc2e140bf8b4202fc79245c39a5e0f9470d45c1974e0c646a245918a5a43a22b6cd4917b61f541618f0885f7109c01185a505f60f7a2a9ccfd09b109c61388c92899f038c088448b88862f8a1f8c50721a50e2e29f88e285c3039c08940f781ee0b841bdc27710910b8607b884904da005207bc0f71fda457413b80148533168c25f84c1139108ce1fc8e7e81ef4a3407b415f8c1e494a09fcf331fc638ba07bc5d30107020c07b80150b62057c34187490d3208cc09f885d05320b8408d822d0b960be43c98e9704aa151c22a80d503220f7c2d0850085331a0c3a5870f06b621cc14c8715055a25ca14cc2d91e1d04fe11986830e961c3c2d8853b171e04fc14c829d1b4a369c30983f0853316c45c784390d061d2434c874b1e7e)) (q (ReplayFast.packedGroup 6 0x25d206dc00508f639ac311911b17ce339c0968d1280630ad4018847b23de47c41778d5d1ac201ec1b5849b1aca344c3ac81ff1aa2071c1028d4c800b030c39c800501b630f4092c3211ac5036e63a800501b6355c3a086351dd6358c18f83091abe35648f88d6106f215ac6b2836b1f0e1cb208fc0ef1abd036e0028009862a358a002cd5d000a357c06d84871a2603a46598d5d000a357c06d84871a2604946b0811f1aae0f1c6ac83bf06d20c7461e876f001239ac88d8ce7085a356c008895486d300146af83c71aba036c24389b71a25036e08f8d571aba036c0748cb30d9a04946b08f8701b60f1c6ac836902920e7a1e3c11f05e10e7e37c8ce686d300146af8d5d0002004c31a8369112630f21b4c0fb01b7047c6ab839706d1004e7758ef905de004c06d43699aba344c0928d61023e355c61e80c30e7231d43a0863b0c46139a092c11f1aae00146af8d5d024a32cc0758c3d01120e7c68981471e9218e41b4867307762d8c6ac874100560c0c63a8d3d0e5e458a1cfc125080d0da67a4862300121a8a092cd5d000a357c08f8d5706d2049461e43699aba047c6ab83051ab229dc46b41258d4602240a6800106d23f4208fc0051abe357408f8d61078e344c0928cb301d62db461e4125828e02341af8481077a10d42368417024a339c04b8708824b02740928131073d10d604686490cee2f9a1e3cd5d023e35841af80051abe12040748cb3077a0f1c0a68ce7243a105c23680fb0dfa30f45b186ac878f047c6b080051abe35740748cb3021a39ac31d86ad078303ec61e411f823e344c07d811f1a2603a46598d5d187a1ab431a8ef90ed6339c7c3911a823f0b54002811f196603ac19383d308ed047e6ae811f143d08be1888d62823f05146ae80051abe047c1a68c7502622e0467340fd80a20452002c30d083603bc65980fd1a2635740808c3d06ba02345e48d57005a1ab415a875f0c6a18dc77c834d18ea00147ac8ce6800b00141e083c70092017c04b8435092a08bc25d86ce94ef023424283690cde2f9a50fc34d13b31ce463a49c181d630f23b7c0090ede39ac689911b243a339a34ac0e91a250fae3a0863b0c460fac1dd83bf1ac232cc0748d13090e488c67383470d290fae00480111cd6189c6ad83eb090e12046898d610682339c074911b196525d61858c3c92ab00ec63a491d877e0046008874091af03ec689485981ea32ca3b7c3bf00091dae90e842d05151b361ae86a385a2356234ac3411ab517061a68d568a3f0efc274c0eb1965139e911834719ce487c6ad441b8632358a186cd59061a358a203c0e919650e5e18e8d62872b0d1c63a42f19aae0b461818d6285170d0c6ad40f981f232ca13fc78719cd062e2d585350c35060e114827b1b0500d60c581831c8e09fc8d2803504221a0c3aa86871e86147a13fc0350316060c72382110bde09fc0bd92c51ba60a6c3588f3f051509fe01a818b0306391c108827f0a3e2f4c0cd86b51e850a2e0c58183006a09fc7ca851e83170b4469280351c8e084c0c585d30bd60a2c041874b0ea205ec349862f069e15a2168c18b0ba62b3c2f380350872266c6fa828b0e961c3c72391ad04fd062e8d290410c1a0ac2079c2791e4d00d601a86a305a2374c21c8acf0bce41040c5860d1eee37d40fb8d2504fe16f42a58e4704f212247748f27072a3b2c695901301e50b4621c8acf0bce062c3068f771bea07dc2038d24831746940c58acf208217ac58b91f9242a47ec6fa817b030202f482f856f1a55062e0f78b171be900d60c5803485171a0c8d24035806a00548d24035806a1a8a0c5cfed208100d6567828b0069060e22184e6806b391c69280351bea15140c18dd303163e6c7f88d2a8317060c6e985bd1c8e349482085ef0316106c8a5418b806a37d40c58f46830700d46fa8439208208d42e4818b05a204840c184e913b1062e2898e9c8307060c0c589d885a317241cb818325520b44178439789d2144c74e8397242513a603481f4806b349401a8407a0824b14274817b080d147e221885889d3172496290e5046a010434a441b88aa453c22185eb0bde2ae454140359ba6349472385bd0bd6106c3b687710e1e18bc221827f0a963d4c2b282190069106e692876504fd0ed62de91d885171a8c820843903ee167c4044241882a3aa2111cfa51995070e22880d1076903b60768a7683630ccc0d840ed85162aec4aa81c302f6235c07689c102fa2d4c6b9829915de410c2d68b5d088a303a076c1c302f625541458abb051a088c5a985ab0a760904358876d1e8617641078b5d241e150c0768201168e25d476b87eb162a3abc50f424184462d4c29d85ab12aa0a2c55d828d0c3a25d40768b5d0432176435a862f259a1592111c8d7038605ec4aa828b15760a346b9829915de410c2d68b5d0432471c8a241c391ae25541458abb051a088c0e180ed16ba0864120841b224e451c577424185162aec14689550446070c0768b5d0bb21ac43878b531f1a2d6a0e1c22312aa0a2c55d828d168e13a45ae86150bb21ac436e81c314622d4a0e1c5450312449c42481c305322bbc599918d04824062274c223213a2d4c29d8b5304460a2c55d828d16b612cc2748aef01a22ab416a89750dd513a65a9828b15760a347d1422392aa0a2c55d89c119960844358869317a62d6a076c0ed0a86) (ReplayFast.packedGroup 6 0x1440218009000a01b461e873b00e6123c013813a80e701b461e873b00a2010c00292c30276112c238406d80a2010c6898005193601b423d92c30d72339a036c0491aba0d7402780510086344c036926b19cd01b602f8143174901460218d13009235740468d61028e12140aa802b1aae00243398b630d5a30f4028830f1ab101460158d570ce62d8c3568c3d1e3e358402890e0809326440044043801226440048d5d061a002442c835d0012010c039802b1aae01b461e86ad0c6a3be45b1808900923e846b084972586339c02f81491e4101ce0028c9b01262162036c1070011010e0158d57001201b431a86ad008501b61dc802b1aae00247758ef921c235641e6811f1ac100be7d083c30cca1b14396402b883600260048d57000a326c0158ce7012a357c380865100fa00bc689833d082e047403981490ca632cc0788c3c805f001464d8d5f0056339c04a87010caa0432004c009022a31d2015c00918ea00ac7f4806c8057002463a80271ac2357c0978d130676120c0028c9b05660b0c1648d571ab20e8c1dd8074804f10b41a0801f025500266af80051936019401780271a2602040048d610056339c21683391aae0e8c03d8cb3016611ec7c2407b81461d847c2402b804e344c094810d0caa03e2013c02700560c2c0158305026900ae0158d57062e04a2015cd5f01e232cc6ac800519360e8c0178093077e036c396807b016900260048d5f0102051c241812902aa0c5c3398d571e3e47c41858d58801330f403f8d5f000a326c61e80290012015431a8eeb03c2355c8f8802b1ab107860048c3d1abe35740028c9b0052015431a8eeb09020d7c7ae82d11ab20eec3a282f3057e1392004c005193630f401480550c6a3bac0048d5f1aae47c46ac81bb8612358a0a6c71919cd04d62e08d5c825335742e08d5d068e42dc6ad411f800a326c1dc83d1246232ca08ac7630586122461740f9800a326c04a8d5f01f21c0408f8c3c821b04346a881fd1aa904360028c9b012a050c335811d082e03f46b2810d1ce63562086c14300be013c1b5927281fb082c6aa40f9800a326c04292ab1aae0ce420b91bc81b7439c380405187760f0c07c8d5e80570b440154043820e30f2018c28b1ab900ae6ab8d5d068640cc6ad4005800a00c465980eb022a30f2002c02b000a1ce463a863b0c4600c4659847b01d2344c911875b19cd00c605c80d501b6014461e80311ab2010c6ab802b06160432028c05101f9036e0218d570056001406d8d610936043650f8d5c81b7036c67380511abe0434735863b0782045601581ec81b71be406d805101aa00c46ac8005094a0c2c08a40db81aa00c46ac80431aae01440158fab1ab604a408a830b01b504a60218d57000a126c06dc3431ab900c60218d5700561ce463a83db00561ce463a80311aba0bb40288d5f000a11ec06d8cb3077e04a4539849b1a2604d49148ce6826b3bcc91140db80a2357c0218d57005603ac61e87410c6a3bac8f88d610146036a094c02b00a2357c0218d57000a11ec1df872d0d8239ac314911b19ce02747d58d61029a11b420b81288063010c0188d56808701446af802b000a11ec1688d59008635743b18c75216e356c09a8c3d0e82004431d83bb0c46358424d8d13244609fa09ac043062e3572021c2d11ab206ec0f080511abe0dbc021800508f60c5461e8135056a31d46ad874105d618ec19686230c4e134c42583ef07760efc6b08cb3068203a467392231a250c561688d5900a2357c07580fb196649b468941e18056078215ac135072907b63a089d8837700ac0dd81e18586356c0e3c763072906ee1cd8d59072e30f40288d5f026a0fac63a413580561ce2028c411000900c650f802b800a11ec0188c75026a04c46898ce7028600ac6ab80511aba02340aa867316c61ab461e81bb0202357a0ddc005006231d40158d5700a2357409a8d130262339c0a1847b011a05543398b630d5a30f478f81bb038e356428f90e0838f39cc14541bb8056355c0288d5d006231d409a8d130262339c0a1800508f602340aa867316c61ab461e86711dde105c91084e880a300ac6ab803118ea04d4689813119ce050c002847b024a30f401680850c7900ae0188c75026a344c0988ce70286001402882ff0056051618b8c3c805711ec04281550ce6188c5b18145005634f20a2cc2f1796498c0f081ed1aa2353453981ba80a300c463a81351a2604c4673814300be001423d8d5d011a01446ac804f06ba1c0a028c051060a30f2028c03118ea04d4689813119ce050c002847b1aba02340aa867316c6014476c802b1a7a1cbc1819162806300c4013c027187904b61898d5e804f1d0431b86411aaa080c0fe8d4d004e354204dc1490d1500c646b812d1aba00140188d57013604046af847b060a35641ae84e9028a2f9c1df80130cdd04b6018811f862e355a04dc08102b6344a018c03100fe020446b8c3c806300140188d5f013632cc080847b187a0d346ae849f1a262f9c5c686728137047c018c0311966026c4e080db99ce001423d87410c76188c9118694813700c4659809b025a344c1a48d5b01d630f45b684791ac100c61f08031077e0ef46ac8d61000a03541a68d5d0616126c08a4031800a036c3608031069a35646ae83491ab639cc20b81c719ce052437f41c78af204b46b08d1316da))) (q (q (ReplayFast.packedGroup 6 0xa5c0e0803504de08a45f48cba80a301444938291006a1ec482c8ad915b6016e258897680a32b841118926809f152c2dd90ae807f2a0c01a8a3d051a00fc56f91d3031500fe493803f15c24a344f68c3f147901261468a3c807f4b1454189ed0a8616ac01a853b0fd628f201bcadb15be153401b811b15c100de01b817b23f209e44f68867232a000201bcc2515b500be2e2853f124e465428a8bd7006a009c83f8a82804f09f413c8026803b182428a922b13da06442a18add132610cc2e28adb1e6e1c6c79f82831479004e0ec874a8023002c002815714d5002e00586e32086150417380130022154c0728b7a8023004c008800b20861b8c002801d1876082412e8574803b002c82181fb00261b8c17385950b462dec07281fd04d1004e00280110016410c2609037034630ec62a86e30a820b9c16f80130b4643d42008b7b0a460a948c1401386ee183c732401181ee495400590430532210a005c0f724aa471c005801112b2256c4798e1301da007426f85fd24ae24b4009836d173e198c488828f17e1004e07b92550022007426f85fd24ae24b422285ad09b612fc4ac895b1c2603b42a4800b11e6347c4a583731d02004c490401da4aa03dc008895912b6384c07685490972002c47982e705c60b7c496801d10860e3c07b8959208e112c5bd92132342046447e82891221007622282d512b2256c2a484b911e6250c00e836d06fe1b4437b806510862e7c22a81190e4a1cac39486df0d0e199c1d48353015e252c09c8385029e3e7c49040119c2600bc92a8010805f001401b855b005d00de00281ff03f6069a017cdad18ba06ac6a5400ba4aa03dc0028f691a8a151416a82e705c612f40768cd703ea002c160923a803b471c4ac895b06da15245f28520801701948e381b503ba30ec4ac895b125a42fc22287290cce0d5c1ac832f06da0dcc3a7894a800b002c002801d05ce0b7c07f9294803b002c00280ff1cf9004e26d85a30de5001600580051e22136a002d255001603dc00e8d9701da001400983050ab600da00ec00b00b60074182802f06c2091a017c00b00b600740b98a4b0345007626d83f10982187c0d1401380161b8c821830505ce0c6c2d18c451a062dea005c013001600e44ae401380260b7c0058e5280271004005803916f6135c2fc85fd00260c2c72990ed112e0cf423783d701e2129a009c00b08020c9417a8e52801749540058d97002600bc024806d06360c1401c804f062e03847ee91ff0b3200742ad8d670ab600540058189185e00fa00ec0e1003e007419c834100a101b601c83050636013c00a80ec80a3148c0b7404f803a02aa01fd2cd007e0d1c64a40498072010e13b802a807f35a471084e31c1900de8fa8de0805f007c00e80390ae2004c18d830505c60c5c1c9925501c23a947ee91ff0b5e115426a802f020a09140c48c2f1cca49c400a856300d642c401b4013802600be01c802b803e00749064013880209b4070839300260f6422a802f0616002c6cb9255005615045e38e650b4617ec308860f24ae091400a8035179e03b487b85b90aaa42c42b18037914a00c62d68f28805706240058d9724aa00aa009c00b1b2e49542ca8f7f09ae151413b801503d2004a017c3930016365c92a80ff01c23a948ff8c450b323dfc5e7802b84ee08a400a80138c5a1e6a004c9e11546441c552400180020bc400080091ab60d0c0dd8d5c802303dc9664005845e00060158d13000203c461e8005193600a401780130012356c6ac82bb0056344c00886bd18ea3b4c097814c805f004c0158d13000200246ad8d59000a326c0788c3d01ea357c0088c7523da1d8c3608d570c4e0e8c1f6903f1095004e6ac83b9005e357c1dd8d6108ee35640178d5f07763584009802b1a26126c6ae80091ab60d0c0e38d56805f00ac68980f50001004e0158d13000203d400983b9000a00c400b802f05c100c61dc8001005e039c00e801f12bd00be0028eaa802700ac68980f10003001464d8cb3012600246ad8d5906c600ac68980011aba00c46ab834918ea004c61e802f1ac2126c7c380330e5a1b043628e6b0c7e13f48c94013800a326c04980091ab60d8c0158d13006e3eb40838ce71abe05241df870100261942018ccb3000235746ac803118ea05140048d5b062624746af4031996600046ae80091ab635641b1802b1a26001464d8bcb0ec604bc67381490062354418b8c3d0052021c09683bf00aa004c31a40318ec600fc0f584988003001464d80930012356c6ac82bb009e00ac6898063068e0d0c63a8d57007e30bc7d68ce7029200c4044808f187a354408381dd03ce357c6a68d3d077e00040b2851a806305246ac80091ab600c47828ac2806305240028c9b0012356c6ac8363009e00ac689806323260efc6af8107187a00a402a809b0c6900ae0048d5b00560d9c07e8d6480573554013814f000a045c09280271abe00246ad800519363574094848718ea082c6b2802b187a00a41a18f5f1eba355c31a8561007e18846a8806f18521cbc0e08d4d1a7a0594879402b9aba00246ad83971e31009e20d89911aae00c4004c00918ea01240944009809235740218d130056355c00480051936014401383b9079a0f3c6ac8cb306ba1cb4736875c804f01440218d130012001464d80271ab239cc2bc8417061e339c8de8c3c804f) (ReplayFast.packedGroup 6 0x520d6c26319ba09a4131825d07c2092c2da8ebd183a0b5406581ac849722bc13484b312de17ac125817b1fed09a61318269087e229a134c26304ba0f9421f88b701a62262131c25d093a09741318e0119823722133c6830e961c3c58142638bd6212c70f817b1ff9097612e81b9006a0f845c8425d806a0f849028443006a345c6e08b210b620b5460e9096848b191c32c422f851a1b2a111d0d711d1082613d90a483eb2d145a141ed8b561bb20f5c5130581054629d870f088a0b6441a8eb4828f08640b7411183124b1204dc5330135009e1378026817b077448f81e111f602f44ad81511292105413d8147126a04444958de9108104467c0881b02221b9a0eec0bd12b605444a480f31d16254c49a81dd129e12c41ad892b07c6149a0eec0bd1cc6256a05ec0bd126a05448b28948817b21040ee891f02a23a5467f80bd11f607bc4a785db0e9238f40f68941071e07aa0f6c151238a25220f5c0f70312176c3a58f3f11e2112c5d6890e817b077448f8e951256054467f85d3046a09ac2e791f923f6485405780bd10fe25042f3838f16fa33ec89181710a2e156c81c89570a023f2a0eec1dd11f607867f6884083bb054412881dd07c233fc74f838712de230c4a741dd8ba6054414b861512922e2422c894110821a342958383121d07467f68a2a839710fc6fb41c784ea133a0ddc44510c506ae228835482d30a440b441a7887a1d1a0d1c5cb05f505ce2f383fc82df14dc78e41698a722daa0b2c18d12b90556222878082a321047f6844f02aa056c0b2895b02a200520b2c3fb029905567f6844f02a2056c13d895b17aa030c09d811911f6247c79f9189121d05465cb8840829b1ffc2098e3b217a0c843774147a21e09ec7fd850d12a60fec4a480e5129e171c12881051256051c750876d02971c3c95d4147a21e171c082892b01ca115422c8941071e4044181894f052e0b6439e414584f64b020a1c373091504b61378a20809f08640274129a29a285a092d2590039045e2988eb8817f150405f411585be3c5a086c28d0be219fc35f8f5517e6119c2c7816921721a2201fcd8d05223f7c358402b807e28b40868a69005629840f791f902f61a0c3a5870f025100ae0868a6901ee06340a18973007e28b4483827700562574533924914c9043601f8a2d01e6298c13c89071426274407ec86700fd00fe4838297024a04b4530810d14d200fc28a811501fa298a08ac907007e443c524851509c212c408b801d0a4e0f8408a410d824a0a5c2e9810c825b04b40a1c545162e06245348513058204e64408456825b04b4483829712e60304108853f1ff229a411f801d026b16b472a412d806a345c91e4125852e0494534812d14c22c5c4b980c10a7e3fe401a8d1710f104b60928a690d061d2c387928d02f604a67c68a64824b09bc09292c502f64294530826f0b9227c45338c2514c50496483826f0b9227c45338219052e21242898c5e823f14146a9410184f6457201fc03f0201047634c870c822f045c0808906822f103428a811584f6099a01fca6514ce152c01f8a6114ce28b410c8a65096614bc88b856502f61ccc38784cb05aa21e45629235003900fe282803f1aa625cc1148a2d04220a546cf410d802a29a2082c27b0aed040653389d1076a298a01fc2b7007e423a07ec41501f309ec73040f589661baa073c219244d0396289925481b717c45f1868706de0a840a790bc816b191443584fe815716b474840a38aa238149009024813706dc0e840958a663fe2047c53f0c2d02364b68c46810f07e47f9408580ca3d3a005c2f90b960f7c1ee859d0b42109a002c00b030a00147a3832b1ca500c62dd845d006102060a8919f011e0a8203fc195000101f634187550d0e17b42af811a805f49942718ecf0d85009e3a181811d5608d42e48809144202e40138415214a463c13182cb01d61aec16282b308ee00ba03dcc570352364a017ceab01d200bc105868f1b96377c693922f1bb900be75580e9046a09843ad82090d1e315c6e28dcb1bbe34146938ddd010a052a013c5f302ae0404754401d804e00bc1378a131506288400e406da3c6315a00ecadf003a264c017802704de293c56c8927006a01b2024c535239e1ac42ec402f93da01248ca802f004e09e403ac867000101ce28983e68093009c079802e807f0c041e4402f80922b7c013850915b601cc56c801d132600bc01f4073803a264c0c4804915be009c96385950a1e3eda024c9ed004e00744c9807315b215140c49219009101ce01a8a83124e01b610c85350b56489c51e404995b64654315402f804e27b47ec919504f60002013c02f15b22b8401381ef0a7627b4541803500921b4a017cae1003a2c5c4c9402795c200bc541801d1326009c0248051806a32ba017c89b046a2eda013cb1715b100760398051150601b4013827315ba007456f80350a96072c56c92cf124e156c6058a3e804f27b456e801d15be014454180350a9603cc13c89270ab646544338bd9147d007601a8927004e2b6429e817d003a2b8403685b6803b0144541827913e2172400e802f13d9009e0288a830c221504039850f1eca27b407991952456009a039cae10b6200d429f8b8f00db0a3c51e4051a22601444f68a3d0c6606dc56e4051947a0a4401a805115be14e40368ff915c101b60288adf042a)) (q (ReplayFast.packedGroup 6 0x6c03c40b380ee080c140801b00be017463540a180ba018413a8c7880f301740308c7a80ef006c02f805d00c201dc633820318d501de2f3844b03ee01dc03c80b30036018c02e80610142038e0cb8c7c816700d402f80610056007440a8537051a2fcc2d687108143179c22581f703b901e63f780a10fc901de1c49108803701dc2a1920900362e7430482cd006a01e40f286db01661f8c3e887f3051a16b430d8531101502ce304805f00c6108422c86750ee602cc3ef8ea106fe30843dd40b380be018c21086750ee61bec33f845900c22fcc750812d0f7101e602f806300c21f94403802b003a407c5f94077838201c403b807900be018c03080b301c6056c3f28807005614dc21f8bf3021a1aa42c08b6082b7018c02e81e50d921312071c237102902ce00d819908960de405987ef00d2017c03087d917e619fc3ba8ed710061e441ff84551d421f1c13a80e309f102ce02f806106e633c41018d088143017c03087cb134a1b2479a8fed0ece1eea00dc05f00c6018400d860903be02cc0ad80a10fde1f64097813100be01845f986a70cfe196c3ba8ed7134a200c8b484551d42071c3e340b383be006c304812f02620704031805d1d7e02cc0f286c9098a08de02f806300c21fbc3ec880d1d122fca0f2c05f00c23cd40f287e317e61f420f2c6f100be018c21040b380e2000c03b807900be018c3f28815100e00ac29b843f021a16b45df8b9301662e0a0efc01b0c12066419e81dda0663e1402f8061085e02843f787d920222fcc401867f145d066602f806300c2056e3f28813102a2e64395867f17e600aa050c05f00c6017403084c50d923cd40ee87d717e61fb200dc131026605043899158801b017c03180610c16113c00d81410142003438981e502b633bc098915882b70cf40a090330142079422781f70bba017c0309047102210a421690b708de3b746548ced00c2017c6758eb3081e2ecc2ad8cf319f20efc34787fd10020e8c1ce8258801b00348bf84ad02b60cf4256400d80ba018c00681978406322a006c1410142078c0ef800d00be0174819819718d2318c637820118ca069410290b718e2066463641978502056e21688108283179c0cb8203236503360b681bf046e093200dc0c3089e006c0ad8140803701bc02c801b04f603320ddd2470bbd01fe03f81bb081e00da121ccc1104106ee3c7824300fe113c031805d06b61fec41581bb088a14c4364835705b220843b4927d1c822e72121c07f0f6e20ac3cf835b0ff606ec3988243105a152c5bb424380fe113c67041bb80be018c03086f10c9e1c7c5cc8afb101e20b4565882080ff090c031805f037601fc118880f06b61fec38f86750ee61bd436f8ea10f9247ec8c780af13aa2012121c1bb00fe08c422c880e80ff206413c80f31426219c3cb80df00fe1f020ddc1bb0463105401b41bb9032110c3c7844b0bce018c030882b03ba20b44cd8b7f1042150c7be81bb0f6d0776031805d00c213145ca8b9883770a3c3ed40ef81de3aaa0b8c28d0055049e068840b048502ee1c1847d1d59004e093884b02f602ec0b8883d11160a4410880130d0505c6425817b0a76110c4c54127817625bc29d88510b62110c38a8b8f190615ca05dc8530a7e420c6f98ff880a7150c1138d0a808b0e1c9058f91008a0b741c383b307590116022805305ba0b8c1c383b307e602ec0b8802301c23b1c263929c81773a541f9856d0376038405d8127238506ee16e8387076612820b9ca1d16822eec596405399060d6c14a404587e60e1c2fa85930b36167c2fb8cdb1c323a5444085e70672014c0fe81728073011401c832682a34a4c2c581ba806f09e430685e50a2a0ab40a8900f02f6098c3068037184a179428983f71d4e219c72b81dd00fe24c20eec151201e05ec131860d006e30942f2851307ee3a9c433823106b6077440d807f1251077603f894482a3403c0bd82630c1a00dc612854d0bca144c72b8ea713f60ab450790150ee218bc5b24037a01e00dc1ad81510c1a17941568513167d05460ee860d0bca144c0a88ae6806f0d6c13184b102f618342f0872104ce098c25881dd04620fdc156803706fa0552133c47b006a14ec27641dd84c618341fb8e571d4e2804433807f03b9098e30682630bc216641fb82671012227a133c60d0bc21664746426384c6183472b83f70bca14545898513161214d411885e10b5e111416c810b1dd22c42131c2310c1a17941fb837d201e1454289817b04ce2d444dc826284cf0fdc133860d0bca144c118881b055a2cea133c231201e05ec1be853504c70b6487e81ba846318342f085991d9906b61f18dd882a3183413c85e10b320924057881a81bb098c0a883e501ba08c413b815d114206b4425817b02a216d480141ad8462037413b815d02a20f940d6889c846305441f281ad002a3fb444e801504da09cc0a883e5002a3fb445041518462005411a826904ce2b2434181510e95099e134823104ce0052139c4b30a5e4ad47fb4269846200547f681ad115508c60d680dd04ee057445580dd04ee0574425817b115e14c47fe41ad84d2037466085c3035a2c5c15682311ff109a60e880dd84c6174c1d288e104d2005455e8cd9162e03dc0c680dd008649240b284ea84d33fb4686426381960d6c5d7801484bb3fb400a41ad84ba06b4125cfed172e) (ReplayFast.packedGroup 6 0x5064248228826704c48888181241904c60c38c2a820f0ca40838324816b14bc2a880b4820b041406584248087116423289f8802f005c021412f8a161d32086c6090a1e06ea071c60920cd037e5758aa4819b1c5c95740a185b2249204fd0f111ce260a03fc19500ef09ec03a406384f203cc03a40618b5614d4073405f93a633048e3405d81960b8c36a8418804716b438e401b8a6644a2001c0030e9601fa001c0770006008c58b801b00ba032c0bd8f3f00c20a8c387805f00c6011429d87cf09a22e8c16a88a90fa1017642580028047028479f80610d26008c02e801b0f463cf43ca40618046017c030809e81431a4c011800300ba018407b817b00361e8c0e7879480373cfc00d802280ef000c01185a90142037c22280e300ee03dc3d782910a7e187203bc05f0d2605ec0668f3f0046018403b40e380be3cfc011800300c22c5c04f40df8d26000c3fa80f702f6033458b87a6819b008c02e806105224972050c697021a3cfc011805f00c22fcc3e6409f97e61f4a04ec52d0c39008e011807f8d06000a011c07f0e961c3c34986dd1d96027c04e80a101c6033457d800303de47ec05791f902f648542f3853b02a2008c5b987f9031e037c1c4823a819b3b2c79f806300c21f4c06687c304d620740ed85291aea142c06f410d80c6017429d8bbc81c71d2c79f8003021a07bc071410d80be0174030826b23f6076c63c8b9b19d10286001881f03de47e40bd87d900ba01840508181091a1ed414781d68143000c40f81ef23f248540c7853b004502763a5810d01421f640019215162e47e48fd818501390286001874b021a1a4c02e8061242a2c5c8fc91fb02f6061404e80a10f6902764628511013a05b467b410d80062c5c1518f3f0d26017c031810d0fb218442a08cc1005610843e8868d0ef9043600180f702f6043406687a0821b017403080a1851e497204fc07f013e1d2c00181ef1e7e0284071c7c30fa6033602f80610ecd02860018b170e963b2c03180611732000c0f7874b0d2620743d98539000603dc3ce817b0199027e03f874b0e1e028429a80e30047050402f806300ba4854135823523f247ec0c0817b16e6133406f84af0b9a169c0118d01190204c432640238b9a027c167802281c7132402f805d00c2485413591f923f63efc63c8f5919d102863a586930006038c58b91f902f6043405087b2821b01740308539019a075c147879481c7028440e40cd80ba01840e940a18006018c0308ff50d0501fe03f87ef0006018c03086830e963b2c5cc87ec80ff01fc66087e700061fb43418a5515f501fe03f817b0fca1dfc00187ed01421d2c7658afb01ee1f9a03fc77f0006018c03087ed00fe1f9c07b8b17030a0634288816d118a33dc6be81210679028600185db07d2037474a87de80ff3e345f78afa80ef2fcc3d1400d8c16104c0a2400380fe000c3bf80770ef201740308777042200342f5803e801b000c03f877f00ee1de400687830b5a1ddc10882911caa14cc3c4400d8142103400640a1801a000c050878b0c1201fc3bf877700ee1de41088291056e3aa406f877b0e7e1df2059c5ab109901de050800d0006018c03087890f1601dc353866315f614a43c280df0a1e354a050c00300c601843c48b990e5619fc03bc00300fe017c030877d17e61dfa038c3e30e0900363c78003801a1a4479a807f00061fc402f806117e61f6a006c00300e21edc006807f0fe201740308169105a33044108f3d0f3d01c600187db00fe000c3f8800d00e23cd41468077100a01143fd85ad088a186c97a853b048620b203bc07f00061fc403886a90cea01dc4078f35051a017c03085bb1e8211548a580a10ff616b4222861b25ea14ec41692ef10410286001800d00e21aa433a80772356203a03bc00300be018c38f87fb008a2e8c402407180fe1fc400dc05f00c22fca006c003001a3fb43e4400d80fe000c3f8881900c21e7c00687b7042218cc3ed400d800601fc3f8801b101e112c2de879f00be017403087db051a18cc4f28f4104321174242882d100a42747c888210aae1fea001c07f001a000a00dc05f00c6108435091c48007000c137800300ee017c031805d19020284680400380ee006c02f806300ba018424882950166000c01587a30522341c6bb8c8b182604cc03887d9042a07e46cc407180c601843048ee70fa641143eb84b308862ee2001c01b00ee02cc14a849100be018c02e806117e619fc6838d771916304c3ba8133026204bc6518d29000637bc302842b0b5e05da001c05f00c22fcc33f87750d5219d4031845500061f042108ed70f7e45a43de400388aa017c0308bf30cfe1dd435486750d4e066c352869d00c616f400187ad08423b5c3d591690f51000e116828d00e2000c02e806102d2033401a847f07362352066c5f11d0614ac5f588288167017c03187a50f961f943dd828f16e21aa433f86750eea10847508ed70fc611548b487e0814304c4872407780ee028409880b321ca09ec14a80611ae10286059805d00c231ec0508294816701dc00d805d1d8208041028203050210bc0bb85c70b8a0bf406f80b3191a31dc2718c888167006c09880cc80f317148004077803601dc7f281be80ef006c7f5917e8037006c03b805d00c6018407140778166006c8bf805d00c22dd403b8079052a2fec2e4833e80f3)))) (q (q (q (ReplayFast.packedGroup 6 0x16ac03188bd0a6a03e48e6805681f314d42d58939127a0dcc42f405781be03cc00488bd0372018c0c5864b00a208c44f087e91541002607980df00a2103c3058ea901f2113409a80091662282c0518b34801304d40298b5500a2103c3058ea9006e018c09c8057001104d60318e27026904e60298b5500a2103c3058ea900c60864004829d20ba3af207cc051081e182c754803701e6037c2d5806303b2036c09a8535239a03e42788aa081b72cc42788ad4801300dc2d5818b0c96036c0048aa081b7086406d41358b5602f427a893c81e7014428a813501e609ec3ff413584f233d2079c05101e6041422940f38a8604b409a40df80a203cc2e28eb301be04b4591854308a604d604c8bea81bf014475981b9107601442d58eb300c614ec30e8733116a014406f81471179037e75980f3153a2a9465a8aa2813f0ddc1138d7b1f71014602888be80fb16ac29d80b31caa321473486310b1a26b2039c09f01bd014e029912700a6212413d807300a601447038b3880e714dc44c8053130a21240ec805100c616b430e873300fa144c4a180ed0a9a159410c807280fb15140c4813880a7014445f823f00a6076411881350bc601f209ac23f03b2018c09a8983122e009c2d68a3904122a8209ac23f03b2027c11f80630a6e04d444c41d9888a226203ec229135202f45528aeb216a41fc14a8bec80a7014408688be80a301442d8884b02f6014c0ec807d02fe34fc71382130bae300c3a58693069d076602885b100fa05fc0dc8e27198228d48368ebc80fb014c0318ff880a7014403180530bd616c48a190b480a701440ec89a280a3014429d80631ff20144341874b0e1e212c0bd8f8d1d79014658b806303ba2c5c52b81db0d061d5434387491c7a01440298a9f23163ab403e814f08aa41a459541db962e018c4b78a0714ae046c648922503b6077651a8ff883b714645944051962e01444b78a0714ae24ec58e822d187e45945938af7008a0be456883e9170e39bc22a80d51fb9014658b88b700c6320c02841d9962e33040dc80631ff214fc427407384ee2a9a031d28700e6222445b8063117e25bc34191f90e9605ec3878f8d1175018e41d8a1300c603cc4328195117101ce94381d9162e06244448073117d0766427828f10ed0256147809480a747e40c4805283a709ac1d5928080a7076c0298b54800f3ecc2a18ba1067a001a0e7c5ab0b5a254402e892c838f189457941bf94fa152c53d41bb9c22049a0dacbf105b2195c7a941438a22050a0d9c1b5148506762988ab282d3138c00041439d3a062422b84d9097e148a06cc98901b1043613d80e281af411c977408f82862c2406b8b1701da24cc0c48545011e335c13d8f6b021a0504586831d1871050e29d81431626023c54a85ab033a04b40b480ed149a1d2477b828d1f4e38f430b89e7029e10e405d84551602183c1bb84a8833b035c0a18b130a8616ac0478a9513fa16f400a80ed033a2c04456920915f232841468a4c833b023c1e280d71f6a22b20b4c683025a03b20a1c933011e2a5410c81431e8629320a2c7710c5e44320a1c933011e2a5429a86b50c5e44342a58b1081af26740478a9512663634358899d011e2a5410880d7161205f414881d881af035c0e888ac81af267406b80ed0b621acc499808f152a332c52640d7933a22b40478a95052224cc1088fed13fa035c2a08f7324122c7a06bc99d011e24cc589822904f6023c54a821117d214e458082910285023e11880ed011e2c0430980d7161207bc13591fb05560a4c12f40d7811e2c046608b1301da2c5c499899d24922c42047c35b01ae2c24076847b0b522b1c01a83e9162e26742ed8ef7149a0a3c04740d781da035c38a8ac681af320c55e402d910a3fb40df4027805a071c54381bf1d66009a016c02d12fe071c54381bf03762a2c1149055005f09bc2868d90805b073c54281bb151625fc29c81c7150e06fc12887dd151a1a0c3a587510e921c3c342862f0dca244c82a8b7702fa3c3c2b485b10a9e151c72681af036612bc2c584b5096e0644044802d005e0674814867b04b629fc0b4814508d6035c1e541cf837e071c0cc8a86838f06ec545854d039e2a140df81c7151a04444bf81bb1516244c5bb91d30e61071e34187510c5e06ec54581c712fe2ddc48941c7838e073e0dd8a8b0b7215346139013122506fe00a8a8d01f310540df8a870a1a03e20dfc1bb151627747f88912837706ec97281bf02362a320e3cb17150906fe0dd8a87122604b403f89dc837714240dd8a850332005454641bb951a2af40df81bb0e8506fe341874b0e1e05ec7c68a8883772a341368abc83432b4c2a58ad4833309b402c4197844e09c20c7ce2724923af2001c0030a3505de001870282d3000c24a414580063c82048c003043901662838059097a051202cc5072066374402c8dd501220c040b440918a0e05dc60485cd097a13cc11e8d1b031e141c182817709e6056c8198dd100b20b8c17382f905ee12f42ac8ddb1cc230242e684bd047a331c6c891630c5a23840488e76831f141c8198dd100b205a46ea40598a0e12f417f90d31b36370c02c8349190d05de28384bd0b9a34520b4c3431b85056e0ad84bd0a0e05120adc50700220bdc0ad8dd501ba376c1808dc306760d0c6e8415b860e03746ed404f851a013a0a2c1a12371) (ReplayFast.packedGroup 6 0x4ec07f8c04809f10fc5ab8ab7051a3b2c30e857d0afe013c08b403f96ae25444dd87071cb608446c6809b18c200fc358817b143a019479f8235027a2fe45b7814f0b062ba421e829e8133105c5ab8ab7051a0264027805f0db210fc2114099889e0a342c485bb050a2c3c79f86b12316053c4a891370bb22d6203bcab7009e00245a088d116ae1c1c04c828d0896274c0628b0f1d2a2ba427b8023045e19fc0a78076818b2cbc76b80a1829e1db479f8076813302642218b4081330a347d9895116b20864696404f887e026420b8ab7051a013c5a08067194218142c0876d05461b6420e404f882e1c1c55b80a1009d02662988b56809f25445ab828d16b2013c2a582190bb22c3c85786b10afa026404e40a1814216f42dd902f143a40c458740a18c1e002405083710c0a1db415189ee81432adc146804507f22ba427b843d00be128c22788d0813310f44688c1515d101fe55b89511b1a1abc71e86b11e7e1a1c55b829108f614fc22180230c3a2ba42be85830c0a3d5422a8c9900cd01e62a1868c80ef3fb406181c91439015e047893109e2248a024c071021a01247b3807915262a6403b8071152e015c0168351246a0dcc3868a911c7a3acc7c9808e80f301247b3807703d601c203bd16d009301c40248a9900f2012454c807100ee14240474077922a0654270825100ee01c203cc12d13bd01260248a9300f22a4448a80711d66023c79684f1130200b402b888680f30dcc2218049152614d42d586190c5e432454b404980e20414038810d15322a5c2a5852d005a16b42228bf10c5e01e40478505023e012447f90df152101e604e876d0a96309a038ca9b122a01e44c08071152614fc4438d17005a11140e88d111dc20a3c514407180e22f5203cc5b1162e2a4c54b88a301ba3c0a038c17d00e101ce17187d51dc210fc00440718e1e3e3454b4051846a48548fc826b068a416a01bc8551c0a2112017c611044e150c39a80278d1a0022005d1770b4d0026005805107fe00dc017910f154a01cc54f8071153a0dcc00483f5004e0b6480b8aa280e301c4005407380160394028c00b00a201c6759802f081e00dc550860b1d52245c03f89e080a300bc005847300a22a3c54e845d020a09ec20a81ad004d0146118800a805f002c104802e809317148fb402f805e0124005827b00ea01c402882db140d0146005827b00120a5c017829500a20402038c297005e002c004829504f60404024893b00a304340a0818900e6360a024c0091fda01244e780091fda012402888f512c605f404d8a0880a300247f6805080a704f414381f280a300240058057009227ac47a828d0b560a5c10f853b01ce187450586090a8601448878515140a01c44fb4049852e094400582950092014c039818280a7012400580090a76014c222807900ae24940d080a080f3002c00480570379014e005810500a614ec2d5809901ce01e416c8a3a80f3014c7cc853b0b56039c050854b14b2151c10c800b0b8a14348fb80791f621c3c399816f005501e600585c50a1a47dc257858d00f243440c88337001d02860a290248133014c02485bd15aa0b6403e828d14b9015e068840903560e34895405380a6002416a81c30141014e29d84c9120a0a3449f8c8480a302647da404980161454004800b0092166440440499f6e002e0058049005e0052024c049001600bc0f7404980a2015c06c800b0d061d2c7658f3f00a601244d48b35036e0a0c00d8a0b018a2cc206cc00b0d063bdc02985a90aba42cc7f189a7051e185c1ad844515a50316135815a80af0144029800b00ae296c482924912e1015e028800914ba37fc5db4053962e002a028c009172e002402882211655014658e800b0b62175c3a8862f196a2ca2024c2210011002e004800b0092426c06291308093002c4d58a5f051e0144596894302fa14ec2d586190cae066c59b81b71efa2ea41a481d680170024005805314be002c4a18051165a14ec2d58009088a012459c80e7232e2a9a024c02f141a002c52f800900a22cb429d85ab0a86465c3f58aa6801700247f68051165a015c56b82d9226205ec52f853b0b56002450685bd045a002c024870d0cae38f455a8aa7166e12cc3b2851d167208cc83c404980a22cb429d84d0801728340288b2d00ae2b5c16c817b0a76002c38684d0801701445968a5f00ae2b5c592806315fa08b42de8187030201240768e3d0d323a8412b845501aa002a031d2bd255d015e7088008809300244a18a5f00a22cb429d805702f62dcc386869922a2012202bc94300a22cb429d85ab0012015c38686570d324544506823523f22dbc55391311569015e0288b2d00124aec029c68115ad014600480510312250c84e8d7316722b5c89885370b5a297c0738aa7130a47e40768ff11419014602989ab14be2cdc0db80511672152c147929b1286084c02e9131058e14940ea8733219d014e00485ad1a2e2b5a028ccc1164a26ac0048a5f017e2b5c59b8ee500933fb4506402f9fda0026028823100120144029883b116e22244278211009221940968229117a3cb401788b8809320ec004884f0422014c45b853d0b56014403190d90cfa395422a88b91d66036472e80348013014c45b805100c6037c07980090372015c50992c5169205ec06d85ab01f201244368aa080af00240dc80f301be)) (q (ReplayFast.packedGroup 6 0x3fb40178b1700760134341874b006a16a402789c30c39013e7b88fe31d1d013600a802f01ee005c0b24015807600bc00a852b009a03dc0c280db018a3fe2026c02f002a150458b86830ea218bc01d80c1146632d44bd4015805e2c5c01d80150bf610e40268511009e3fe458b8871018228cc68b844b01be289a027c6830ba216c442b404d805e10e458b89c31ff200bc0268d17005e00ec58b86830ea619e4026844b018225ec0678c97001101360178b17027d005612e802f162e00ec02680f7030a00546918164809b174c30a89c30bfe179c43881b91ff100ee0178cc10b62092c01d804f009a270c039817f031e34fa026c04f0076092c0178013236a00542d88cc1033201344e18073827e2e3a027c5b1002600bc125803b009e33044e18b8f1d1e16c4009802f049600ec0278cc113862e3c3fb85911ee1013e21c85eb0bde33040279257080a0374039404f908e38749248e1e809b211c3e291d51c3900ee58b802f809e013401d802f1b7e028482281dc809f013401d802f01420d6c6f9404d807600bc0508e9b009e3fe4009802f0076013402780770142043c4668853249219a44674077806a028474d8ff8809f00ec822404d807600bc0508e9b208a037477080a11c0100ee01d80a1005e233201dc02f009a01dc01785430076027c00a403b80ee065c2a1807702be00bc0508e7b06ee28d47fc804f007501de050802f118201dc2a186830ea2197c01780130142020400a8869044e3814465850b1af64772040c531014200bc03b86830e9238f443d80811ff2074c73d40818142490444880bb1f06223203bc02f009b3f8c05088ce805f0974009802f172e028403b8a6f1fda028459f86830e9238f450d822d1d4230fc803843716a201340044077814201dc7f18a6c80ef09740098b9701423f8c59e8fed0d061d2471e80a1143208b461f91c51dae2d3c004804d161500f61588bb702b2465c2f985fb0b4a166401e870a809f028403b819c807714c4536402f9fda088400a4013802600bc58b8d171066026423d8d170c862c5c7fc80c911f1004e017809908f602840dd835b00260114027402f813211ec0508035007620fc484892901320fa42d885d50eaa1a1c3a986790e9238f40508799010615740698ee10a7e048c017891b1d5a3d0c040846108c60242069c0990b6217543a48e3d01420a34147891b005e23aa041c0a1013216c42ea87530cf21d4431780bd139645241b98f5107060a3c8568cd108aa117448d88eb129a002449880830302172c17c914b071e061c37483df07aa15bc540403b813211ec01a8b170076240446f83e906ea00ec04c8901162e237c06985ed0522333c481809907d2176c3a8862f01b202f41b990ad1c26242a06ccb1701ee02640b2855501be243201dc0d3162e03dc04c80d90bda0a3414788e307d2333c472803b017a05942aa88ef01bf1c9c004403b8bb61d44317809906e642b4709803a81b303dc58b809908f600d406c8ff9071605941f4855525b6002206ccb17013211ec01a88f91ff1034e58b809908f600d441b8833105e0fa41ba40998132005400b80d301ee2c5c0c68185118a02f415688e90a720d6c01a80d91ff1034e13b80a1128a057441f4099813247ec057835b0d061d2c36e918f055a24bc01a8124813302647f680a1107d02667f68b171be202640698cc111f2368c7fc40999fda20f203bc60f051a0264295807681b7063407b40d9851e00aa068c11924960022062c439075e00d2050c0c506b60282062c0151906028655e86830e961c3c36e80a1199a0542050cfed10961a0c3a5870f02f63e3445040998d061d543438f4320f6046a03fc335001101de7d38ff90f26053c21c8e8680cf14ec35b404f928a4594498403b962e23b2003ca71000e2adc4a8803b009e09dc200918f143a08b401082f9055a019c4688c43176e035457f404f80762c3c0048007156e0d6c574843d11a20ac40ac80c30bf604ec08c8bfc809b0e3c200803fa0ae4b8c0b1402184a203f40764007804223444a8803b00120a5c538828d000e2d642ec8687007e305404c8ae9087a19b42f8403f92a229c414b802111a2001c5ac821900762c3c1b892d28043234414b8b41018a2c3c7f685bb1dae28743b68f3f14e20a3403b92248033008400c403b91a200ec55b844b14e200fc062804c807f00ec5388ab7000e00fc027404d961e0a345a08fed08ba028450e403b972e00ec5a0807f14e100ee15881590076112c8d1403b84ee2e5c5a0807916b20dcc01d804d03ce465a026cb97168201e45ac837305520de45ab820b0a96375a01dc03b054e0de402640798c2201e203fc9bb00fe110c4dd8e5b1fda03441ad84f681a328742de847b051e117c0b983231e520464225919d161d03167f68a1d14e2031474a84f7006a0344004844b071e028422a843102322dc433f89d30be1028675080a1210903465a08e9515d2254411680c5077211648e281cd1ee6310c3b68217054630b419881a6818b0a345384099982a13da027cf4312a208646658b591f6626ea01fcb5916ae1abc71e86b11d961d9485485bb065e1d3c5874007956e2544146860f16ae001c00480791376396c1088d8d01363184343817b143a008c11a8b6f15d1001e2278ab7082e026408c803f1f6a017c36c804f0d62462c0a7833d000e) (ReplayFast.packedGroup 6 0xa34228802d089e05c40d385e90242016c0318049012200b41bf80c31fda0064087822d0b7a310c0e6800f0d5603540a48097032612d46618025000505c60b88150816704841bf853b089e16ac21c80b30d0e04e40a5c45908d2119c0b98151045e3d0c10b817682733944026405b81da052c0768439035e062c29d805b05b2209a02dc14500b6113403c405b835e10e409c805b0a7616ac2dc8ca11e5203e40228182831706bc08f807909e203b20a5c4390242113c228814b0056033c2dc845925762e14386414b8a76052c0a881bb051a209a0a5c5b90a7616ac65092f3051a1db40a5802c82ff3fb4064415786f6145c0cc855b0695050e062915101b100ee01d811f076104e620b8452826f105c23a4135882e0cf2095c417025500262188008824b0d940044123857a0022090c44b0011047e22480088237111c00440f3871e002206ec5e70011035e21f81b0817f110416b404b9f76068a001c04b000500c6220803080d70f8c4114065a34e107a02fc1b900d612740bf405380a609dc8ee8fb90642089c308854325022eac1db8157040645540f94053844e18442a1820b055e35ec8c385ff026e081476d404f82420022026c13900a6384409c804d000e0174029404d809a048c027813501e60854148829b0d621a1c0298a310166046c21f91ab0011013609c80f300a602fc003819b0b56017c00480dd009a10ec627811a80bf014c05f819b01e6037402980bf000e16ac02684432356046a029c0530316014c295805f028606f202fc19700a704e402980f3024a16b402f80dd009b013c09a82910c3a1ac4665804c80bf11140924053824a1114092804d009e04d406e81ab00be002422585ad0c3a186c72a86cb01ce1db479a820f029e048c06b85431f66001c029811b00ca155c7f684851d42047a02fc12500be059c0e38fed0271071e08d85ad009e047c2de81ab1941059e0de8197031614ac0a1405f80be037208bc76d0c09017e092843d0b5a013c09a828d0272113c02f9027045e045c0a7804d226e039c091408b845a16f4146861d0c363ca4913822f0d363cd42348467011609540b38e2a8027004c0e3402180260082003c013000d073e00981ce837f004c0df405f8026017a094c013025103b600980ec838b004c5c541c380262ac20dec01313a506ee009888e8373004c4c341af802621820d6c0130ac506ae0098756834f004c17441a180260e620cec0130c5901ae009806a8337004c72d419980264b320cbc013238d063e00990a28317004c8584183802642620bfc013211105e6009878c82e7004c40b416f80260fb20b5c0131599058e0098b1a82bf004c501415d8026294a0adc013160d054e0098a3682a3004c557414780262b020a2c0131085050600988c8827f004c46e413d8026216a09cc01311b504d60098abe824b004c579412380262d7a08fc0131445046e0098b4a822f004c58c410f802627a2086c01313e90406009894a81ff004c4cc40fd8026271a07cc013136903de009898e81e7004c4e240e580262d3206fc013142d03760098a7a81b7004c4be40d9802629f2069c01313b5033e0098a468193004c4b540c580262892060c013112902ee00988828143004c488409f8026268204cc013126d025600988f28123004c4904087802623f2042c0131165020e009886e8103004c49640798026229203bc01315e9013e00988db0026256403b804f172e40145a58bb7232e0d6c13b8fed0b4a08ac0c48af31446001c031802118862c6406a816280ef004c46d801306b62e5c01a8af3208e004c0ac804f00f22d7c5cb8b4b06e601cc13b80c3232e21247b1817b010a001a039c01305aa0b64003818909ba0a648bd404f8026236c00989591fda09dc5db803d1446350401082f70a0e0d82026c01312b1011e8a5800880770e24004403781d62d9a017c18522e6009e00f816519c500561358058802700541ad802f162e00dc01780150026009c07b81851ee200ec78b85f9056100ee00b8f46806f00bc02680130076009c2d88e1301ba175c3a586dd006a0054770852b02f2270c4cb8f170c220b5401b8f7513fd009e7f1803b006a011c0098015052e00ec01780270056013c5228ccf1c262942027c02f007600ac0098035002a15043088503211e021c16a901d009e1a3443991db1c2621d2027c6830e9238f400484591f12151c8258380804f00bc009804d002a00ec14780270a82184401b8965108a01dc4b04037a11e140c2a086830e921a642d8811b045a151c12a819109f5009e14786830e9238f4009803b005e26cc76b8e13133d004e026803b006a0054017801301ee05ec7ec804f0a8212ac308851102da01cc341874b0ea21d24765865f1c7a009c01b80810a6616cc1478551209218047028f89104a0cbc22a89cd10ba45a40044081806a16c4040853f13ae16cc0ca81c5035d02061478152806f00dc4b38c3f12f100de34187510cbe1d2c76580370d1a00241998ae4804f02044ca89bd0e4e009c42a4081806a35fc2d9828f139221f452080778d1a037a039c5b10056431c0398b43012a26ba039cbf502d5013e01a85a90d061d2c027861d162e01cc015828f13623f8c4d940738d061d44317865f00e64afc4b48077187e29e203bce0512d101ce4e48cb514ea2bb44b48ee5137d013e58b89c2809b))) (q (q (ReplayFast.packedGroup 6 0x59c05f809f002a001c0ae828f05b20e8200ac00300a600ba002c003002e100400a8511000900560018401002a2f44379898d05ea2bfc07480b2802b000c029803d0342001c01a816702f6007c00a80ed096213b200fc0030c22014c1558ce3007a09240638fbf1a6202cc11280fb0416013419d80a50289006e1568002802b142c09c400f827e000c007807701b20a3c07e8b97230e039400884891092007c00380731fda036405e80c5045a018c010816320560bdc26185cb0722116c01f83191b5e082c8be401184ee000a007c04d00ee003c00381670369003e05e80770b5a059c22280030022005407e800f1c9204fc0bd9196802b059c03b85ad088a17c43188003130a062407691f902850046107804d02ce01dc2d684450c32198c2f8867f0006006c07e801101b20a0c00a80c4801f003c026401181fa0044026401b809a059c2a28985031203b40cc81b303e10046076801b001f06dc06c40038006003c09f8011001e01e2008c04d001e017c0b385ad0a96004401181af013a1ccc88680a08047054c008c04d02ce003c2d6805f035e02740118bf10eda19fc33180110a961d9485480d70c0e16242dd832f08aa0a1406880488023003c02f804d035e02743b6854b02ce039c3b290a901ae181c2c485bb065e11547aa8119024603cc04c400f9fda059c001800f0022034c06c80a1043201340df87368023054c007c0970006059c14a800f028e00b408780910b5a08b4008803101ee0674114845f1b06046408180c31b3a430436340318062011e2a5804c80633fc407685bd0cc2180c3b8862f0eda1c3c4c28565000e06940334011888a00b2007c00302ce003c062810d010e16b422280e6801f003c01a8003018632f408c91891e7e1ac4222807722760202007c2950006025c0b3800f0186059c008918d09ed00461468e71206a1b2a007c19d045213ba001c0030176004400180a1019e381c003925b0056003c7f680d300c6057407980c3008e00c4070804f0159011e0b380111c0e000c067925b0056001c16c8fed00c6057406980a10456168c02380ed009619842a3850b21a1012e0c8812e808f13fc08e8e74806303cc06e9291224603b4051804c801f496c0158459001d000e0018fed000600c40088e0709ee001c2a1816700be06bc30e86b10eda03047a1918b041e053c8138085008e0504979826d01da04c40cf40478af644dc285805a800700447038031000606bc27b8167000e070403c837f0106017c11685bd018205e472784b30115000e00880311c0e13dc003925b000600b40a8810f06fe116411685bd004b045c3554003806a059c001828d0d96187435880470202052c0124047829e030c09d811900c900c60088e0709ee059c0188035008e00b4117828d00f2053c30d80031e6a3fb406181c90219011e026801100620374703800705b201f4048815100d205ec0c081871dbe3e8c066870d035e38f434c8fed021e16f411680b51d42095c076845501aa011c0254069802200c403e815102ce381c00384b305b2111491a8c850b7e1c340d780711c7a1a649468091021e43d42de822d016a095430180ed0322151c8d780691df901f60088e07000e059c14681b480630374307811b1f1d00460b3817700fa017c0d68011000e01e401880f705b205f407a4031802213dc03e81ad00be05dc0b3861d0d62026c09e401180fa01e403e817702ce047c660805f035a16b42f8867f029214440878151006209b40088070823f06b42d6813d00be1874358809b999602ea03ec1670006069c04d807d0a82330428880351bfe429c0b290cb02e6046408f85ad039a39c4015407d82ee001c0c184f7000e059c04d85bd034e05dc22285f10cfe052416c807c8293054c07b82830099026e0a481770b5a13dc07f80cf005a04342a08511046a429c026817b013505260d3817702fe001c0c184450291060e07f80cf005a05f404d804c82ff069c6608035029305247f680d28293059c30e86b102fe05dc665814882ef059c0488081012a0a44011867f028a02840bb8fed010d05de7ca804c82e7013c865417188ca023a066c02d019a012209cc2f906c1047e892801c822f12cc02640f581ea0132059c61111a5011602e80cb008a02cc2858116808b04141f98e9f008a047c1ad81ac823f04141f98e9f00be001c07684b1008a066c642838705aa482a059c0cb01660fcc08283872256017c5e182d5178a01140c7835b035a045c003882701d9045e1f98bb50bee2f0c172838705f2362c76340b387e62ed408f8105070e2f0c5e28ec50606145c09b902280cb10ec22c828d00ca390c2c38116812f059c0014019803a0dcc03b40038242113c2288003003204e40b880b3012e16b42be808101fe18147b78cca82e300b40a885ad177605267f6810e82730064001812108a2033c2d6809681670064001812108a202cc04b85ad0afa01dc04086051ede1762059c0030242114484e84f70032025e21c8f290b0e04e2012c01d0b5a0dfc09c40198006113c0908451087211640a8802b003a16b400c85f10d0e040483f85d901f2039484e80b3000d006629d853f0a6e001c07c909d01c9000e227812102e21164227817108a2048400180cf001f3fb406991c50eda0a8c0e5804c8007113c0b881a702420a340018007213a051c391804c8007) (ReplayFast.packedGroup 6 0x6c00285e3000604b49628fed02f6439405788cf11ee0ae200dd18f000d00667cc8c251551005e00a802d1f322b8c0308a408017000c00382351012000c0038017000a4394057918f0015005e0018007025a07840068017128a4b140bd8c25214a251a00bc003001a001c00a8919025a0784088823f045223a4111803517d2303a005c837103620e2003c003000e08c414a4009801a07d440d868e800f000c00b800d00120584690800701ba038c20a90a51b6e002c2e380f302ea000400c83791cb10066006921a8017001c00684771b72120c00583bd077632fc6d88bb1014e0bf4091400b811e27e45828ff1125d0026001800701ba0034061915d101204842d285990b4608e40048db908ee3fec201800b06220c747518aff05a603c47c2813a8017000c00684771e0e182420183b90186327c8ae8c47022600a41e98db100160de46da400b80060dbc1ae8089007201548e8863505663bac1774009800620242d185990b4a001c090915d01ba115403f8009015236bc85280c3193e00cc0058bb105fa32fc04980b11da636c432e8fa08017000c0618c9f0772100c6db83a3016e09140b740078006003409b801b003a00646008db90042001c2e38f07080617ec00580210032003409b8db9003a005c00d8161003e3482010c01d00e9007e001800d000e100c6db8483243500768528002800f001c0ca81708037000c00d8e8b0b8e003409b8f07080617cc2fd82951b720074005c0c322ba202457885a304720f5409592a905ea002a00ec003080636dc5ff8f070c1217cc0068045006a3a2c0b08d21090620c450a89e3181e08647cc89651b062844098813303fe07ec77e902a8037003409b80431b72006614a80178462000a00aca130005003e2f18002801b000c3ff800d06420c7400a8b790b3220246d78db50e760d3463f400d800600543ff851301c6005c09a800316f217141fd82fd0b2e104c082800f001a046c0a6801919c64a5c17080410df2002424d91408033000c305811b001e00345bc85c51fb2164c15685ff0ab607a40f1820c802f000c3ff851316f2166440485c50b26165c2098105001e0fec305801700362da400f8019024a2ec43c381128033007400c401f8e42000a00ec43d106d006655580188037000c00b80e30ffe144c5bc83fb1396000c08d8439020a2aac2e287210033409c02b40178006005415680e3001e00345bc85c51fb216642c9841307f6182c0008db3011a07a437785ff04921be4249915702350056156800f0529004e0008c51002636146244013802606a462981c51895004e6c381c51b1d00460e28db8801f38ec001400d801a000a003c46508b224ba002c1050007000c02e80050026003c002c1bd0022001c2d580050006011400a805f035e409c04240159c22000a009c1270005004600180cb081600ea007c13d000a03040cd805f000e16ac83f8144800b0d6c001c00300220014007826b002e0164076854d002616b40e78c0b01fe07fc1098be880270014007800304d6005c02c80ed0a9a16e400880150342004c0b38e90802f000c008800f23f20054009817b0342001c0b384f70c2e1a7c0338016801f00540418005002200540d08013001e001c0f6801e802f005403c400f801e03b400180050aba04242838277002e0ab412381851ca63d1c08a82f70bf2234c1bc8106801f00142a6800f000a004c00885b900323fc4064810d051e16b451f4019801e004c0088167012a020414780aa802b000c008803d232e056406182b1031a01bc938400f8006003c0158613056202ea007c005009a152c06785ad002600440b3847b001e1ccc30e81a1000a013400980150022036c7618019000d003e00880db000a02841098167001e159a00cc0a1000609dc7f680d31c26008200ac47b000a004c026854b019e0574007806a8027017c0018b97006900460268005000600448fc8189000e05ec7c6870f002647ec05780151dd1004e0028003002247e40c4800702f615740268fbd003a0062008c013000a00440c4800702f616f4768804c802700440c4801b000d00460088985000e004c00dc04d021a0014001835106e6037c5cb80828027006c009401d972e01e2009c5bd000a157400e8019002600140b38efa803b0014008801d003f011c3b69024803b000c4c2800705b200d40b38c8f021500562c2858702a9004600180050aba055a007c3730055001600781670022006c0028015049e02bc00e80810202238405f8098803b000c02991f9048e37fc003822b000a44d400f801d1319007e0b380ed004204340af80c90386086a00ec50b0dad005600780110006014c0138015030a06349064015801e004400d8005006a000c029816709ee005404a8101013227cc14780a0802b003c008801b0006184400a82ab000213dc0038005226a014c00e80ff013e032407c86e706fa11741298024803b000c3088015055600040038005003a03b409480211fb623640af401d800a000c28584f700a600d40b3803d02da06840268d75036e00ac4f9815c802b001400a8fed11610056002800323f602bc01a8053003e007407c810102b600541be8007242e008c1d3401f800a00d4001805302ce007c07f816b002a13dc4f9828f019d008e37086571fb603b40288225006d007e00191fb015e05ec002803500a6)) (q (ReplayFast.packedGroup 3 0x2e416282cb082a0014005800d04ca0984075847703fa004a000c0030012001c00790e500823fb4002817b001a002c00a812d068a000400c88c680131d0c00340058006007c00d800d000a00d40058007025a000400e808f001e081c20a8db707c6005c57640018006001c11a85c904ca000407791188003000c00382350b92098413280010036002c002812d011e082c0fe90e5015e03ac004807a801f003c003401f80061384003812d0ab6006c00582350b92007c20a8ea90be64394165802304ca098400080eb00da06a40fe80208047000c2708007025a156c1038f388043360c6c98d87040e05a200fc003000e) (q (ReplayFast.packedGroup 1 0x1c11a85c9001a09042f9841521ca02e4000818105960b1400582071b6e36c46d784770021002e00180070b92002411a8001030209042f9801b21ca) (ReplayFast.packedGroup 0 0xc13d8003214a000c00480050036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29340 : (runProg 6 (evenMask 217) (s29340,get4 s29340 0) p29340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h52 h63 h64 h76 h84 h87 h90 h93 h94 h100 h102 h117 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4607 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5478,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R (R Z6536 u28 28) u31 31),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7811,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4976 u14 14) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1464,Z5609,Z1464,Z1464⟩,⟨Z2459,(R Z6995 u28 28),Z2459,Z2459⟩,Z3508⟩,⟨⟨(R u76 Z587 76),(R (R Z5105 u84 84) u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u100 Z1846 100),Z5797,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2665,(R Z7356 u28 28),Z2665,Z2665⟩,Z3756⟩,⟨⟨(R u90 Z895 90),Z5238,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u57 Z2095 57),(R Z6136 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2936 57),(R Z7685 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4081 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4687,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1210 87),(R Z5503 u117 117),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R Z2319 u61 61),(R Z6600 u31 31),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3322,(R Z7848 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5017 u14 14) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5627,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2500,(R Z7132 u28 28),Z2500,Z2500⟩,Z3589⟩,⟨⟨Z632,(R Z5125 u84 84),Z632,Z632⟩,⟨(R u100 Z1863 100),(R Z5819 u117 117),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2740 u61 61),(R (R Z7444 u28 28) u31 31),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3801⟩,⟨⟨(R u87 Z961 87),Z5283,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2145,Z6252,Z2145,Z2145⟩,⟨(R u121 Z2961 121),(R Z7704 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4918 u14 14) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1317 90),(R Z5546 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u62 Z2360 62),(R Z6819 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3373⟩,⟨⟨(R u90 Z476 90),(R Z5036 u14 14),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1689 65),Z5650,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R Z7250 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3647⟩,⟨⟨(R Z704 u94 94),(R Z5169 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5841,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z2809 126),(R Z7512 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3839⟩,⟨⟨Z1076,Z5305,Z1076,Z1076⟩,⟨Z2204,Z6328,Z2204,Z2204⟩,⟨(R u57 Z3033 57),(R Z7745 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4343⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4956 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1389,(R Z5566 u93 93),Z1389,Z1389⟩,⟨(R u63 Z2409 63),Z6916,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3427⟩,⟨⟨(R u76 Z523 76),(R Z5060 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1746,Z5772,Z1746,Z1746⟩,⟨Z2613,Z7300,Z2613,Z2613⟩,Z3712⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5212,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u7 Z1987 7),(R Z5918 u31 31),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,(R Z7594 u28 28),Z2888,Z2888⟩,Z3876⟩,⟨⟨Z1108,Z5435,Z1108,Z1108⟩,⟨Z2242,Z6472,Z2242,Z2242⟩,⟨(R Z3120 u122 122),(R (R Z7768 u28 28) u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩,Z4435⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4631,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5484 u117 117),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u100 Z2282 100),(R (R Z6564 u28 28) u52 52),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3301 126),Z7822,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4983 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1472 u61 61),(R Z5613 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2475 u64 64),(R Z7002 u31 31),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3517⟩,⟨⟨(R u76 Z591 76),(R (R Z5109 u84 84) u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u100 Z1850 100),Z5802,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2697,(R Z7365 u31 31),Z2697,Z2697⟩,Z3762⟩,⟨⟨(R u90 Z908 90),Z5242,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u121 Z2115 121),Z6184,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2941 57),(R Z7691 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4107 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4711 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5512 u93 93),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2332,Z6652,Z2332,Z2332⟩,Z3327⟩,⟨⟨(R u65 Z430 65),(R Z5022 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1653 u94 94),Z5632,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2504,Z7176,Z2504,Z2504⟩,Z3595⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5151 u84 84),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u100 Z1867 100),(R Z5824 u117 117),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2745 u61 61),(R Z7455 u31 31),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3808⟩,⟨⟨Z976,Z5289,Z976,Z976⟩,⟨Z2161,Z6268,Z2161,Z2161⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7728 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4219⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4924 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5552 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u126 Z2380 126),(R Z6840 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3385⟩,⟨⟨(R u76 Z481 76),(R Z5040 u14 14),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1698 65),(R Z5757 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z7260 u31 31),Z2560,Z2560⟩,Z3671⟩,⟨⟨(R u7 Z716 7),(R Z5175 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1931 38),(R Z5847 u117 117),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2826,(R Z7562 u52 52),Z2826,Z2826⟩,Z3858⟩,⟨⟨Z1080,(R Z5418 u93 93),Z1080,Z1080⟩,⟨Z2212,(R Z6409 u28 28),Z2212,Z2212⟩,⟨(R u121 Z3048 121),(R (R Z7752 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4363⟩⟩,⟨⟨⟨Z290,(R Z4960 u14 14),Z290,Z290⟩,⟨Z1393,(R Z5570 u93 93),Z1393,Z1393⟩,⟨(R u63 Z2417 63),Z6921,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3443⟩,⟨⟨(R u76 Z573 76),(R Z5066 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨Z2643,(R Z7333 u28 28),Z2643,Z2643⟩,Z3725⟩,⟨⟨(R u1 Z828 1),Z5219,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1995 7),(R Z5992 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7625 u52 52),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z3880⟩,⟨⟨Z1115,Z5441,Z1115,Z1115⟩,⟨Z2254,(R Z6493 u28 28),Z2254,Z2254⟩,⟨(R u62 Z3190 62),(R (R Z7780 u31 31) u52 52),(R u62 Z3190 62),(R u62 Z3190 62)⟩,Z4451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4655,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1193,Z5489,Z1193,Z1193⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6576 u31 31),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u126 Z3305 126),Z7831,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z387,(R (R Z4987 u14 14) u117 117),Z387,Z387⟩,⟨(R u62 Z1515 62),Z5618,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2482,Z7030,Z2482,Z2482⟩,Z3527⟩,⟨⟨(R u76 Z595 76),(R (R Z5113 u84 84) u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u100 Z1854 100),(R Z5807 u117 117),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2704 100),Z7394,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3778⟩,⟨⟨Z917,Z5268,Z917,Z917⟩,⟨(R u121 Z2123 121),(R Z6200 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7695 u28 28) u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4906 u14 14) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1251 57),(R Z5516 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2342,Z6680,Z2342,Z2342⟩,Z3339⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),(R Z5026 u14 14),(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨(R Z1658 u94 94),Z5638,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2509 57),(R Z7193 u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3615⟩,⟨⟨Z683,(R Z5159 u84 84),Z683,Z683⟩,⟨(R u38 Z1873 38),Z5829,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R Z7459 u31 31) u52 52),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3826⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5294 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2185 u122 122),(R Z6288 u52 52),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7734 u28 28) u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4235⟩⟩,⟨⟨⟨Z141,(R Z4930 u14 14),Z141,Z141⟩,⟨Z1341,(R Z5556 u93 93),Z1341,Z1341⟩,⟨(R u126 Z2393 126),(R Z6844 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3412⟩,⟨⟨(R u90 Z485 90),(R Z5045 u14 14),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1704 65),Z5762,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2586 u52 52),Z7271,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3677⟩,⟨⟨Z778,(R Z5181 u84 84),Z778,Z778⟩,⟨(R u38 Z1942 38),Z5854,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2836 63),(R Z7578 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3862⟩,⟨⟨Z1098,(R Z5424 u93 93),Z1098,Z1098⟩,⟨Z2224,Z6428,Z2224,Z2224⟩,⟨(R Z3069 u127 127),(R (R Z7757 u28 28) u52 52),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z4966 u14 14) u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u76 Z1426 76),(R Z5575 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6931,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3470⟩,⟨⟨(R u76 Z577 76),(R Z5070 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1788 u36 36),(R Z5783 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2655,Z7338,Z2655,Z2655⟩,Z3733⟩,⟨⟨(R u65 Z847 65),(R Z5227 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z2032 38),Z6020,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2925,(R (R Z7643 u28 28) u31 31),Z2925,Z2925⟩,Z3884⟩,⟨⟨(R Z1124 u94 94),Z5468,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2269,Z6504,Z2269,Z2269⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7787 u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4667,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1200,(R Z5495 u117 117),Z1200,Z1200⟩,⟨Z2302,(R Z6588 u31 31),Z2302,Z2302⟩,⟨Z3318,(R Z7842 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z405 1),(R Z5013 u14 14),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1620,Z5622,Z1620,Z1620⟩,⟨Z2488,Z7052,Z2488,Z2488⟩,Z3572⟩,⟨⟨Z599,(R Z5120 u84 84),Z599,Z599⟩,⟨(R u100 Z1858 100),(R Z5812 u117 117),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2723,Z7436,Z2723,Z2723⟩,Z3784⟩,⟨⟨(R Z940 u23 23),Z5275,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2131,Z6232,Z2131,Z2131⟩,⟨(R u121 Z2957 121),(R Z7699 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4165 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4912 u14 14) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5542 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2348,(R Z6796 u28 28),Z2348,Z2348⟩,Z3353⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5031 u14 14),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u1 Z1668 1),(R Z5643 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),(R Z7238 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩,⟨⟨(R Z699 u94 94),(R Z5165 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5835,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u62 Z2787 62),Z7485,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3830⟩,⟨⟨Z1041,Z5300,Z1041,Z1041⟩,⟨Z2189,Z6308,Z2189,Z2189⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7738 u28 28) u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4934 u14 14),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1365 u28 28),(R Z5561 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2404 63),Z6870,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3420⟩,⟨⟨(R Z514 u12 12),(R (R Z5051 u14 14) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u38 Z1729 38),Z5768,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2608 u122 122),Z7289,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3706⟩,⟨⟨(R u76 Z796 76),(R (R Z5188 u84 84) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u38 Z1950 38),Z5860,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u87 Z2858 87),(R Z7590 u28 28),(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z3868⟩,⟨⟨Z1102,(R Z5428 u93 93),Z1102,Z1102⟩,⟨Z2238,Z6445,Z2238,Z2238⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7763 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4972 u14 14) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u90 Z1433 90),(R (R Z5581 u93 93) u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z6972 u28 28),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3498⟩,⟨⟨(R u76 Z581 76),(R (R Z5098 u84 84) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u100 Z1799 100),Z5791,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2661,Z7342,Z2661,Z2661⟩,Z3739⟩,⟨⟨(R u65 Z856 65),(R (R Z5231 u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R Z6068 u31 31),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z2929,(R Z7656 u31 31),Z2929,Z2929⟩,(R Z4055 u14 14)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5474,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u100 Z2273 100),Z6524,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3201 126),(R (R Z7792 u31 31) u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4575 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4611,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5479,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u76 Z2278 76),(R Z6544 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7814,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4977 u14 14) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5610,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2461,(R Z6996 u28 28),Z2461,Z2461⟩,Z3510⟩,⟨⟨(R u76 Z588 76),(R (R Z5106 u84 84) u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u100 Z1847 100),(R Z5798 u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2693,(R Z7357 u28 28),Z2693,Z2693⟩,Z3757⟩,⟨⟨Z897,Z5239,Z897,Z897⟩,⟨(R u57 Z2099 57),Z6145,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2937 57),(R (R Z7688 u28 28) u31 31),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4083 u14 14)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4695 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 Z1212 87),(R Z5504 u117 117),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2320 u61 61),Z6632,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3323,Z7850,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),(R Z5018 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1638,(R Z5628 u117 117),Z1638,Z1638⟩,⟨Z2501,(R Z7139 u31 31),Z2501,Z2501⟩,Z3591⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5148 u84 84),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u100 Z1864 100),Z5820,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2741 u61 61),(R Z7448 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3803⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5286,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2151,(R Z6256 u28 28),Z2151,Z2151⟩,⟨(R u121 Z2962 121),Z7715,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4919 u14 14) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1322 90),(R (R Z5547 u93 93) u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6829 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3375⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5037 u14 14),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u65 Z1692 65),Z5754,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z7252 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3649⟩,⟨⟨(R u7 Z707 7),(R Z5170 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u38 Z1925 38),(R Z5843 u117 117),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 Z2813 126),(R Z7513 u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3840⟩,⟨⟨Z1077,(R Z5307 u117 117),Z1077,Z1077⟩,⟨Z2207,(R Z6368 u31 31),Z2207,Z2207⟩,⟨(R u57 Z3034 57),(R (R Z7746 u28 28) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4957 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1390,(R Z5567 u93 93),Z1390,Z1390⟩,⟨(R u63 Z2411 63),Z6918,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3428⟩,⟨⟨(R u76 Z529 76),(R Z5063 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u100 Z1752 100),Z5774,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2632,Z7304,Z2632,Z2632⟩,Z3713⟩,⟨⟨Z811,Z5214,Z811,Z811⟩,⟨(R u7 Z1990 7),Z5972,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z7595 u28 28) u52 52),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z3877⟩,⟨⟨Z1109,Z5436,Z1109,Z1109⟩,⟨Z2243,Z6476,Z2243,Z2243⟩,⟨(R Z3121 u122 122),(R Z7771 u31 31),(R Z3121 u122 122),(R Z3121 u122 122)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4635 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5485,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6565 u28 28),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u126 Z3302 126),Z7824,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4984 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5614,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R Z2477 u64 64),(R Z7003 u31 31),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3519⟩,⟨⟨(R u76 Z592 76),(R (R Z5110 u84 84) u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u100 Z1851 100),(R Z5803 u117 117),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2698 100),Z7380,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3763⟩,⟨⟨Z909,(R Z5243 u117 117),Z909,Z909⟩,⟨(R u121 Z2117 121),Z6188,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),(R Z7692 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4111 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4715 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,(R Z5513 u93 93),Z1235,Z1235⟩,⟨Z2334,Z6656,Z2334,Z2334⟩,Z3328⟩,⟨⟨(R u65 Z431 65),(R Z5023 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1654 u94 94),(R Z5634 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2505,(R Z7179 u31 31),Z2505,Z2505⟩,Z3596⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5154 u84 84),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u100 Z1868 100),Z5825,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2772,(R Z7456 u31 31),Z2772,Z2772⟩,Z3809⟩,⟨⟨Z982,Z5290,Z982,Z982⟩,⟨Z2162,Z6272,Z2162,Z2162⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7729,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4223⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4927 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5553 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u126 Z2384 126),(R Z6841 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3386⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z5042 u14 14),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u65 Z1700 65),Z5758,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2581 u52 52),(R Z7261 u31 31),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3672⟩,⟨⟨(R u7 Z720 7),(R Z5176 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1936 38),(R Z5848 u117 117),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2827 63),(R Z7566 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3859⟩,⟨⟨Z1081,(R Z5421 u93 93),Z1081,Z1081⟩,⟨Z2215,(R Z6412 u28 28),Z2215,Z2215⟩,⟨(R u121 Z3058 121),(R Z7753 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4961 u14 14),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u90 Z1421 90),(R Z5572 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 Z2420 63),(R Z6923 u31 31),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3445⟩,⟨⟨(R u76 Z574 76),(R Z5067 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1763 u102 102),(R Z5779 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2645,Z7335,Z2645,Z2645⟩,Z3727⟩,⟨⟨(R u65 Z840 65),Z5220,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),(R Z5996 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2910,(R Z7628 u52 52),Z2910,Z2910⟩,Z3881⟩,⟨⟨Z1118,Z5465,Z1118,Z1118⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6496 u28 28),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u62 Z3191 62),(R Z7781 u31 31),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4659 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1195,(R Z5490 u117 117),Z1195,Z1195⟩,⟨(R u76 Z2287 76),(R Z6577 u31 31),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3306 126),Z7836,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4988 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u87 Z1584 87),Z5619,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2484,Z7033,Z2484,Z2484⟩,Z3528⟩,⟨⟨(R u76 Z596 76),(R Z5117 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u100 Z1855 100),Z5808,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u100 Z2706 100),(R Z7413 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3780⟩,⟨⟨Z919,Z5270,Z919,Z919⟩,⟨(R u121 Z2125 121),Z6209,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2954 121),(R Z7696 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4907 u14 14) u84 84) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1254 57),(R (R Z5517 u93 93) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2344,Z6688,Z2344,Z2344⟩,Z3341⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5027 u14 14),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1659,(R Z5639 u117 117),Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z7217 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3616⟩,⟨⟨Z687,(R Z5160 u84 84),Z687,Z687⟩,⟨(R u38 Z1879 38),Z5830,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u62 Z2781 62),Z7463,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3827⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5295,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2186 u122 122),Z6292,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3020 57),(R (R Z7735 u28 28) u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4931 u14 14),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1355,(R Z5557 u93 93),Z1355,Z1355⟩,⟨(R Z2396 u102 102),(R Z6845 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3413⟩,⟨⟨(R u90 Z486 90),(R (R Z5047 u14 14) u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1706,(R Z5764 u117 117),Z1706,Z1706⟩,⟨Z2602,Z7277,Z2602,Z2602⟩,Z3689⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5184 u84 84),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u38 Z1945 38),Z5855,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u63 Z2839 63),(R Z7586 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3863⟩,⟨⟨Z1099,(R Z5425 u93 93),Z1099,Z1099⟩,⟨Z2233,Z6432,Z2233,Z2233⟩,⟨Z3071,(R Z7759 u28 28),Z3071,Z3071⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4969 u14 14) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1427,(R (R Z5577 u93 93) u117 117),Z1427,Z1427⟩,⟨(R (R Z2450 u79 79) u127 127),Z6945,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3471⟩,⟨⟨(R u76 Z578 76),(R Z5071 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1790 u36 36),(R Z5784 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2658,Z7339,Z2658,Z2658⟩,Z3735⟩,⟨⟨(R u65 Z851 65),(R Z5228 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z2044 38),Z6052,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2926,(R Z7647 u28 28),Z2926,Z2926⟩,Z3885⟩,⟨⟨(R Z1126 u94 94),(R Z5469 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2270 100),Z6508,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3195 126),(R Z7788 u31 31),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1203 u23 23),Z5496,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2310,(R Z6589 u31 31),Z2310,Z2310⟩,⟨Z3319,(R Z7844 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),(R Z5014 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5623,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2489,(R Z7097 u28 28),Z2489,Z2489⟩,Z3574⟩,⟨⟨Z615,(R Z5121 u84 84),Z615,Z615⟩,⟨(R u100 Z1859 100),Z5814,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2729,Z7437,Z2729,Z2729⟩,Z3786⟩,⟨⟨(R Z942 u23 23),Z5278,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2136,Z6236,Z2136,Z2136⟩,⟨(R u121 Z2958 121),(R Z7700 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4173 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4913 u14 14) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1276 121),(R Z5543 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2351 62),(R Z6804 u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3355⟩,⟨⟨(R u76 Z470 76),(R (R Z5032 u14 14) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u1 Z1672 1),Z5645,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),(R Z7239 u31 31),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3642⟩,⟨⟨(R Z701 u94 94),(R Z5166 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z5838,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7487,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3833⟩,⟨⟨(R Z1044 u23 23),Z5301,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2194,(R Z6316 u31 31),Z2194,Z2194⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R (R Z7739 u28 28) u31 31) u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4319⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4935 u14 14),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1373,(R (R Z5562 u93 93) u117 117),Z1373,Z1373⟩,⟨Z2406,(R Z6879 u52 52),Z2406,Z2406⟩,Z3422⟩,⟨⟨(R Z515 u12 12),(R (R Z5052 u14 14) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u38 Z1730 38),Z5769,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2610 u122 122),Z7291,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3707⟩,⟨⟨(R u76 Z797 76),(R Z5190 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u7 Z1981 7),(R Z5864 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z7591 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z3873⟩,⟨⟨Z1103,(R Z5429 u93 93),Z1103,Z1103⟩,⟨Z2239,Z6452,Z2239,Z2239⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7764 u28 28) u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4973 u14 14) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5582 u93 93) u117 117),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2454,(R Z6973 u31 31),Z2454,Z2454⟩,Z3500⟩,⟨⟨(R u76 Z583 76),(R Z5099 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1805,(R Z5792 u117 117),Z1805,Z1805⟩,⟨Z2662,Z7346,Z2662,Z2662⟩,Z3741⟩,⟨⟨Z864,(R Z5232 u93 93),Z864,Z864⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨Z2930,Z7669,Z2930,Z2930⟩,(R Z4063 u14 14)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5475,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2274,(R Z6528 u52 52),Z2274,Z2274⟩,⟨(R u126 Z3202 126),(R Z7793 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5481,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u100 Z2279 100),(R Z6548 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7819,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4981 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5611,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2463,(R Z6998 u28 28),Z2463,Z2463⟩,Z3512⟩,⟨⟨(R u76 Z589 76),(R (R Z5107 u84 84) u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u100 Z1848 100),Z5799,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2694,(R Z7361 u28 28),Z2694,Z2694⟩,Z3759⟩,⟨⟨(R u90 Z899 90),Z5240,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2105,Z6172,Z2105,Z2105⟩,⟨(R u57 Z2939 57),(R Z7689 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4099 u14 14)⟩⟩,⟨⟨⟨Z35,Z4699,Z35,Z35⟩,⟨(R u87 Z1217 87),Z5506,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R Z2321 u61 61),Z6636,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3324,(R Z7852 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z427 65),(R Z5019 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1649,Z5629,Z1649,Z1649⟩,⟨Z2502,(R Z7140 u31 31),Z2502,Z2502⟩,Z3593⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5149 u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u100 Z1865 100),Z5821,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R Z2743 u61 61),(R (R Z7451 u28 28) u52 52),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3805⟩,⟨⟨Z971,Z5287,Z971,Z971⟩,⟨Z2157,(R Z6260 u31 31),Z2157,Z2157⟩,⟨(R u121 Z2963 121),Z7717,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4922 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1328 90),(R Z5548 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6837 u52 52),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3382⟩,⟨⟨(R u76 Z479 76),(R (R Z5038 u14 14) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1694 65),Z5755,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z7253 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩,⟨⟨(R u7 Z710 7),(R Z5172 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u38 Z1926 38),Z5844,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u126 Z2816 126),(R Z7520 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3841⟩,⟨⟨Z1078,(R Z5308 u117 117),Z1078,Z1078⟩,⟨Z2208,Z6404,Z2208,Z2208⟩,⟨(R u121 Z3046 121),(R Z7747 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z4958 u14 14),Z247,Z247⟩,⟨Z1391,(R (R Z5568 u93 93) u117 117),Z1391,Z1391⟩,⟨(R u63 Z2413 63),Z6919,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3430⟩,⟨⟨Z535,(R Z5064 u84 84),Z535,Z535⟩,⟨(R u100 Z1753 100),(R Z5775 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2635 u52 52),Z7306,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3716⟩,⟨⟨(R u1 Z817 1),Z5215,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1992 7),Z5980,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7596 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z3878⟩,⟨⟨Z1112,Z5437,Z1112,Z1112⟩,⟨Z2245,Z6484,Z2245,Z2245⟩,⟨(R Z3123 u122 122),(R Z7778 u31 31),(R Z3123 u122 122),(R Z3123 u122 122)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4639,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z1177 87),Z5486,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u76 Z2284 76),(R Z6568 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3303 126),(R Z7825 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4985 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1504 62),Z5615,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2480 u64 64),(R Z7008 u31 31),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3521⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u100 Z1852 100),Z5804,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2700 100),Z7382,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3775⟩,⟨⟨(R u90 Z910 90),Z5244,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2119 121),Z6192,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),(R Z7693 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4113 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4723,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1248 57),(R Z5514 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,Z6664,Z2336,Z2336⟩,Z3333⟩,⟨⟨Z436,(R Z5024 u14 14),Z436,Z436⟩,⟨(R Z1655 u94 94),Z5635,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2506,Z7183,Z2506,Z2506⟩,Z3613⟩,⟨⟨Z679,(R Z5155 u84 84),Z679,Z679⟩,⟨(R u100 Z1869 100),Z5826,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u62 Z2774 62),(R Z7457 u31 31),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3823⟩,⟨⟨(R Z991 u28 28),Z5292,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z2180,Z6276,Z2180,Z2180⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7732 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4227⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4928 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5554 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u126 Z2386 126),(R Z6842 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3388⟩,⟨⟨(R u90 Z483 90),(R (R Z5043 u14 14) u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1701 65),Z5759,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2582 u52 52),(R (R Z7263 u31 31) u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3674⟩,⟨⟨(R u7 Z723 7),(R Z5178 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u38 Z1937 38),Z5850,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2830 63),(R Z7568 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3860⟩,⟨⟨Z1087,(R Z5422 u93 93),Z1087,Z1087⟩,⟨Z2220,(R Z6416 u31 31),Z2220,Z2220⟩,⟨(R u121 Z3059 121),(R Z7754 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4962 u14 14) u117 117),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5573 u93 93) u117 117),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2423,Z6924,Z2423,Z2423⟩,Z3446⟩,⟨⟨(R u76 Z575 76),(R Z5068 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1765,Z5780,Z1765,Z1765⟩,⟨Z2646,Z7336,Z2646,Z2646⟩,Z3729⟩,⟨⟨(R u65 Z843 65),(R Z5225 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),Z6004,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2922,(R Z7632 u52 52),Z2922,Z2922⟩,Z3882⟩,⟨⟨Z1121,Z5466,Z1121,Z1121⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6497 u31 31),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u62 Z3192 62),(R Z7783 u31 31),(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4663,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1197,Z5491,Z1197,Z1197⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6580 u31 31),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R Z3315 u127 127),(R Z7838 u52 52),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4989 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5620,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2485,(R Z7036 u52 52),Z2485,Z2485⟩,Z3531⟩,⟨⟨(R u76 Z597 76),(R Z5118 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u100 Z1856 100),Z5809,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2709 100),(R Z7434 u28 28),(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3782⟩,⟨⟨Z926,Z5272,Z926,Z926⟩,⟨(R u121 Z2126 121),Z6212,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),(R Z7697 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4908 u14 14) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5518 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2346,(R Z6696 u52 52),Z2346,Z2346⟩,Z3351⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5029 u14 14),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u1 Z1663 1),Z5640,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),Z7233,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3617⟩,⟨⟨Z689,(R Z5162 u84 84),Z689,Z689⟩,⟨Z1897,(R Z5832 u117 117),Z1897,Z1897⟩,⟨(R u62 Z2783 62),Z7467,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3828⟩,⟨⟨Z1023,Z5296,Z1023,Z1023⟩,⟨(R Z2187 u122 122),Z6300,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3021 57),(R (R Z7736 u28 28) u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4243⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4932 u14 14),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5559 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2401,(R (R Z6846 u28 28) u52 52),Z2401,Z2401⟩,Z3415⟩,⟨⟨Z493,(R Z5048 u14 14),Z493,Z493⟩,⟨Z1712,Z5765,Z1712,Z1712⟩,⟨Z2605,Z7284,Z2605,Z2605⟩,Z3691⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5185 u84 84),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u38 Z1948 38),(R Z5857 u117 117),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z2842 63),(R (R Z7588 u28 28) u31 31),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3864⟩,⟨⟨Z1100,(R Z5426 u93 93),Z1100,Z1100⟩,⟨Z2236,Z6440,Z2236,Z2236⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7761 u28 28) u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4970 u14 14) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u76 Z1430 76),(R Z5578 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6961 u28 28),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3472⟩,⟨⟨(R u76 Z579 76),(R Z5094 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u100 Z1793 100),Z5786,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2659,Z7340,Z2659,Z2659⟩,Z3737⟩,⟨⟨(R u65 Z853 65),(R Z5229 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2055 u36 36),Z6056,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2927,(R (R Z7650 u28 28) u52 52),Z2927,Z2927⟩,Z3886⟩,⟨⟨(R Z1127 u94 94),Z5471,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2271,Z6512,Z2271,Z2271⟩,⟨(R u126 Z3197 126),(R (R Z7789 u31 31) u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4679 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1205 u23 23),Z5497,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2316 u61 61),(R Z6592 u31 31),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3320,(R Z7846 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z418 65),(R Z5015 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5625,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2495,(R Z7119 u31 31),Z2495,Z2495⟩,Z3575⟩,⟨⟨(R Z621 u14 14),(R (R Z5123 u84 84) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u100 Z1860 100),Z5817,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2732,Z7440,Z2732,Z2732⟩,Z3787⟩,⟨⟨(R Z943 u23 23),Z5280,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2138,Z6244,Z2138,Z2138⟩,⟨(R u121 Z2959 121),(R Z7701 u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4175 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4914 u14 14) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1277 121),(R Z5544 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2354 62),(R Z6808 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3357⟩,⟨⟨(R u90 Z472 90),(R Z5033 u14 14),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u1 Z1674 1),(R Z5647 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),Z7245,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3644⟩,⟨⟨(R Z702 u94 94),(R Z5167 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R Z5839 u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u62 Z2790 62),(R Z7491 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3835⟩,⟨⟨(R Z1046 u23 23),(R Z5303 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2196,Z6324,Z2196,Z2196⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7740 u28 28) u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4335⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4952 u14 14) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1375,(R Z5563 u93 93),Z1375,Z1375⟩,⟨(R u63 Z2407 63),(R Z6883 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3424⟩,⟨⟨(R Z518 u12 12),(R Z5054 u14 14),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u100 Z1740 100),(R Z5770 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2611 u122 122),Z7296,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3708⟩,⟨⟨Z800,(R Z5208 u93 93),Z800,Z800⟩,⟨(R u7 Z1984 7),Z5866,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2878,(R Z7592 u28 28),Z2878,Z2878⟩,Z3874⟩,⟨⟨Z1105,Z5433,Z1105,Z1105⟩,⟨Z2240,(R Z6460 u31 31),Z2240,Z2240⟩,⟨(R Z3118 u122 122),(R Z7765 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩,Z4429⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4974 u14 14) u93 93),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u76 Z1439 76),(R Z5584 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2455,Z6976,Z2455,Z2455⟩,Z3501⟩,⟨⟨(R u76 Z585 76),(R Z5100 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5794,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2663,Z7349,Z2663,Z2663⟩,Z3753⟩,⟨⟨Z877,(R Z5233 u93 93),Z877,Z877⟩,⟨(R u57 Z2086 57),Z6112,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2933 57),(R Z7676 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4067 u14 14) u93 93)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5476,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u76 Z2275 76),Z6532,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3207 126),(R (R Z7796 u31 31) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4623,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5482,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u76 Z2281 76),(R Z6552 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7821 u52 52),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4982 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5612,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2472,(R (R Z6999 u28 28) u52 52),Z2472,Z2472⟩,Z3515⟩,⟨⟨(R u76 Z590 76),(R (R Z5108 u84 84) u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u100 Z1849 100),Z5800,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u100 Z2695 100),(R Z7364 u31 31),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3760⟩,⟨⟨(R u90 Z907 90),Z5241,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u121 Z2112 121),Z6176,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2940 57),(R Z7690 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4703,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1223,(R Z5511 u93 93),Z1223,Z1223⟩,⟨Z2323,Z6644,Z2323,Z2323⟩,Z3326⟩,⟨⟨(R u65 Z428 65),(R Z5021 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1651,Z5630,Z1651,Z1651⟩,⟨Z2503,(R Z7165 u52 52),Z2503,Z2503⟩,Z3594⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5150 u84 84),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u100 Z1866 100),Z5823,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2744 u61 61),(R Z7452 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3806⟩,⟨⟨Z973,(R Z5288 u117 117),Z973,Z973⟩,⟨Z2159,Z6264,Z2159,Z2159⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7725 u52 52),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4215⟩⟩,⟨⟨⟨Z87,(R (R Z4923 u14 14) u93 93),Z87,Z87⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5549 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 Z2377 126),(R (R Z6839 u28 28) u31 31),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3384⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5039 u14 14),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u65 Z1695 65),Z5756,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),(R Z7256 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3663⟩,⟨⟨(R u7 Z714 7),(R Z5173 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u38 Z1928 38),Z5845,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2825,(R (R Z7529 u28 28) u52 52),Z2825,Z2825⟩,Z3854⟩,⟨⟨Z1079,Z5310,Z1079,Z1079⟩,⟨Z2209,Z6408,Z2209,Z2209⟩,⟨(R u121 Z3047 121),(R Z7749 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4359⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4959 u14 14),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1392,(R Z5569 u93 93),Z1392,Z1392⟩,⟨(R u63 Z2415 63),Z6920,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3441⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5065 u84 84),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u100 Z1754 100),Z5776,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2637 u52 52),(R Z7322 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3722⟩,⟨⟨(R u1 Z823 1),(R Z5218 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1993 7),Z5984,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2902 u64 64),(R Z7621 u52 52),(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z3879⟩,⟨⟨Z1114,(R Z5439 u117 117),Z1114,Z1114⟩,⟨Z2248,Z6492,Z2248,Z2248⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7779 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4643,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1182,Z5488,Z1182,Z1182⟩,⟨(R u100 Z2285 100),(R Z6572 u31 31),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3304 126),Z7829,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4986 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1509 62),Z5617,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2481,Z7021,Z2481,Z2481⟩,Z3522⟩,⟨⟨(R u76 Z594 76),(R (R Z5112 u84 84) u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u100 Z1853 100),Z5805,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2703,Z7392,Z2703,Z2703⟩,Z3776⟩,⟨⟨(R Z913 u84 84),Z5245,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2121 121),(R Z6196 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),(R Z7694 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4115 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4904 u14 14) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1250 57),(R Z5515 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2339,Z6672,Z2339,Z2339⟩,Z3335⟩,⟨⟨Z440,(R (R Z5025 u14 14) u117 117),Z440,Z440⟩,⟨(R Z1656 u94 94),Z5636,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2507,Z7187,Z2507,Z2507⟩,Z3614⟩,⟨⟨Z680,(R Z5158 u84 84),Z680,Z680⟩,⟨Z1871,(R Z5828 u117 117),Z1871,Z1871⟩,⟨(R u62 Z2777 62),(R Z7458 u31 31),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3824⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5293,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2183 u122 122),Z6284,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3018,(R (R Z7733 u28 28) u31 31),Z3018,Z3018⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4929 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5555 u93 93) u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),(R Z6843 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3390⟩,⟨⟨Z484,(R Z5044 u14 14),Z484,Z484⟩,⟨(R u65 Z1703 65),Z5761,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,(R Z7264 u31 31),Z2585,Z2585⟩,Z3675⟩,⟨⟨Z758,(R Z5180 u84 84),Z758,Z758⟩,⟨(R u38 Z1939 38),(R Z5853 u117 117),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2833 63),(R Z7576 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3861⟩,⟨⟨Z1097,(R Z5423 u93 93),Z1097,Z1097⟩,⟨Z2222,Z6424,Z2222,Z2222⟩,⟨(R u121 Z3060 121),(R Z7756 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4964 u14 14),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u90 Z1424 90),(R Z5574 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2428,Z6925,Z2428,Z2428⟩,Z3469⟩,⟨⟨(R u76 Z576 76),(R (R Z5069 u84 84) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1787 u36 36),Z5781,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2648,Z7337,Z2648,Z2648⟩,Z3732⟩,⟨⟨(R u65 Z845 65),(R Z5226 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2030,Z6008,Z2030,Z2030⟩,⟨Z2924,(R Z7633 u28 28),Z2924,Z2924⟩,Z3883⟩,⟨⟨(R Z1123 u94 94),Z5467,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6500 u31 31),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u62 Z3193 62),(R Z7784 u31 31),(R u62 Z3193 62),(R u62 Z3193 62)⟩,Z4459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1199,Z5492,Z1199,Z1199⟩,⟨Z2295,(R Z6584 u31 31),Z2295,Z2295⟩,⟨Z3317,(R Z7840 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R Z5012 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,(R Z5621 u117 117),Z1606,Z1606⟩,⟨Z2487,Z7048,Z2487,Z2487⟩,Z3545⟩,⟨⟨(R u76 Z598 76),(R Z5119 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u100 Z1857 100),(R Z5811 u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2714 u84 84),(R Z7435 u31 31),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3783⟩,⟨⟨(R Z938 u23 23),(R Z5273 u117 117),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u121 Z2128 121),Z6216,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),(R Z7698 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4911 u14 14) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5519 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2347,Z6708,Z2347,Z2347⟩,Z3352⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u26 26),(R Z5030 u14 14),(R (R (R Z466 u12 12) u14 14) u26 26),(R (R (R Z466 u12 12) u14 14) u26 26)⟩,⟨(R u1 Z1666 1),Z5641,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),Z7237,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3619⟩,⟨⟨Z693,(R Z5163 u84 84),Z693,Z693⟩,⟨(R (R (R Z1918 u102 102) u103 103) u117 117),(R Z5833 u117 117),(R (R (R Z1918 u102 102) u103 103) u117 117),(R (R (R Z1918 u102 102) u103 103) u117 117)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z7479,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,Z3829⟩,⟨⟨Z1032,(R Z5299 u117 117),Z1032,Z1032⟩,⟨(R Z2188 u122 122),Z6304,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3022 57),(R (R Z7737 u28 28) u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4247⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4933 u14 14) u117 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5560 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2402,(R Z6847 u28 28),Z2402,Z2402⟩,Z3417⟩,⟨⟨Z506,(R Z5049 u14 14),Z506,Z506⟩,⟨(R u38 Z1718 38),Z5766,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2607 u122 122),Z7287,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3696⟩,⟨⟨(R Z783 u12 12),(R (R Z5187 u84 84) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u38 Z1949 38),(R Z5858 u117 117),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2848 u23 23),(R Z7589 u28 28),(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z3866⟩,⟨⟨Z1101,(R (R Z5427 u93 93) u117 117),Z1101,Z1101⟩,⟨Z2237,(R Z6441 u52 52),Z2237,Z2237⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7762 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 Z307 7),(R (R Z4971 u14 14) u93 93),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5579 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z6962 u31 31),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3475⟩,⟨⟨(R u76 Z580 76),(R Z5096 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u100 Z1794 100),Z5790,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2660,(R Z7341 u52 52),Z2660,Z2660⟩,Z3738⟩,⟨⟨(R u65 Z854 65),(R Z5230 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z2073 100),Z6060,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2928,(R Z7654 u31 31),Z2928,Z2928⟩,(R (R Z4051 u14 14) u84 84)⟩,⟨⟨(R Z1128 u94 94),Z5473,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u76 Z2272 76),Z6516,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3198 126),(R Z7791 u31 31),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4683,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1207 u23 23),Z5501,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R Z2318 u61 61),(R (R Z6596 u31 31) u52 52),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3321,Z7847,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R Z5016 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5626,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2498,(R (R Z7128 u28 28) u31 31),Z2498,Z2498⟩,Z3579⟩,⟨⟨Z625,(R Z5124 u84 84),Z625,Z625⟩,⟨(R u100 Z1861 100),Z5818,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2735,Z7443,Z2735,Z2735⟩,Z3789⟩,⟨⟨Z958,Z5282,Z958,Z958⟩,⟨Z2141,Z6248,Z2141,Z2141⟩,⟨(R u121 Z2960 121),(R (R Z7703 u31 31) u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4915 u14 14) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1316 90),(R Z5545 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6816 u52 52),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3359⟩,⟨⟨Z473,(R Z5034 u14 14),Z473,Z473⟩,⟨(R u1 Z1675 1),(R Z5648 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),(R (R Z7248 u28 28) u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3645⟩,⟨⟨(R Z703 u94 94),(R (R Z5168 u84 84) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z5840,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7499 u52 52),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3837⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5304,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2198,Z6325,Z2198,Z2198⟩,⟨(R u57 Z3032 57),(R Z7743 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4339⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4953 u14 14),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1388,(R Z5564 u93 93),Z1388,Z1388⟩,⟨Z2408,Z6912,Z2408,Z2408⟩,Z3425⟩,⟨⟨Z519,(R (R Z5059 u84 84) u93 93),Z519,Z519⟩,⟨(R u100 Z1741 100),Z5771,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2612 u122 122),(R Z7298 u31 31),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3710⟩,⟨⟨(R u76 Z803 76),Z5209,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1986 7),(R Z5869 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2882,(R Z7593 u28 28),Z2882,Z2882⟩,Z3875⟩,⟨⟨Z1106,Z5434,Z1106,Z1106⟩,⟨Z2241,Z6468,Z2241,Z2241⟩,⟨(R Z3119 u122 122),(R Z7767 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩,Z4431⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R Z4975 u14 14) u93 93) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1455,Z5608,Z1455,Z1455⟩,⟨Z2458,(R (R Z6992 u28 28) u31 31),Z2458,Z2458⟩,Z3505⟩,⟨⟨(R u76 Z586 76),(R (R Z5102 u84 84) u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u100 Z1845 100),Z5796,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2664,(R (R Z7353 u28 28) u31 31),Z2664,Z2664⟩,Z3754⟩,⟨⟨Z880,Z5237,Z880,Z880⟩,⟨(R u57 Z2089 57),Z6124,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2935 57),(R Z7680 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4071 u14 14)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z5477 u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u100 Z2276 100),(R (R Z6533 u28 28) u31 31),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7802,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,Z4603⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29340 ok29340)
