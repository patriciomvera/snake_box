import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s38224 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473729) (lf 118759068172308) (lf 90117)) (node (lf 12819112095) (lf 1008926172358901850) (lf 7305793463174249873470) (lf 12819112095)) (node (lf 9445602264933595480224) (lf 123151745351732) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13134604255219358924836) (lf 1103489671985922086) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 9731907717) (lf 3359079) (lf 972885281718435862) (lf 9731907717)) (node (lf 88255274378863047984037892) (lf 8043645193033766928412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 8412697184591615311930) (lf 1663051) (lf 1663051)) (node (lf 13355992209000575549482) (lf 7674521149379438624776) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 14026940557) (lf 1008892084880637963) (lf 7674701306558673305632) (lf 14026940557)) (node (lf 130303739076749) (lf 102259413696552) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 1035947767908483144) (lf 16040714439) (lf 16040714439)) (node (lf 1121530463204868280) (lf 5903624713299868942348) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 972878684649324680) (lf 1035930175722176523) (lf 101166882308138) (lf 972878684649324680)) (node (lf 34638576050203) (lf 8264979109117012951084) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 9150612004428334268512) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211543) (lf 1044936278015803404) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597573) (lf 3162443) (lf 7674737328758622568468) (lf 1597573)) (node (lf 10625756950164884652048) (lf 1117018059967332359) (lf 1044953874094161990) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 136347495596084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 936856482887630916) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 3457393) (lf 7305631313796454940698) (lf 81000833945388945089052676)) (node (lf 15503515811) (lf 8265060165114212745244) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 1026926274868215872) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 6125057697579801018376) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161191059) (lf 119855827861544) (lf 1071975469308297248) (lf 14161191059)) (node (lf 12819243183) (lf 112155286896680) (lf 12819243183) (lf 12819243183)) (node (lf 123159329751244) (lf 112157300260940) (lf 123159329751244) (lf 123159329751244)) (node (lf 17248805055) (lf 7305586270103599759372) (lf 17248805055) (lf 17248805055))) (node (node (lf 120409073885339) (lf 9328820296) (lf 114361558761552) (lf 120409073885339)) (node (lf 855786745484361882) (lf 94565114118188) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195679) (lf 1103490769484300296) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522845) (lf 8781587004781436207116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 7010456384819777716246) (lf 1409392645)) (node (lf 123708011454609) (lf 981870486713860124) (lf 123708011454609) (lf 123708011454609)) (node (lf 112163408068740) (lf 1117018059967332404) (lf 112163408068740) (lf 112163408068740)) (node (lf 1044962122311188646) (lf 5534653800828964536328) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 647185) (lf 3187075) (lf 999900282681540634) (lf 647185)) (node (lf 90068884532267569981440010) (lf 8486484144393913319452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301381) (lf 1116998268757917760) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007667) (lf 909823890879496200) (lf 1007667) (lf 1007667))) (node (node (lf 10537312389) (lf 1035922479140667403) (lf 936849888569327652) (lf 10537312389)) (node (lf 1466419) (lf 123151745450024) (lf 1466419) (lf 1466419)) (node (lf 1531287650685304900) (lf 1008926169741606996) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3227907) (lf 7305631306099873546252) (lf 3227907) (lf 3227907))) (node (node (lf 1279039888305586188) (lf 136348502523976) (lf 936859784979284042) (lf 1279039888305586188)) (node (lf 106115691405471) (lf 8412697176895033917484) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025179297) (lf 1103509461450686476) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162411) (lf 8191048004439824875540) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3244383) (lf 101166882144278) (lf 1105927)) (node (lf 15235080355) (lf 981870486713958428) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 1116994970222919738) (lf 126457193447558) (lf 126457193447558)) (node (lf 66527500738601) (lf 792714907404632072) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433735) (lf 774704900767711243) (lf 792727003643330592) (lf 1433735)) (node (lf 164929764360204) (lf 1008900880973791272) (lf 164929764360204) (lf 164929764360204)) (node (lf 6376005711) (lf 1117004865827602504) (lf 6376005711) (lf 6376005711)) (node (lf 958517) (lf 8560172030501967134728) (lf 958517) (lf 958517))) (node (node (lf 12416376969) (lf 125351036878859) (lf 891813892429758502) (lf 12416376969)) (node (lf 12819308695) (lf 1117015860944044072) (lf 12819308695) (lf 12819308695)) (node (lf 12765696389844703002650) (lf 1035951066443415638) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178765) (lf 7453250294686092181516) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939724) (lf 125353386082388) (lf 936857586492899398) (lf 8117414157133615939724)) (node (lf 175926223028256) (lf 1026922976333217844) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 909811795379175450) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 8560027921910960783380) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 891813891221798932) (lf 155655)) (node (lf 14966579355) (lf 1035947767908483083) (lf 972891881472655422) (lf 14966579355)) (node (lf 4765294659) (lf 136347495497780) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 134703329181764) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 221195) (lf 3228009) (lf 8191246163922941165590) (lf 221195)) (node (lf 125355869642914) (lf 864776897476165660) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 8486511182484352008250) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 5903651732698609958920) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879587985) (lf 1116978478555529244) (lf 8781532972581023940640) (lf 11879587985)) (node (lf 8707709976289488486540) (lf 1026922976333217832) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465225) (lf 1035951066443415624) (lf 5436465225) (lf 5436465225)) (node (lf 25502367860) (lf 792714907673067532) (lf 25502367860) (lf 25502367860))) (node (node (lf 50031738724379) (lf 1116994971498381370) (lf 118759068352554) (lf 50031738724379)) (node (lf 11585104749883086422042) (lf 864785691287486508) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853149) (lf 1117018059967381604) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 7305793435686459179020) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3342667) (lf 8781541973183208931348) (lf 1204363)) (node (lf 123705863954589) (lf 1117019159478976523) (lf 999917878491463760) (lf 123705863954589)) (node (lf 46734412128323) (lf 126450683002932) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407277777123) (lf 134704671539270) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112711552868493) (lf 3359091) (lf 828753601236353050) (lf 112711552868493)) (node (lf 57727112241189) (lf 85767679016988) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495239061920104460) (lf 918839882871832640) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 24696963152) (lf 7674584199774221926408) (lf 24696963152) (lf 24696963152))) (node (node (lf 12013756563) (lf 126450682626059) (lf 828755800930730020) (lf 12013756563)) (node (lf 16040452267) (lf 123151745351720) (lf 16040452267) (lf 16040452267)) (node (lf 123159329751184) (lf 8265123241897275113548) (lf 123159329751184) (lf 123159329751184)) (node (lf 17181687998) (lf 6125012663782550487052) (lf 17181687998) (lf 17181687998))) (node (node (lf 8043492070650799079562) (lf 119852807815179) (lf 130854233178222) (lf 8043492070650799079562)) (node (lf 12953559213) (lf 9150503889449974857772) (lf 12953559213) (lf 12953559213)) (node (lf 14967070879) (lf 1103509461182251016) (lf 14967070879) (lf 14967070879)) (node (lf 3277089) (lf 7305586274501646270484) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 8559982887014198624278) (lf 4630683653)) (node (lf 2885984291) (lf 85769020833820) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 8043645209526441345082) (lf 1630279) (lf 1630279)) (node (lf 7047274597) (lf 6272523563778688778248) (lf 7047274597) (lf 7047274597))) (node (node (lf 647199) (lf 3416479) (lf 7453376403172240179226) (lf 647199)) (node (lf 6862972516324592599178) (lf 9150593952646429409308) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 9150566950839874437184) (lf 130306155323533) (lf 130306155323533)) (node (lf 111830139851395718072385586) (lf 855785093397463048) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777031044682629126) (lf 102258474123275) (lf 972886382169604132) (lf 10256777031044682629126)) (node (lf 1532083) (lf 136347495596072) (lf 1532083) (lf 1532083)) (node (lf 47834326425623) (lf 1026943867054456916) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 792723703766220812) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 1008918476045942860) (lf 122060287639646) (lf 86322065875085)) (node (lf 1581247) (lf 8412724198492798189612) (lf 1581247) (lf 1581247)) (node (lf 123709890896033) (lf 1103489670777962516) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309867) (lf 828750302298767380) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3375457) (lf 118759068188694) (lf 581639)) (node (lf 1351717) (lf 1116978477548339228) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 9150503897146556252218) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047028777) (lf 7305577260705321746440) (lf 7047028777) (lf 7047028777))) (node (node (lf 1695919) (lf 864776894657298443) (lf 882802294725836832) (lf 1695919)) (node (lf 130304007577771) (lf 102258474123304) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 125351037141064) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 8191246156226359771144) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458901) (lf 9329000500) (lf 999900283486847014) (lf 12416458901)) (node (lf 12013854871) (lf 136347495776296) (lf 12013854871) (lf 12013854871)) (node (lf 122610379350227) (lf 1117018059967332438) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293453) (lf 891809492638416908) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 136347495596039) (lf 1071965575314260038) (lf 2214846491)) (node (lf 106115691389105) (lf 105558753935412) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459491) (lf 1103490771094913056) (lf 7181459491) (lf 7181459491)) (node (lf 3473723) (lf 7674593213570546450452) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 8560145015501272629268) (lf 286739)) (node (lf 1318945) (lf 1026943867054456843) (lf 7674755369545411149892) (lf 1318945)) (node (lf 13624713411) (lf 112157300195380) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 134703463465030) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1269899) (lf 3457387) (lf 972891878788300822) (lf 1269899)) (node (lf 125355869642884) (lf 85767678918684) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410282221763) (lf 9150611983537613340730) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960551) (lf 792721504474497032) (lf 7449960551) (lf 7449960551))) (node (node (lf 1204243) (lf 3489988619) (lf 8560181050895361425440) (lf 1204243)) (node (lf 3154468903) (lf 105558753935400) (lf 3154468903) (lf 3154468903)) (node (lf 6510223437) (lf 125351439925320) (lf 6510223437) (lf 6510223437)) (node (lf 2105533) (lf 7305577262904345001996) (lf 2105533) (lf 2105533))) (node (node (lf 85232590831888008332066826) (lf 1035933474257109003) (lf 118759605223466) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 8412580083304722071596) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 1103463281693196296) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 7674737324360576057356) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3490125) (lf 972891878654083092) (lf 1597587)) (node (lf 10805813393) (lf 136348770959466) (lf 1071984269159415912) (lf 10805813393)) (node (lf 55531042054213) (lf 1035947767908483124) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777063) (lf 1103509465611436106) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552966797) (lf 3252619) (lf 7453250302382673575962) (lf 112711552966797)) (node (lf 1333122667058069512) (lf 1116978477548601372) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 121510062301387) (lf 1026926274868314176) (lf 121510062301387) (lf 121510062301387)) (node (lf 958547) (lf 7674593206973476683784) (lf 958547) (lf 958547))) (node (node (lf 29139004465171) (lf 136348770959400) (lf 909823892758544420) (lf 29139004465171)) (node (lf 106114751783085) (lf 136347495497768) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 9150611993433217990732) (lf 6107603027) (lf 6107603027)) (node (lf 2105569) (lf 7305604284502109274124) (lf 2105569) (lf 2105569))) (node (node (lf 1286173) (lf 123151745351691) (lf 909834888680128580) (lf 1286173)) (node (lf 1564735) (lf 94565114216492) (lf 1564735) (lf 1564735)) (node (lf 193520556818512) (lf 1103466580496564236) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211559) (lf 6051225691885624573972) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 8560009908611962896406) (lf 13221568645)) (node (lf 3422871587) (lf 774704902646890524) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 918836583665827898) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274569) (lf 7305541231908302716936) (lf 7047274569) (lf 7047274569))) (node (node (lf 1187975) (lf 3539325) (lf 7305649331493499338784) (lf 1187975)) (node (lf 837765199679471754) (lf 9150620974244193681436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8117504253868195217548) (lf 1116998268758081600) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 936849886690279432) (lf 1859795) (lf 1859795))) (node (node (lf 1302679) (lf 112155286732811) (lf 828755801064947750) (lf 1302679)) (node (lf 12550824083) (lf 7114244136) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672278) (lf 125351439925332) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3514795) (lf 7231871351402665394188) (lf 3514795) (lf 3514795))) (node (node (lf 88521223348365) (lf 112157300195339) (lf 1044939579503476798) (lf 88521223348365)) (node (lf 12819325087) (lf 9150611975841031946284) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397716005191888) (lf 1103509461987557396) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457325) (lf 972865490374623252) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3514795) (lf 891813891356016662) (lf 1630343)) (node (lf 29140078338083) (lf 8264979100320919928860) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729259986953) (lf 1026922976333430842) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093924) (lf 8559955857719852957704) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2214731789) (lf 918820094950866972) (lf 1044931881311469600) (lf 2214731789)) (node (lf 103915460059277) (lf 5637570600) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448523) (lf 119852807929928) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988264583272) (lf 972891877848776712) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14564139157) (lf 136348770959412) (lf 8191237165519779430438) (lf 14564139157)) (node (lf 101167016493206) (lf 918828887084269612) (lf 101167016493206) (lf 101167016493206)) (node (lf 121510733373595) (lf 8486511200076538052698) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 1044931879969292300) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 119852807929867) (lf 999913478834339920) (lf 2080595991)) (node (lf 106115557171377) (lf 1026926274868150324) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 134702523777060) (lf 15504007363) (lf 15504007363)) (node (lf 3211583) (lf 7305676346494193844244) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 8191237155624174780436) (lf 1106053)) (node (lf 53328528777233) (lf 1117015861950873696) (lf 1044953873959944260) (lf 53328528777233)) (node (lf 14161600707) (lf 123151745450036) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041038983332) (lf 134705745166440) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42333143965709) (lf 3309935) (lf 6051252716781923729434) (lf 42333143965709)) (node (lf 88859811084653856798556166) (lf 1035913683047874588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981896882577490058) (lf 105558754000960) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076833839) (lf 7674566185375712411656) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570207763) (lf 112155286634507) (lf 8191291205416773091360) (lf 5570207763)) (node (lf 7449468967) (lf 1026926274868150312) (lf 7449468967) (lf 7449468967)) (node (lf 6510223377) (lf 136347495776328) (lf 6510223377) (lf 6510223377)) (node (lf 1941725) (lf 8191020978444014092300) (lf 1941725) (lf 1941725))) (node (node (lf 102815008792731) (lf 112159514787912) (lf 972888581595545642) (lf 102815008792731)) (node (lf 855787295844221098) (lf 981879282807144492) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913153249393488019486) (lf 1103473177297993736) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3391773) (lf 8781559983183671934988) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3260753) (lf 999917874464931860) (lf 872488965)) (node (lf 123705863938193) (lf 85766739132444) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681079912863791333380) (lf 1035951066443415604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008828350631) (lf 134705745428584) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980976582794) (lf 3449251) (lf 118759068221466) (lf 7527046286980976582794)) (node (lf 58827831894059) (lf 85769021210652) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871749) (lf 981890277923536960) (lf 130305886871749) (lf 130305886871749)) (node (lf 974931) (lf 101166882029576) (lf 974931) (lf 974931))) (node (node (lf 46732801122309) (lf 94563637493771) (lf 855785095276511268) (lf 46732801122309)) (node (lf 97318457409680) (lf 1035940071326973992) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107586579) (lf 125351037157460) (lf 6107586579) (lf 6107586579)) (node (lf 17248821441) (lf 6125039685380314759180) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888187405) (lf 126450682888203) (lf 909835988191756358) (lf 18143888187405)) (node (lf 1432179870104141854) (lf 1035922479141011500) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 123710025212121) (lf 96766419443724) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326247) (lf 7010456383720266088468) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 8560027923010472411158) (lf 11074183301)) (node (lf 12013838499) (lf 8412490002516081475612) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 1008908577555415098) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032805) (lf 5534689829625983565832) (lf 8121032805) (lf 8121032805))) (node (node (lf 1302667) (lf 9060384779) (lf 828753601639006240) (lf 1302667)) (node (lf 164929764409380) (lf 94562832187432) (lf 164929764409380) (lf 164929764409380)) (node (lf 8707854109071898083468) (lf 1008918473160097864) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 1071957875511640072) (lf 2007157) (lf 2007157))) (node (node (lf 14563860629) (lf 5771788299) (lf 118759068319782) (lf 14563860629)) (node (lf 1387172460461588500) (lf 1117012562409111592) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 1008926169741606998) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 8191102043237306908684) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 119852807913483) (lf 118760410644548) (lf 103914386137229)) (node (lf 1564847) (lf 102259413696564) (lf 1564847) (lf 1564847)) (node (lf 9445746397715736690848) (lf 1103475377529241626) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3391797) (lf 792723704303091732) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205138888510980100) (lf 3424613) (lf 1044936278686892054) (lf 9740205138888510980100)) (node (lf 29139809902597) (lf 864776895194464284) (lf 29139809902597) (lf 29139809902597)) (node (lf 57729796874249) (lf 1008908577555529786) (lf 57729796874249) (lf 57729796874249)) (node (lf 16644907236) (lf 828744803935240200) (lf 16644907236) (lf 16644907236))) (node (node (lf 5436088337) (lf 85771235803164) (lf 936849888300892192) (lf 5436088337)) (node (lf 130304007577765) (lf 125351036878888) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 7114244168) (lf 13893198023) (lf 13893198023)) (node (lf 136904835801273) (lf 1044953869933412360) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139145) (lf 102260219002891) (lf 8560181054193896308774) (lf 14564139145)) (node (lf 16711688377) (lf 1116987273641361452) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 9150612001129799385178) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 909828289194442764) (lf 3178773) (lf 3178773))) (node (node (lf 6375596055) (lf 126453166162006) (lf 127557845844072) (lf 6375596055)) (node (lf 141300197630113) (lf 112155286896692) (lf 141300197630113) (lf 141300197630113)) (node (lf 13134604255219359170628) (lf 118758262661156) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3350935) (lf 882802293920530452) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 1044931880506163220) (lf 155653)) (node (lf 14966595743) (lf 1008926169741606923) (lf 8191237178713918963774) (lf 14966595743)) (node (lf 9445602264933327044768) (lf 125351037042740) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307766132963) (lf 1103490771497566246) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 79174032212100) (lf 3424615) (lf 8560172038198548529174) (lf 79174032212100)) (node (lf 125905692565667) (lf 8265006121918684200988) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829174317131) (lf 981886980462428218) (lf 58829174317131) (lf 58829174317131)) (node (lf 13355992209000575352874) (lf 972859992011096072) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 10805715081) (lf 1035913683047514123) (lf 7305793446681575456800) (lf 10805715081)) (node (lf 6936768500368374268044) (lf 918836583665713192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 119853881704520) (lf 16040845519) (lf 16040845519)) (node (lf 1007723) (lf 6051198665889813790732) (lf 1007723) (lf 1007723))) (node (node (lf 972878685320429704) (lf 102261695397899) (lf 855780697632653354) (lf 972878685320429704)) (node (lf 11585104751532957909034) (lf 8412553061706957799468) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999919527894007962) (lf 9150621011627589025888) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 1071957875780075532) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204359) (lf 3195211) (lf 972886381095862292) (lf 1204359)) (node (lf 10625756967207516225552) (lf 1117018059967332363) (lf 8191291228506517274698) (lf 10625756967207516225552)) (node (lf 1613893) (lf 119852807929908) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 134704671522884) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 7674566195271317061658) (lf 81000834017446539126980612)) (node (lf 15503581351) (lf 8412634117704157593628) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 1035933474257174592) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944145) (lf 6272631650169745866760) (lf 7449944145) (lf 7449944145))) (node (node (lf 10403111059) (lf 123154362794024) (lf 792724804888477732) (lf 10403111059)) (node (lf 16040468655) (lf 5637734440) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 1117004865827668044) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16040845503) (lf 7674521151578461880332) (lf 16040845503) (lf 16040845503))) (node (node (lf 102815008776339) (lf 9060401224) (lf 14497022128) (lf 102815008776339)) (node (lf 12953559227) (lf 1116987273641525292) (lf 12953559227) (lf 12953559227)) (node (lf 15101321423) (lf 1103492968507588616) (lf 15101321423) (lf 15101321423)) (node (lf 3178785) (lf 1044953870201847820) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 7305604289999667413014) (lf 2483134469)) (node (lf 8265006124671624773776) (lf 1008892084880736284) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026932878448541828) (lf 1117019159478976564) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1071984270166769830) (lf 5682227753418909384712) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 385035) (lf 3219847) (lf 1044936278955327514) (lf 385035)) (node (lf 102816082665643) (lf 981870487788011548) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 8265123235300205346880) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 936845488643768328) (lf 811091) (lf 811091))) (node (node (lf 85771907383428) (lf 94565113888779) (lf 1044936279626416164) (lf 85771907383428)) (node (lf 3959857203) (lf 125351037141032) (lf 3959857203) (lf 3959857203)) (node (lf 1531287650685304852) (lf 1026940568519524436) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3252619) (lf 7674566187574735667212) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397525) (lf 136348770959432) (lf 1044946176036372554) (lf 88521223397525)) (node (lf 12953575611) (lf 8486484153190006341676) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490641) (lf 1044912087619141644) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195179) (lf 8559982885914686996500) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3277151) (lf 882802294054748182) (lf 73735)) (node (lf 12013887651) (lf 1026906483658752028) (lf 12013887651) (lf 12013887651)) (node (lf 126457663250566) (lf 8265060181606887161914) (lf 126457663250566) (lf 126457663250566)) (node (lf 57731139051561) (lf 828743704423596040) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695879) (lf 774704907143184412) (lf 7305676353091263610912) (lf 1695879)) (node (lf 97318390292645) (lf 1026915279751708712) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 5772050504) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 7453376393276635529224) (lf 2040053) (lf 2040053))) (node (node (lf 14563860617) (lf 126450682724363) (lf 909828290939273254) (lf 14563860617)) (node (lf 12416508055) (lf 1035953265466703912) (lf 12416508055) (lf 12416508055)) (node (lf 12765696389844702937114) (lf 123152416637014) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195149) (lf 101166882062348) (lf 3195149) (lf 3195149))) (node (node (lf 8117414155484147122316) (lf 125351037141003) (lf 118760544862278) (lf 8117414155484147122316)) (node (lf 175926223028256) (lf 102261695397940) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181492323) (lf 134704671178778) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 792724803814735892) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 936849887495585812) (lf 155659)) (node (lf 12819095703) (lf 119853881704459) (lf 1044953873557291070) (lf 12819095703)) (node (lf 5033730115) (lf 112155823800372) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132901) (lf 134705745100904) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 352267) (lf 3359083) (lf 8560181045397803286550) (lf 352267)) (node (lf 1026915284114751620) (lf 9150449837458353291292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 1008908578226700346) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 828747002958528520) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027071633) (lf 1116978477548142603) (lf 7674737335355692335136) (lf 14027071633)) (node (lf 8707709974640019669132) (lf 102261695397928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223439) (lf 123152416637000) (lf 6510223439) (lf 6510223439)) (node (lf 2105589) (lf 828743704692031500) (lf 2105589) (lf 2105589))) (node (node (lf 50031738740763) (lf 105562176553024) (lf 1044931881982558250) (lf 50031738740763)) (node (lf 105016045559979) (lf 864785692092792876) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305037) (lf 1117019159479009382) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 7674728317161321299980) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 3391821) (lf 7674755343157132083220) (lf 1335435)) (node (lf 12953329823) (lf 1117019160754192486) (lf 1044953874765250640) (lf 12953329823)) (node (lf 55530505150531) (lf 7114244148) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608643271) (lf 118760544362566) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 95118293049477) (lf 3391859) (lf 7305658335394219212826) (lf 95118293049477)) (node (lf 57727112241161) (lf 981870486714220572) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495237412451287052) (lf 9150503900445091135552) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 202317522337872) (lf 6272640657369000624136) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 14161240211) (lf 126453166161960) (lf 101166882258980) (lf 14161240211)) (node (lf 12819226791) (lf 125351037042728) (lf 12819226791) (lf 12819226791)) (node (lf 123159329734800) (lf 8412697194487219961932) (lf 123159329734800) (lf 123159329734800)) (node (lf 140753462083774) (lf 6272586616372495335436) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 8043618172539944263818) (lf 119856096297032) (lf 891817191635730494) (lf 8043618172539944263818)) (node (lf 12953559197) (lf 94563772039212) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708908190) (lf 666609718516678668) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326241) (lf 7674521155976508391444) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 792721505414021142) (lf 9463472261)) (node (lf 3422855203) (lf 1116978477548240924) (lf 3422855203) (lf 3422855203)) (node (lf 47833655337027) (lf 8265006138411358617658) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273498697) (lf 792710509358055432) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647215) (lf 3441021) (lf 7674737332057157451802) (lf 647215)) (node (lf 783720904639398026) (lf 8486529180390187106332) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 9150593972437638709312) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 882806691161735176) (lf 2007267) (lf 2007267))) (node (node (lf 1252047977422446598) (lf 105557411659787) (lf 8560199067492894195748) (lf 1252047977422446598)) (node (lf 1466531) (lf 119852807929896) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 1035951066443415636) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 7674584201973245181964) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186389) (lf 1026932874287022156) (lf 127557845778536) (lf 103914386186389)) (node (lf 12953575599) (lf 8486511174787770613804) (lf 12953575599) (lf 12953575599)) (node (lf 141302345441489) (lf 1103490770289606676) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375405) (lf 7010483405318030360596) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122439) (lf 3408225) (lf 999895884366594070) (lf 1122439)) (node (lf 24741763391523) (lf 837755297430192156) (lf 24741763391523) (lf 24741763391523)) (node (lf 40136939708425) (lf 102260353433658) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 7453151213295266594824) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574581133446) (lf 85770967253020) (lf 891809493980594208) (lf 7600842271574581133446)) (node (lf 103915460059301) (lf 105557411659816) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 126450682986568) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 8560181037701221892104) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942549) (lf 136347495333895) (lf 1044936279760633894) (lf 14563942549)) (node (lf 12819161239) (lf 837764092583641132) (lf 12819161239) (lf 12819161239)) (node (lf 122610379350219) (lf 126450951569494) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326221) (lf 936845488912203788) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 136348502523988) (lf 936859785516154954) (lf 2214846487)) (node (lf 106115691323553) (lf 105558888153140) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 1103509462792863776) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 8191102047635353419796) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 7305793440084505690132) (lf 548883)) (node (lf 35736342749213) (lf 1035951068658057312) (lf 972891881875308612) (lf 35736342749213)) (node (lf 14161584323) (lf 1117004865827602484) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 114361558278224) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1400971) (lf 3506539) (lf 8560226081394077073430) (lf 1400971)) (node (lf 1368103) (lf 981870486714122268) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 9150620990736868098106) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960527) (lf 828750301493461000) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 9060286504) (lf 8781541979780278698016) (lf 1543675923)) (node (lf 4228243499) (lf 105558888153128) (lf 4228243499) (lf 4228243499)) (node (lf 5436448785) (lf 1117018059967332424) (lf 5436448785) (lf 5436448785)) (node (lf 2007277) (lf 7453151215494289850380) (lf 2007277) (lf 2007277))) (node (node (lf 85232590957989897477251082) (lf 105560230330379) (lf 1044936280029069354) (lf 85232590957989897477251082)) (node (lf 105015911276699) (lf 9150449846254446313516) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 675614718748180488) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 972886380558991372) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3178833) (lf 8191291198819703324692) (lf 1597603)) (node (lf 12953329821) (lf 774704900767809564) (lf 12953329821) (lf 12953329821)) (node (lf 55531042086981) (lf 119853881704500) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 118761215451216) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6346382602072256233604) (lf 3375481) (lf 972870988335497242) (lf 6346382602072256233604)) (node (lf 1400875) (lf 981870486714236956) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 1035933474257272896) (lf 130306155323595) (lf 130306155323595)) (node (lf 958515) (lf 8560036922513145774088) (lf 958515) (lf 958515))) (node (node (lf 46732801122323) (lf 94561490010123) (lf 936845490522816548) (lf 46732801122323)) (node (lf 106114751766673) (lf 112155823800360) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 9150621000632472748108) (lf 6107619411) (lf 6107619411)) (node (lf 2105537) (lf 7453178237092054122508) (lf 2105537) (lf 2105537))) (node (node (lf 18143888236565) (lf 125353386082376) (lf 936856486444400708) (lf 18143888236565)) (node (lf 35738356244527) (lf 1116987273641623596) (lf 35738356244527) (lf 35738356244527)) (node (lf 193520556818464) (lf 1103469879031496716) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227943) (lf 6125012668180596998164) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 792723704437309462) (lf 10000375941)) (node (lf 6644097059) (lf 774704903452196892) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 102260219117626) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274537) (lf 7453115184498247565320) (lf 7047274537) (lf 7047274537))) (node (node (lf 1302673) (lf 3383707) (lf 7674584212968361459744) (lf 1302673)) (node (lf 1417261) (lf 1116978477548781596) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 112155823800392) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 118759604944904) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 9060384820) (lf 101166882275366) (lf 10671546515)) (node (lf 1387172460461703204) (lf 136347495612456) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12618104419007622332438) (lf 1117018059967332436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3383707) (lf 7305658327697637818380) (lf 3383707) (lf 3383707))) (node (node (lf 103914654638229) (lf 1117004865827602439) (lf 891820490707484740) (lf 103914654638229)) (node (lf 1564859) (lf 1035922479409578028) (lf 1564859) (lf 1564859)) (node (lf 8302034753247350751392) (lf 1103489670912180246) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3506477) (lf 8191075026037589147668) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122313) (lf 3539297) (lf 909828289865531414) (lf 1122313)) (node (lf 55528894275619) (lf 8412553052910864777244) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874309) (lf 1035930175722389562) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638249700) (lf 5682272789415183171592) (lf 15638249700) (lf 15638249700))) (node (node (lf 5435957261) (lf 85770967351324) (lf 1071953479075741728) (lf 5435957261)) (node (lf 130303739125901) (lf 5771788328) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448519) (lf 123151745466440) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161204) (lf 8191291192222633558024) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12416458889) (lf 864793387331960843) (lf 8560172046994641551398) (lf 12416458889)) (node (lf 104465954029718) (lf 94563637559340) (lf 104465954029718) (lf 104465954029718)) (node (lf 122610245066955) (lf 1008926170412744794) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 1071953477733564428) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 123154362794070) (lf 1044949475108126800) (lf 4228112411)) (node (lf 106115557105825) (lf 1035933474257109044) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007331) (lf 101166076616740) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 7674611227969055965204) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 8560172037099036901396) (lf 1138821)) (node (lf 53330676293661) (lf 1117015860944044043) (lf 7674755370644922777670) (lf 53330676293661)) (node (lf 15235342531) (lf 125351037141044) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1103490773108179006) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932933) (lf 3375473) (lf 6125039693076896153626) (lf 42333143932933)) (node (lf 10847144904496058220550) (lf 85769021095964) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 981897982089117834) (lf 105558888218688) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503516619794991923246) (lf 972865489569316872) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812127763) (lf 9060384808) (lf 8560226086891635212320) (lf 1812127763)) (node (lf 7449600047) (lf 1035933474257109032) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 112155958083660) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941693) (lf 8559955859918876213260) (lf 1941693) (lf 1941693))) (node (node (lf 120407194837147) (lf 5637734407) (lf 104465954111550) (lf 120407194837147)) (node (lf 855787295844221082) (lf 1008900880974020652) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913148743045081579550) (lf 134701986676744) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440925) (lf 972891878117212172) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 1044953870738718740) (lf 1409359877)) (node (lf 123708011454621) (lf 918820090991149084) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311491) (lf 123152416636980) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 127557845344360) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980775231620) (lf 3473785) (lf 882806692369694746) (lf 7527046286980775231620)) (node (lf 58827831861283) (lf 1116978477548617756) (lf 58827831861283) (lf 58827831861283)) (node (lf 112713566560397) (lf 1008911876090413120) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 855780695350951944) (lf 974899) (lf 974899))) (node (node (lf 10182836931262867980292) (lf 981879282806915083) (lf 882806693040783396) (lf 10182836931262867980292)) (node (lf 864788446912544912) (lf 112157300195368) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 126450683002964) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 792721504742932492) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305635348) (lf 126453166161992) (lf 936857585956028486) (lf 1279039888305635348)) (node (lf 1432179320012783646) (lf 94565114232876) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 123710025212113) (lf 96766419492876) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408169) (lf 7305604288900155785236) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 828753600967917590) (lf 13221666949)) (node (lf 15235063971) (lf 774704904928591900) (lf 15235063971) (lf 15235063971)) (node (lf 127007486173379) (lf 1026922976333332538) (lf 127007486173379) (lf 127007486173379)) (node (lf 7047258185) (lf 5682263782215928414216) (lf 7047258185) (lf 7047258185))) (node (node (lf 1433739) (lf 9060401163) (lf 7231871362397781671968) (lf 1433739)) (node (lf 1351104630041640972) (lf 918828887084204072) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 1026932871938015304) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 7305793433487435923464) (lf 991349) (lf 991349))) (node (node (lf 10805764233) (lf 119852807651339) (lf 1044931881714122790) (lf 10805764233)) (node (lf 12819308723) (lf 1026943867054456872) (lf 12819308723) (lf 12819308723)) (node (lf 52232909905995) (lf 1026940568519524438) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260681) (lf 8560036924712169029644) (lf 3260681) (lf 3260681))) (node (node (lf 6936696433977169445004) (lf 123151745449991) (lf 999906881764573252) (lf 6936696433977169445004)) (node (lf 1564831) (lf 102260353220660) (lf 1564831) (lf 1564831)) (node (lf 9445746396616225063072) (lf 134702523695130) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3424565) (lf 7305649324896429572116) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605864921497911300) (lf 3457381) (lf 8191210135125922136086) (lf 79791760605864921497911300)) (node (lf 55528894308389) (lf 7527136358968959959068) (lf 55528894308389) (lf 55528894308389)) (node (lf 12101532530700077023300) (lf 1026922976333447226) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 61030076801067) (lf 7231799291609604079624) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 9731940489) (lf 981870486713761803) (lf 999900283084193824) (lf 9731940489)) (node (lf 103915728511117) (lf 126450682724392) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 136347495612488) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410180968664) (lf 8560289124092278980616) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 828750302433935496) (lf 102260353220619) (lf 972891879862042662) (lf 828750302433935496)) (node (lf 2039993) (lf 837764094328520748) (lf 2039993) (lf 2039993)) (node (lf 999920078253867210) (lf 9150621008329054142554) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195157) (lf 936849886958714892) (lf 3195157) (lf 3195157))) (node (node (lf 6375858207) (lf 7114244107) (lf 130856380727406) (lf 6375858207)) (node (lf 7121298999747529801888) (lf 5637734452) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13134604255219359170596) (lf 101166210785318) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3375425) (lf 891809493175287828) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 1071953478270435348) (lf 286725)) (node (lf 10671579287) (lf 1008926172627337306) (lf 7674737351848366751806) (lf 10671579287)) (node (lf 9445602263833815416992) (lf 126450682888244) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108474425541) (lf 12349472885) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1138699) (lf 3457383) (lf 7674737329858134196246) (lf 1138699)) (node (lf 125905692565637) (lf 8412580074508629049372) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 9150566947541339553850) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355992207350703931434) (lf 8191029983444245594120) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 11879456905) (lf 85769020735499) (lf 7674728328156437577760) (lf 11879456905)) (node (lf 8707709976289488486564) (lf 102260219002920) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 1117012562409111624) (lf 1712209) (lf 1712209)) (node (lf 1007707) (lf 6124985642184786214924) (lf 1007707) (lf 1007707))) (node (node (lf 972878685320413320) (lf 102263910383674) (lf 891809494651682858) (lf 972878685320413320)) (node (lf 11585104751532957909018) (lf 837764095804915756) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305051) (lf 1117015860944126048) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 7674701295563557027852) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3244363) (lf 8191246162823429537812) (lf 1335431)) (node (lf 10805829789) (lf 1117018061242564708) (lf 8560226109981379395658) (lf 10805829789)) (node (lf 42336097181763) (lf 123151745466420) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029808136231) (lf 1103509465208782916) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 3506545) (lf 972865490777276442) (lf 95118293082253)) (node (lf 1035923583015338118) (lf 918820093004709916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 105560230395968) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522337872) (lf 792723703497785352) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 12013723795) (lf 123151745089547) (lf 828753601907441700) (lf 12013723795)) (node (lf 11745452199) (lf 5771952168) (lf 11745452199) (lf 11745452199)) (node (lf 114912791199888) (lf 1035940071327055948) (lf 114912791199888) (lf 114912791199888)) (node (lf 17181819102) (lf 8559964867118130970636) (lf 17181819102) (lf 17181819102))) (node (node (lf 120409073868947) (lf 9328836680) (lf 122058140155998) (lf 120409073868947)) (node (lf 12685107373) (lf 8265060173910305767468) (lf 12685107373) (lf 12685107373)) (node (lf 15101321375) (lf 134704671031304) (lf 15101321375) (lf 15101321375)) (node (lf 3211553) (lf 792716007721582612) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 7674539171474529533974) (lf 4630618117)) (node (lf 1335331) (lf 1026906483658653724) (lf 1335331) (lf 1335331)) (node (lf 125357547602052) (lf 136347495776308) (lf 125357547602052) (lf 125357547602052)) (node (lf 1071983720075411622) (lf 5903588682303826657288) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 385031) (lf 3375485) (lf 8191210137324945391642) (lf 385031)) (node (lf 102815948431523) (lf 9150566931048665137180) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 8412697187890150195264) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 118759068073992) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 1116987273641295879) (lf 1071957877390688292) (lf 1237015)) (node (lf 3557187619) (lf 126450682986536) (lf 3557187619) (lf 3557187619)) (node (lf 12544308434414017740820) (lf 119853881704532) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260675) (lf 972865489837752332) (lf 3260675) (lf 3260675))) (node (node (lf 88521223397517) (lf 112159246417996) (lf 118761215885392) (lf 88521223397517)) (node (lf 12953575599) (lf 981879283881033772) (lf 12953575599) (lf 12953575599)) (node (lf 123710025113761) (lf 1103472078591655956) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 6051252713483388846100) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3318163) (lf 891809493309505558) (lf 188423)) (node (lf 15235113123) (lf 1035913683047710748) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 8412634134196832010298) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032777) (lf 7010429355525432049672) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433759) (lf 85765396856843) (lf 101166882226208) (lf 1433759)) (node (lf 103915728511147) (lf 94565113888808) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214727) (lf 119852807913544) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 7674737322161552801800) (lf 2007269) (lf 2007269))) (node (node (lf 14564139159) (lf 9060565044) (lf 936849888703545382) (lf 14564139159)) (node (lf 12819259559) (lf 1117018059967332392) (lf 12819259559) (lf 12819259559)) (node (lf 12765696388194831515674) (lf 1035953265466703958) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244301) (lf 855780695619387404) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615890572) (lf 126450682986507) (lf 999907981276201030) (lf 8117414157133615890572)) (node (lf 21475368992) (lf 1116994970222805044) (lf 21475368992) (lf 21475368992)) (node (lf 6913024035) (lf 96767761621024) (lf 6913024035) (lf 6913024035)) (node (lf 3391803) (lf 828753600833699860) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3227973) (lf 1044936278552674324) (lf 286731)) (node (lf 14966579351) (lf 1117012562409111563) (lf 972886384317087812) (lf 14966579351)) (node (lf 5033746499) (lf 112155958018100) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 127555160989800) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 614411) (lf 3391851) (lf 7674755344256643710998) (lf 614411)) (node (lf 125355399856260) (lf 918820090991411228) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 9150593969139103825978) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307430383788) (lf 7305604282303086018568) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14027202705) (lf 1116978478823964700) (lf 972886381901168672) (lf 14027202705)) (node (lf 8707709976289488437388) (lf 1116994970222805032) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 1117015860944044104) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105581) (lf 7010429357724455305228) (lf 2105581) (lf 2105581))) (node (node (lf 50031738707987) (lf 105558753935371) (lf 909828291207708714) (lf 50031738707987)) (node (lf 105016045559963) (lf 864785692227010604) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101304989) (lf 134703731400778) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 8781532961585907662860) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3440973) (lf 8191264177221939052564) (lf 1597579)) (node (lf 15100813471) (lf 136348502524010) (lf 1071975472529522768) (lf 15100813471)) (node (lf 46734412161093) (lf 136347495612468) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643239) (lf 1103509465343000646) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112710479093893) (lf 3424627) (lf 828755800259641370) (lf 112710479093893)) (node (lf 57727112224777) (lf 1008892084881096732) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495239061920055308) (lf 981890277923520576) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 24696914000) (lf 792724803009429512) (lf 24696914000) (lf 24696914000))) (node (node (lf 7748434236364146507923) (lf 9329000488) (lf 882802294994272292) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 126450682888232) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 9150566957436944203852) (lf 1728595) (lf 1728595)) (node (lf 15973728446) (lf 828747003226963980) (lf 15973728446) (lf 15973728446))) (node (node (lf 8043618171440365453450) (lf 123151745351687) (lf 118760007925822) (lf 8043618171440365453450)) (node (lf 12684992669) (lf 981879282807242796) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 1103463281961631756) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 8191029990041315360788) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 7305631311597431685142) (lf 10000343173)) (node (lf 6644080675) (lf 774704901304713244) (lf 6644080675) (lf 6644080675)) (node (lf 56629748359235) (lf 864793390150582330) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273498665) (lf 828739306377019400) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81605370723245044590002182) (lf 3473789) (lf 972886381498515482) (lf 81605370723245044590002182)) (node (lf 837765199746654346) (lf 1026906484061798428) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886822541) (lf 9150611986836148224064) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 891813890416492552) (lf 2007251) (lf 2007251))) (node (node (lf 10256777031044682629126) (lf 9060286516) (lf 972891879727824932) (lf 10256777031044682629126)) (node (lf 1466515) (lf 123151745466408) (lf 1466515) (lf 1466515)) (node (lf 65426780905495) (lf 123152416637012) (lf 65426780905495) (lf 65426780905495)) (node (lf 3449251) (lf 8560027917512914272268) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186381) (lf 1026932871938015243) (lf 130856380661870) (lf 103914386186381)) (node (lf 12953575583) (lf 1008900881645305900) (lf 12953575583) (lf 12953575583)) (node (lf 123709622460577) (lf 1103492969312894996) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391789) (lf 7305631310497920057364) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3440993) (lf 1071953478404653078) (lf 1237127)) (node (lf 29139809902627) (lf 837755298235498524) (lf 29139809902627) (lf 29139809902627)) (node (lf 57729796874311) (lf 981886979388637242) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751456828358694338600) (lf 7674512142180183867400) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187857) (lf 85766739034123) (lf 936845490254381088) (lf 1187857)) (node (lf 95119232770189) (lf 4832264232) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 7114227784) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 7674755336560062316552) (lf 2039929) (lf 2039929))) (node (node (lf 12416360585) (lf 136348502523956) (lf 1071957877524906022) (lf 12416360585)) (node (lf 104465954128038) (lf 864785690750517292) (lf 104465954128038) (lf 104465954128038)) (node (lf 122610379350171) (lf 1117019159478976598) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 118759068106764) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 136347495596043) (lf 1044946176573243466) (lf 4228128799)) (node (lf 141300197744817) (lf 981890277923356724) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 96768030056484) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 8560036929110215540756) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 7674728321559367811092) (lf 548899)) (node (lf 53330676293663) (lf 1035951066443415563) (lf 8560226106682844512324) (lf 53330676293663)) (node (lf 15235326147) (lf 5772050484) (lf 15235326147) (lf 15235326147)) (node (lf 9003056068993060733092) (lf 134704134553680) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1663115) (lf 3539307) (lf 1044953870872936470) (lf 1663115)) (node (lf 25841275035683) (lf 1008892084880998428) (lf 25841275035683) (lf 25841275035683)) (node (lf 927853687049044106) (lf 1116994970223198266) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960495) (lf 7231844327605877866504) (lf 7449960495) (lf 7449960495))) (node (node (lf 1812111379) (lf 9328721960) (lf 7674755349754201849888) (lf 1812111379)) (node (lf 7449468971) (lf 981890277923356712) (lf 7449468971) (lf 7449468971)) (node (lf 6510223433) (lf 126450951569480) (lf 6510223433) (lf 6510223433)) (node (lf 2007261) (lf 7674512144379207122956) (lf 2007261) (lf 2007261))) (node (node (lf 85232590957989897410068490) (lf 1116998268757737483) (lf 7674737340853250474026) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 94563637723180) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001999) (lf 1103464381204840456) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326235) (lf 8560181039900245147660) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 8560226080294565445652) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 85765396955164) (lf 15100813469) (lf 15100813469)) (node (lf 55530505150469) (lf 1117012562409111604) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407143526599) (lf 1103509466014089296) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7526974222789667537028) (lf 3408249) (lf 101166882177050) (lf 7526974222789667537028)) (node (lf 25841543503907) (lf 1026906483659030556) (lf 25841543503907) (lf 25841543503907)) (node (lf 114912724082829) (lf 105560230494272) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007735) (lf 792727002032717832) (lf 1007735) (lf 1007735))) (node (node (lf 29139004465157) (lf 94567060275244) (lf 118759068303396) (lf 29139004465157)) (node (lf 864788446912544912) (lf 1008918473160097832) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151123) (lf 1117004865827848268) (lf 5839151123) (lf 5839151123)) (node (lf 17249018081) (lf 972862191302819852) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888236557) (lf 125353654517832) (lf 118760410579012) (lf 18143888236557)) (node (lf 35738356244511) (lf 981879282807259180) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457250336) (lf 747674511809495052) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 6272586620770541846548) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 828752501456273430) (lf 11074117765)) (node (lf 11208532131) (lf 774704903586414620) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 102260353335354) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 7674476113383164837896) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433745) (lf 85770966892555) (lf 8560027928508030550048) (lf 1433745)) (node (lf 24741897609229) (lf 837764092583575592) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 112155958018120) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 999900281473581064) (lf 1728691) (lf 1728691))) (node (node (lf 10805764245) (lf 5637570571) (lf 891809494383247398) (lf 10805764245)) (node (lf 1387172460461703188) (lf 1008926169741606952) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711950553) (lf 1117019159478976596) (lf 16711950553) (lf 16711950553)) (node (lf 3178761) (lf 7453232280287582666764) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638221) (lf 9060401236) (lf 909834889216999492) (lf 103914654638221)) (node (lf 12819325103) (lf 9150620983040286703660) (lf 12819325103) (lf 12819325103)) (node (lf 9445746397716005191840) (lf 1103490770423824406) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522861) (lf 8560009907512451268628) (lf 3522861) (lf 3522861)))) (node (node (node (lf 40134926016521) (lf 3375461) (lf 936849887629803542) (lf 40134926016521)) (node (lf 29140078370853) (lf 837755299711893532) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 102261695610938) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093924) (lf 5903633718300100444168) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2214731785) (lf 85767544340491) (lf 882806692772347936) (lf 2214731785)) (node (lf 103915728511141) (lf 119852807651368) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966989007) (lf 125351037157448) (lf 14966989007) (lf 14966989007)) (node (lf 206716307144808) (lf 8560226073697495678984) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 14563942537) (lf 102263641669690) (lf 7674737338654227218470) (lf 14563942537)) (node (lf 104465551376534) (lf 94563771777068) (lf 104465551376534) (lf 104465551376534)) (node (lf 122610245066907) (lf 9150593986731289870426) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 882806691430170636) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 123151745466379) (lf 1071971072872398928) (lf 6375596059)) (node (lf 106115288670369) (lf 105560230330420) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 1103490771363348516) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 101166882127892) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 8781532965983954173972) (lf 1204357)) (node (lf 53330676293649) (lf 1035953265466703883) (lf 972891882009526342) (lf 53330676293649)) (node (lf 14161633475) (lf 126450682986548) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 1103490773510832196) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42334217805837) (lf 3408241) (lf 828750302701420570) (lf 42334217805837)) (node (lf 10847144907794593103878) (lf 1116978477548503068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 981890277923422272) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 8191075019440519381000) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 5637472267) (lf 8781587015776552484896) (lf 10403094675)) (node (lf 11879702699) (lf 105560230330408) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 1008918473160163404) (lf 123709085573325) (lf 123709085573325)) (node (lf 1810621) (lf 8781316788803793485836) (lf 1810621) (lf 1810621))) (node (node (lf 102814874558611) (lf 9060384840) (lf 107764488994884) (lf 102814874558611)) (node (lf 855787295844155546) (lf 1026915279751938092) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025195727) (lf 134702523547656) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473693) (lf 8191291194421656813580) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 8560289130689348747284) (lf 2483101701)) (node (lf 15100813457) (lf 85767544438812) (lf 15100813457) (lf 15100813457)) (node (lf 125907840311429) (lf 1117015860944044084) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071984270166999238) (lf 1103509466953613406) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 253969) (lf 3506553) (lf 891813891624452122) (lf 253969)) (node (lf 90067113590792198824411146) (lf 8265123215508996046876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849485) (lf 1026926274868330560) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007715) (lf 882802293115224072) (lf 1007715) (lf 1007715))) (node (node (lf 10182981046450943836164) (lf 1008900880973791243) (lf 891813892295540772) (lf 10182981046450943836164)) (node (lf 105564995960976) (lf 1117004865827602472) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569875) (lf 7114244180) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 828750301761896460) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305635340) (lf 9060565064) (lf 118760544796742) (lf 1279039888305635340)) (node (lf 12953575611) (lf 1116987273641639980) (lf 12953575611) (lf 12953575611)) (node (lf 123710025179345) (lf 1103490769752735756) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424553) (lf 7674539170375017906196) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221798021) (lf 3162463) (lf 7674593214670058078230) (lf 13221798021)) (node (lf 11476983971) (lf 9150359765465805717532) (lf 11476983971) (lf 11476983971)) (node (lf 113263053914246) (lf 1035930175722291258) (lf 113263053914246) (lf 113263053914246)) (node (lf 7047258153) (lf 5903624711100845686792) (lf 7047258153) (lf 7047258153))) (node (node (lf 1695883) (lf 126452897726475) (lf 7305658338692754096160) (lf 1695883)) (node (lf 164929764409356) (lf 94563637493800) (lf 164929764409356) (lf 164929764409356)) (node (lf 5436465227) (lf 1035940071326974024) (lf 5436465227) (lf 5436465227)) (node (lf 958565) (lf 7674728314962298044424) (lf 958565) (lf 958565))) (node (node (lf 12416458903) (lf 119856096297012) (lf 855785095410728998) (lf 12416458903)) (node (lf 12416606375) (lf 1035951066443415592) (lf 12416606375) (lf 12416606375)) (node (lf 52232909840411) (lf 1035947767908483158) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 792727002301153292) (lf 3293449) (lf 3293449))) (node (node (lf 8117288054694580748428) (lf 123154362794068) (lf 1044942878038360132) (lf 8117288054694580748428)) (node (lf 1581121) (lf 981886979388424244) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 1103490770692259866) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 7674584206371291693076) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205152082650513412) (lf 3506533) (lf 7305793441184017317910) (lf 9740205152082650513412)) (node (lf 29140078338053) (lf 864776895999770652) (lf 29140078338053) (lf 29140078338053)) (node (lf 12101532530700077023240) (lf 1035930175722405946) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 61030076604459) (lf 7305586267904576503816) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 981870490002604060) (lf 1044936279357980704) (lf 10805715085)) (node (lf 130304007577741) (lf 7113965608) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 1008926169741606984) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410180968632) (lf 5534689831825006821388) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 972865490509791368) (lf 981886979388424203) (lf 8560226090190170095654) (lf 972865490509791368)) (node (lf 16711688377) (lf 837764094462738476) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867162) (lf 1117012562409242714) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227925) (lf 118759604977676) (lf 3227925) (lf 3227925))) (node (node (lf 10805829787) (lf 136348502523990) (lf 1044957171689521246) (lf 10805829787)) (node (lf 9445602264933595545776) (lf 5771952180) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 107598678058756990325784612) (lf 134702523793446) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408193) (lf 909823891684802580) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 882806691967041556) (lf 548869)) (node (lf 12819095707) (lf 1026940568519524363) (lf 8560181067388035842110) (lf 12819095707)) (node (lf 1597507) (lf 7114129460) (lf 1597507) (lf 1597507)) (node (lf 128108474425509) (lf 12349472891) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 106507) (lf 3506535) (lf 972886381230080022) (lf 106507)) (node (lf 94569074278532) (lf 8486367050803601473564) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 8412724206189379584058) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 8559964864919107715080) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940553) (lf 1116978477548142599) (lf 8560172043696106668064) (lf 14026940553)) (node (lf 8707655931444491223180) (lf 1008908577555300392) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465229) (lf 1026943867054456904) (lf 5436465229) (lf 5436465229)) (node (lf 1007675) (lf 6272559594774731063308) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 1116994970222805003) (lf 909823893161197610) (lf 1269787)) (node (lf 11585104751532957843482) (lf 9150422824656682041388) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832853197) (lf 9150621013826612281444) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 8191210129628363997196) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3260747) (lf 8560181044298291658772) (lf 1597575)) (node (lf 106113677910173) (lf 126450951569419) (lf 1044953874362597450) (lf 106113677910173)) (node (lf 46734143692867) (lf 125351037157428) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563847118798918) (lf 1103496271203270726) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112710479126669) (lf 3539313) (lf 7305649328194964455450) (lf 112710479126669)) (node (lf 22542605918217) (lf 9150503880653881835548) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920104516) (lf 1116998268757803072) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 24696963176) (lf 828752500516749320) (lf 24696963176) (lf 24696963176))) (node (node (lf 14161207443) (lf 126452897726504) (lf 7674593222366639472676) (lf 14161207443)) (node (lf 12819226795) (lf 119852807815208) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 1117004865827684428) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17181819070) (lf 6051225687487578062860) (lf 17181819070) (lf 17181819070))) (node (node (lf 6862900449933387776138) (lf 119855827861576) (lf 127555698294888) (lf 6862900449933387776138)) (node (lf 12685107357) (lf 918828889097732140) (lf 12685107357) (lf 12685107357)) (node (lf 14967070927) (lf 118756383612936) (lf 14967070927) (lf 14967070927)) (node (lf 3244321) (lf 7231799298206673846292) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 8191048005539336503318) (lf 2483200005)) (node (lf 2617548835) (lf 1035913683047612444) (lf 2617548835) (lf 2617548835)) (node (lf 125358017388676) (lf 864793388808405050) (lf 125358017388676) (lf 125358017388676)) (node (lf 1908841) (lf 6124949611188743929864) (lf 1908841) (lf 1908841))) (node (node (lf 385055) (lf 3391869) (lf 7305793443383040573466) (lf 385055)) (node (lf 102816082649251) (lf 1008892085552283676) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301325) (lf 981890278997311552) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 1044931879700856840) (lf 679987) (lf 679987))) (node (node (lf 1252017190627065862) (lf 1116987273641295883) (lf 7674737337554715590692) (lf 1252017190627065862)) (node (lf 3557187603) (lf 7114227752) (lf 3557187603) (lf 3557187603)) (node (lf 1531287650685190164) (lf 1117012562409111636) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3285391) (lf 6125057699778824273932) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638235) (lf 981896874993221643) (lf 1044949474571255888) (lf 103914654638235)) (node (lf 12953575583) (lf 9150566939844758159404) (lf 12953575583) (lf 12953575583)) (node (lf 123709890961617) (lf 1103475377126588436) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260715) (lf 6125039689778361270292) (lf 3260715) (lf 3260715)))) (node (node (node (lf 319495) (lf 3342687) (lf 936845489583292438) (lf 319495)) (node (lf 8338730055520019054755) (lf 85769020932124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 918836585679126586) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032745) (lf 7231790284410349322248) (lf 8121032745) (lf 8121032745))) (node (node (lf 1695903) (lf 837755296490422283) (lf 855780696961564704) (lf 1695903)) (node (lf 97318390292621) (lf 1116987273641295912) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 123151745450056) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 972886380290555912) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805747849) (lf 7113965579) (lf 118759605190694) (lf 10805747849)) (node (lf 12819259543) (lf 1117019159478976552) (lf 12819259543) (lf 12819259543)) (node (lf 104576584825607806998102042) (lf 125351439925334) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260685) (lf 882802293383659532) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 7114227723) (lf 1044943977549987910) (lf 1302559)) (node (lf 106115691421873) (lf 105557948629044) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181459523) (lf 1103489671583268896) (lf 7181459523) (lf 7181459523)) (node (lf 3440955) (lf 7305658332095684329492) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 7305766418486741418004) (lf 548875)) (node (lf 14966841503) (lf 1117012563684425818) (lf 8781541999571487998020) (lf 14966841503)) (node (lf 13356277955) (lf 1026932871938015284) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 134703329247300) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1155211) (lf 3441003) (lf 8560199059796312801302) (lf 1155211)) (node (lf 1026915284114751620) (lf 85767544700956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 1026922976736215098) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 7453178234893030866952) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252833928) (lf 94560953106443) (lf 8191246169420499304480) (lf 7674638256168252833928)) (node (lf 1433647) (lf 105557948629032) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 1035953265466703944) (lf 5436448841) (lf 5436448841)) (node (lf 2105565) (lf 7231790286609372577804) (lf 2105565) (lf 2105565))) (node (node (lf 85231410240267290920763402) (lf 105558888153099) (lf 936849888971980842) (lf 85231410240267290920763402)) (node (lf 103916399583387) (lf 8043645201829859950636) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832738461) (lf 1103458883646619656) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 7453376395475658784780) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3457357) (lf 8560199058696801173524) (lf 1335443)) (node (lf 123708011454623) (lf 136347495776267) (lf 1044957173837004894) (lf 123708011454623)) (node (lf 55530505183301) (lf 1026940568519524404) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777095) (lf 118760812798026) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552835717) (lf 3506547) (lf 7305676349792728727578) (lf 112711552835717)) (node (lf 1333122667058085924) (lf 85769021194268) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 114912724082885) (lf 1008911876090396736) (lf 114912724082885) (lf 114912724082885)) (node (lf 958563) (lf 828753600028393480) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 136348502523944) (lf 891809494249029668) (lf 1220629)) (node (lf 16040583343) (lf 7114129448) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 9150593979034708475980) (lf 5839167571) (lf 5839167571)) (node (lf 2105593) (lf 7010456379322219577356) (lf 2105593) (lf 2105593))) (node (node (lf 8043618172539877081226) (lf 123154362794056) (lf 891820490170613828) (lf 8043618172539877081226)) (node (lf 864795044787617948) (lf 1008900880974118956) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332689952801) (lf 666609718919331852) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 8559964871516177481748) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 7674566193072293806102) (lf 11074084997)) (node (lf 2886000675) (lf 7084324429206577840156) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 9150449853951027707962) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032807) (lf 7231754255613330292744) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187979) (lf 3506557) (lf 792723705108398112) (lf 1187979)) (node (lf 837764100167843978) (lf 9150611967044938924060) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898132676) (lf 9150620994035402981440) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007219) (lf 909828288926007304) (lf 2007219) (lf 2007219))) (node (node (lf 1237139) (lf 4832264203) (lf 8560226089090658467876) (lf 1237139)) (node (lf 12550824099) (lf 126450683002920) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856248672326) (lf 1117015860944044116) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3482023) (lf 828753600296828940) (lf 3482023) (lf 3482023))) (node (node (lf 121506572230797) (lf 1035940071326973963) (lf 936853188446388286) (lf 121506572230797)) (node (lf 12819325103) (lf 9150593961442522431532) (lf 12819325103) (lf 12819325103)) (node (lf 141302345375905) (lf 118757188919316) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440941) (lf 7674566191972782178324) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1368199) (lf 3490145) (lf 882806692101259286) (lf 1368199)) (node (lf 55528088969251) (lf 837755298369716252) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120453641) (lf 1008908577555513402) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835916005) (lf 972858892499451912) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1140957193) (lf 85771235688476) (lf 118759068270624) (lf 1140957193)) (node (lf 130303739125925) (lf 112155286732840) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 136347495596104) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583272) (lf 8191264170624869285896) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14563844233) (lf 136347495333899) (lf 7305793449980110340134) (lf 14563844233)) (node (lf 104465954128022) (lf 94562832252972) (lf 104465954128022) (lf 104465954128022)) (node (lf 121510733439131) (lf 136347495776342) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211535) (lf 999895883695505420) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 119855827861590) (lf 118761215950928) (lf 6375612447)) (node (lf 141300197744801) (lf 1008911876090232884) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 96768030105636) (lf 15369789603) (lf 15369789603)) (node (lf 3162431) (lf 792727002838024212) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 972885281584218132) (lf 77978150488493595035746308)) (node (lf 35736342732817) (lf 123152416636939) (lf 999917877686157380) (lf 35736342732817)) (node (lf 13624729795) (lf 119852807913524) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 114361558327376) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3285391) (lf 8560289131788860375062) (lf 1155085)) (node (lf 10846892702916925472774) (lf 1026906483658915868) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 981897982156300426) (lf 918839882200711232) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449927727) (lf 7305631303900850290696) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422724115) (lf 112159246352424) (lf 972891879459389472) (lf 3422724115)) (node (lf 4228243495) (lf 1008911876090232872) (lf 4228243495) (lf 4228243495)) (node (lf 5436416017) (lf 1117019159478976584) (lf 5436416017) (lf 5436416017)) (node (lf 2007229) (lf 972858892767887372) (lf 2007229) (lf 2007229))) (node (node (lf 87421711769747) (lf 112159246352456) (lf 972886382572257322) (lf 87421711769747)) (node (lf 102816351084699) (lf 94563771940908) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393756454942) (lf 675614719150833672) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375389) (lf 8781541968785162420236) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3244369) (lf 8781587009179482718228) (lf 1089541)) (node (lf 106113677893777) (lf 837755296490520604) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926090784102505085681668) (lf 1026943867054456884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526567) (lf 122060287205470) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 891809493577941018) (lf 7527046280383705464964)) (node (lf 58827831877675) (lf 1035913683047989276) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849541) (lf 1116998268757901376) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 828755799051681800) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 918828887084204043) (lf 1044931881579905060) (lf 46732801187861)) (node (lf 105564995961004) (lf 1026932871938015272) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107586627) (lf 123151745466452) (lf 6107586627) (lf 6107586627)) (node (lf 17249018049) (lf 6051252709085342334988) (lf 17249018049) (lf 17249018049))) (node (node (lf 15944730714125) (lf 126452897726536) (lf 999906881227702340) (lf 15944730714125)) (node (lf 11732417495893935505438) (lf 1008900880974135340) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 193520556703776) (lf 747674512212148236) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309863) (lf 828747003763834900) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 7674584207470803320854) (lf 13221601413)) (node (lf 11476967587) (lf 8264916049926136627228) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 981886979388538938) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273269289) (lf 8190984947447971807240) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1695889) (lf 112159246352395) (lf 792724804620042272) (lf 1695889)) (node (lf 1351104630041640972) (lf 864785690750451752) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854107422429315212) (lf 981896874993221704) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 134155586912434) (lf 1044936277747367944) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 12416376981) (lf 9328820276) (lf 936845490657034278) (lf 12416376981)) (node (lf 11363716796102272647188) (lf 119853881704488) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16644833497) (lf 136347495776340) (lf 16644833497) (lf 16644833497)) (node (lf 3211529) (lf 7674593209172499939340) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 5772050443) (lf 936856486981271620) (lf 121506840682637)) (node (lf 12819325087) (lf 1116987273641803820) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397716005126304) (lf 1103469879971020826) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375413) (lf 8781370836397368541204) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740061023700435124228) (lf 3391845) (lf 999900282413105174) (lf 9740061023700435124228)) (node (lf 55528357437477) (lf 9150422815860589019164) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259970569) (lf 1116994970223018042) (lf 57729259970569) (lf 57729259970569)) (node (lf 16644907238) (lf 792716006916276232) (lf 16644907238) (lf 16644907238))) (node (node (lf 5435957257) (lf 85770967367708) (lf 891813892027105312) (lf 5435957257)) (node (lf 97318390243469) (lf 123151745187880) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 126450683002952) (lf 16040730831) (lf 16040730831)) (node (lf 141303956185305) (lf 999917873659625480) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14564139169) (lf 102259413696523) (lf 972886382303821862) (lf 14564139169)) (node (lf 1581241) (lf 1008900880973856812) (lf 1581241) (lf 1581241)) (node (lf 122610245001371) (lf 1026940568922259546) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 891813890684928012) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 126450683002891) (lf 122060287705182) (lf 4228112407)) (node (lf 141300197695665) (lf 1116998268757737524) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731139018789) (lf 134704671260708) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309887) (lf 855780696156258324) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 7453376399873705295892) (lf 1335429)) (node (lf 10625612834976808796176) (lf 125351439925259) (lf 999917877820375110) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 7114227764) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 1103496271069052996) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 3441009) (lf 7010483408616565243930) (lf 80999653353768227677749252)) (node (lf 11745419427) (lf 918820091662532636) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921925) (lf 1008911876090298432) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 8560009900915381501960) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 9060401192) (lf 1044953871544025120) (lf 12013707411)) (node (lf 11879702695) (lf 1116998268757737512) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 1026932871938080844) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153055660864929980) (lf 792716007184711692) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 120407060603027) (lf 5637734411) (lf 108864000622662) (lf 120407060603027)) (node (lf 846779546229620890) (lf 1035922479140896812) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321435) (lf 1103489669972656136) (lf 15101321435) (lf 15101321435)) (node (lf 3490077) (lf 8560226075896518934540) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 828747003898052630) (lf 4630585349)) (node (lf 15101075617) (lf 85767678656540) (lf 15101075617) (lf 15101075617)) (node (lf 125358017388738) (lf 125351439925300) (lf 125358017388738) (lf 125358017388738)) (node (lf 1071984270166999206) (lf 5460866824533992112136) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 385041) (lf 3539321) (lf 936849887898239002) (lf 385041)) (node (lf 90068884478223274941366282) (lf 8412697168098940895260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 105560230510656) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007699) (lf 891809492369981448) (lf 1007699) (lf 1007699))) (node (node (lf 10537312403) (lf 1026915279751708683) (lf 909828290805055524) (lf 10537312403)) (node (lf 105564995944592) (lf 119852807913512) (lf 105564995944592) (lf 105564995944592)) (node (lf 119860928987282) (lf 136347495612500) (lf 119860928987282) (lf 119860928987282)) (node (lf 3195139) (lf 7010483400919983849484) (lf 3195139) (lf 3195139))) (node (node (lf 1279038238836817932) (lf 7114129419) (lf 1044943977013116998) (lf 1279038238836817932)) (node (lf 106115691405487) (lf 8265123224305089069100) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490649) (lf 891789700288266252) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457321) (lf 972862191839690772) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7231862348606289805445) (lf 3211615) (lf 792727002972241942) (lf 7231862348606289805445)) (node (lf 12013854883) (lf 85766739230748) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 102261695512634) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500738633) (lf 6124985639985762959368) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302663) (lf 85764591550475) (lf 7674593220167616217120) (lf 1302663)) (node (lf 1351104630041640972) (lf 94563771711528) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 112157300195400) (lf 5436465223) (lf 5436465223)) (node (lf 958549) (lf 972885280778911752) (lf 958549) (lf 958549))) (node (node (lf 14563942551) (lf 123154631229492) (lf 882806693175001126) (lf 14563942551)) (node (lf 12819308711) (lf 123152416636968) (lf 12819308711) (lf 12819308711)) (node (lf 12765696389844703002698) (lf 1117012562409111638) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326217) (lf 828755799320117260) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939732) (lf 123154631229524) (lf 909835988728627270) (lf 8117414157133615939732)) (node (lf 21475369022) (lf 1008908577555300404) (lf 21475369022) (lf 21475369022)) (node (lf 6913040483) (lf 909811794976522266) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 8191093040436098662420) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205152083120300038) (lf 3539301) (lf 7674728322658879438870) (lf 9740205152083120300038)) (node (lf 55528894341157) (lf 864776896133988380) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101532530700077006856) (lf 8265123232001670463546) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13355992209000575549514) (lf 7453160220494521352200) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 11879456909) (lf 1008892087498440732) (lf 7305766425083811184672) (lf 11879456909)) (node (lf 103915460010125) (lf 136347495333928) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 1026940568519524424) (lf 14966972615) (lf 14966972615)) (node (lf 1153058410180837560) (lf 5682263784414951669772) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 972878685320429716) (lf 1026922976333217803) (lf 8560289140584953397286) (lf 972878685320429716)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 1026943867457142880) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162391) (lf 999900281742016524) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 136347495612427) (lf 1071984267011932264) (lf 10805829783)) (node (lf 9445602264933595545760) (lf 119852807815220) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13134604253569890156580) (lf 101166210834470) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440961) (lf 936845489449074708) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p38224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db603180cd0eda23043aa807b000a4de29c3c063270d204e031939a8ee303343b68771118222c43aa8813273701e40038450a73303fc9cb449b812a126a9cbc06f063e03aa9cac4750a354cf60f9808926794e4e06b80e906714e4601c80a2a71f035c19e538d8eb21f129c4c4dd00c610349c4538b80c64e262378452a70f001c03c47778eee03329c2c06302914e0e06980e506714e0633e848ca6ff1d6441b474380c61d0a9bec76d01994dee1c083baa6f30b3414c48ab919222ac364537787620dd29bac5cd0a514dce03182a7007a01da9b8c063007e11dc03c531783ce034c07283b925ef0f7419e47b780c61d7443287b7052e004400292f68ebb018c3ae8787262d4dbe44b87f4a6db0b4c19a5301802e0334980873e8f9321943e4530381264c0a9b5c0e90a512036458880c90331fe440c536987d20cf23c9c7f710ca1e4a3d7c7af01994d9e02a82ed04ae0a1a3b7c76f01991dee01d806301ea06cc03c877b02754d969a683e4a6c7018c077809f00f24d863ac8764a6bf046c0a3535d8a66164c2b0535781ca4d5a15ec08b05791f9646487e4a6b7018c07a81eb043e051c9acc7830f4d4d5e069833ca69703fc9a5535582120cf29a9c83b0ff21daa22ec07109e6103c22e53518f9221943b4534f863e0cf2995c08f01fe0bdc995534d916e1ffa9a5c2f706711bc637893498e1222d446488c6a68f1f743dfc8a30f7d1d463a88844a68b29d409b8c7490a7232442948b7917222da3bac77501994d0e1bb83fe907f232441f47e38dc20d0c1aa47538ea61f8a9a0c23b08014cfe1a183528ef71dec4618756a67b046c0a6533b89ee03aa3a5c0fb0e954ce612a8286a6631b841a19330a66f0afc3e1c0cd26021f0a3e0c8c10f814cd6127862505391ece45887b2a6671e9c3acc8b10eb14c2e0328146829b0194066930b02994cc61a992cd07094cbe46987e2a65b1b841a992d90de11d8e4618762a49b1b24384924d11514cae02a80b2a6531ec4993c8c30f854c9611d8404a637019c98d530983d206d406680a10f5f1db446087608e97023c02580b28e932064066874b0eed1cf63d787b70e7a1d243aa881726114c8e3b880cc8e8703343b687710e7a1d0c3aa881326134c2403d5321819a114c3b8931f9162204a98ec7b710ca205a98dc24f05314c66206854b08b14c5e03b8003028d4c560279270a6270254988c4f101d54c3e98580cca61b1d1c066478391621e0a985c78311621dc23a3c7470ee54c2600384528eff23043bf52e780ca00f407a879180ee033497387548f0b225c3c847478e8e1e140a3530783e2051a982c8c10f5d1e36461878ca607095c168480f9182203a980c8c30edd4bfe3c88897104d4bf63d18220835702440d552fb81a60cd297cc785112e1ed297bc14700ee4bd63bf88c10ea94bce3d292f191861dea148c09305214a2e04a928aa5df1d243db488d91922232976c0f9043d4bae07f8338859b1edc06687490ee90a4619382cc85130a2400f8290835f02440d752e9849e0a5a0d7c123035d4b9e460876ca5cb01bc195825505492286353874f8e9e2282971c071081e1182970c02100660a1a931c05124c523164628708a5bf02440d752cda59a1f8a130c25f04c21b5a95bc3ab0b1e4ada3a8c75111794b7605384d8a5b706240dd52d9916a1f6646487d88e9b22dc3a687ff07bd1bce379874d11961b6c38446f38dd21b6c45b86f2a5af1b7c2978542a5ab1bac227854ea5a31c242da92d1118d1bfe371873706f21bfa12cc25900691d4e3a987faa5a720fc968c8c910d54b3e10d83e0a59b234c3eb47db86aa096e384825b0fb54b2e36d86f2a5931e6c420c8b91081214642888d30f2d4b1e41e92c591a62142456c6c910aa22e445652c38a9e20f4424c8d310914b061cd839d069e0b2a95fc79b257b22e43ed52bb8b1e029c11c81e0a573099419482caa56f08dc05381e0a56b0c9c16452b3864a0b2a295c5b1116e22e443645218a42035c29552b18e5e1bf2957c6df0a5e1502956c01d00621102955c39b073e024c12b832705954aa61e1839a8b9f105c2e752a7812a13e420b849aa54b3bc42368ee6a5470e941cf52a181a6035c2d547ef91821fba94fc733253b0ea438f529b80e2117294cc815252f225c3c252958c561b5a949c0dd01c600d2948c6dd0c024a3e384887904b722e4465425984b2096c36b528d80e213e422e528b89f6126a944c50301d54a1e2c584d4a50b13d4941c2030b554a06018814290bb230442e527f8b16136293ec0d101be090a93dc68b0e3d49e637186fea4ef171493ac4f50a5149ce19e80e50485020e0358105010549c60358082a4df0424936c3f5067949ae28d880f118220ca2e7c09509f2124a2e4c5cf0b921c7a934c5c30b761c7a930c09508224982933c4f308bf01c4207845ea4cb13cc294526380d6041c0415261895e13c4249525f89e6117292ec70907be231c46487fca4b71a2c36692598b1e0eb438f52578d9a0eac92ac58f0e3d494e382848524a3157c927c70910a2493646988c4a4970ca4166524984ba0b22923c705090a1a0a43bc8c910ed491616c92438e121f4445188cca483162c38f523f8e0a12142b2523d824204ac0ef523b8db61ba43795239825606a291bc7050b2614cc2af46ef8db61bba91ac50f0a2a34ba919c44f08f5) (ReplayFast.packedGroup 6 0x6ac095857aa8af043419c54558ab216aa31ac6350dad106e20d84190dad1f0e045831307021f0aa29c5cd0a41514619083e92881513e20a8440a89b0fe41f9871ea7c70bf49f1544b87ce0ceaa24c3ad0615511e190810907d60cd2a22c5310abd510e2c98220852f091c14b9372a7ab4f5404f5441821a0cf2a1fc109284950f62708820a87701b410580eaa873183433c543787e21c7aa1ac03908ea129403c9433a6c2028297ec77f25f950c61918334a85f0c8c19c53b580da4ed2a16c10d0a4950ae1909354a8530c54991542781d2148aa12c3eb0679063e1c081f3031d508e1f4832106790f061e080eaa8430c8410793aca513083c944541f88121142a0ec2210142506e3b187a4a8331054222541786ce1b5a944c32f2511505627f8462a8271df43b25411a6660882a07c4ff253550361a18382a81708843d38783028d502625280a0a80f00cc146540586a61f643fe83dea80718bc23254018c1a4eba9ffc149252e005a9fec4f30a45077607e81dca7f7183437c8678a7f31e0c983430186020bfc38f53f78c3619da9fad32f11894fce207929aa7e3152c0a453ef90424bf29f6c5bd0a514fae0d88142a7d3009414353e78eb201ea14bc755260a0a5a9f2c40908a54f8e26480b6860f14040754303860e1c6c18153e19066146a9efc05501fa0bfc0ea80b2a7bb0f749ad53db909e1b229ecd2c50abd4f5e3bf9306a7ab046c0f493d38eca1e0c98553af881e11129cac7c9057d4e46384880507c14e2e2c58242882b105420986d6a70b015418084cd016d4e0616980b2a6fb01dc9bcd2f5260d4d8e3979278a67b232c99ac86f0b614cc641888caa63b1be433b41dd8a5207742925319a63a114a940c02125011ebe04387aea613019c9bc52e781e24c223a4c4e50e911cf6034873ca4e707ac97348d381ee4e52468c08d2701233e18b933c919b01a499a48c989ce4c623bdc1150ef5231e043936291870424939414783d6051a460c071275d22e60f593849163137c9c548a3810e4e4244cc7072661225e02c828680f7018c03d407780c601da03ec06300f901e6031807880ff018c03f46838e061a0a342c7030d091a0638186808cff1c0c33f45678e0a159a2b1c7050ac5157e382855e8bfb1b742fe45ff8dba17fa0c7c089031d0a5e03382968147021c05142bf81160afa0c8c08903210656044819488ab01a422a445380d2114a04fc087013d122e046848a88a301a4228445980d2116222bc06908ad064e04481928537019c14d429d80ce0a7214cc067053105260328148829701940a54489811a1222050c0870141224628884a686af1b841ab43558dc20d521acc6e106b1151e36f85468a8b1b7c2a245438dbe150a1a9c6e106a50b0604582c0891b023424643838e0e0e0a2b2c7050ac91586382856087131c1c1c443878e0e0e1a1c2c70707091bd636d86f48a831b7c2a046018dba18022fcc6dd0bf117ee36e85fa910722e4441484d917221323dec8b90f7921e645c887891132324463482b919220aa3e6c8c90f991e6646487988e8322c43a04871916222223bec8b10ef92086460937c8e77230439d480791822082402c80710091fb640387ec8fc3201c3f047d5900e1f523d0c8070f4121be438886e90b321c442c484f90e2213a422c871108920c64388830903f21c440f479f90e21e7a445c8a3112122164518884905f228c417481d9146207243dc8a310f51d1646987449103234c445486791a622023fcc7f910cd20ee3fc883a90cb219444c4863912e218a3d4c8970f511cfe461873e9017230c40547ad91861eb2384c8d10e11232e4678708918f231c38448af919a1c22454c8cb0e111b2645786c88e8b22a436440178e8a005a3a0c741002d1cfe39f80168e771cec00b52e980ce4ba2983c11b00ca4c1a9e2c1e927894cfe370933ea6bb1c149ae52b981264ae2959c09325654ad604992b4a5631b8c958525f80e2497a9e8c10724c949de08592768927025424940bb811e02ea05bc08f016d184e3728612892b025424a4499812a1262152c06f05490b4604982d08593024c16442cb81260b2a924c09324910b3e04982ce8df71b8c37d40b5811e02d2059c08f016502e604780b88c231b9430846198dca186230ac6e50c29185e37286168dfb1b8c37e47018dc61c0291cc091247106a604881a8834f02440d341ad812206b2230c07108c1118e0388462a51b105c94653cf809e020a9e6c10726294f2e398871ea7931a1c38f53c785a60a1a9e2c089022a06cc0c753c3898a14929afc7dd0fa3228c3e841dd899217220edc1dd0e3a076a9acc1f326be4d6410f53c18d16133a9afc1f300ce4d7a942c5c525091fde306844288cb01c4232440390ca1fda1fdc4030e220fea414c7f910514efe3b0878b91821e2a0a3c113028d4ef618593bb81fe0cf29dcc37706794ede048820927594ed60ff80eaa497095414647c38f860b023fac09324951dce27f8644819b03343b988970fea0ee29d9c77301994ec60b08374a75f043427980eaa75b04349d5c4f501d51ebe3d780a2a7530c8c19e53a7846610123a3c063019a018c3a353a5901e1d523a4c063011a1d249c448a7914e4e8e403880507c94e8624e8524a70310349c052e986224ba29cfc10d27354e7640888239186208a9cdc093063a03aa24bc095092d)) (q (ReplayFast.packedGroup 6 0x240e48188a8aa8752e42a055418db61bbc45a8fb990ee222435e85fa9e5f3ee40dc8f2eaa7f06cc0da8f0c9e8b06dc7a2553d864a0974152553ba6e254e697a930aaa6f0c7ca96553596862ccc2178b22aa670adc462932f070554c613182650dad54be388870b069e1b5c132839eaa5b0954152552ba97a0eb405a5529a73a1232a93c067048e1ceaa92c08d09ce2082a91c31703f64c8aa90c0532a3f03fc17380b6aa3b081c1ca81a6aa370424a8cc20101d5545e0849515840603aaa89c50108c5544618e8338aa1f13cc292550d863a0b8c12b82c8aa1714c42b055098bc217fa4e5c05d2831265ea8489970862272aa84c433085a26caa83c6a72a0b1d3c45d5473a8e61142a81c03909420282a80c55d09114d46127809f26a20af2a7fc7850ece0282a7ec53124a553ee43788caa9f3024c19380eaa4c3498478954f78226046c77f54f582524b7aa79c73f0ead4e369c682bca9e30174a77c60d051953b602e8034a9d7092416a82bca9d31cc439254e78be21b5aa72c4ed0c3a114aa71c0e901ae0a9400f9270a98b13e4a6254e183d64c3e987814a90db16c4435886d107e22dc2a3854308d21ae437754df87620acc1cc433f81fe02da19bc33f01aa0cdaa6ed2bd0ffd536e1de94d986920e62a6bc58f0162079257ccaf915fe19746204af98cce196457c54d58ca61a9aa69c5df0bf5534639b871ea99f04740d354cd8f3221aaa65c6df115d53260808526a98f0df493c54c5882e1192a61c7a1037d53062fc8879111d111e37088ae887f10fc0108446a97f22bc3a786aca97b040405b54bb80ae12ec2088440a973211446554b7907e21dc2fc86c30a8152ce21984aaa96314bca57c83f0a8152b6043808b05b952ae2c380b1295306840f154a1918a22043415497915e222c34254938da2184c308805d082611026f1c7e7257a1f8a504ca090a85376e11d83fe9bb316245134d8d8f3e232a514c86b0b61289e0d0857c942b17bc01a4a09908a273e45e92ca93730224046948d0a622154481c8410a85224e2f785ed00691ace51386b30e061cbc51486db011a022c4628889110222d434286b725951ace513889310ae222c3598a15120628242cf808d01161a0c4c8c68f0e49240e38294b1112523761d2871e84731ba4965934d07c108a611c822901d5159e299856691271acc50a88dd011a021c04589031412167c4c889cf0e4a1a3c5138683112620c4254850f137127de09b81be93231acc50a859f0e4a1acc50a859f132215ec24786a113cb0cbc39449918d6628542cf87290e4a0cbc4c8848f0d4126463598a150b3e1ca4392832f0d1e14b44f2808d0116289c350868309ee223c44588410a82108ca5084ce9303222c457490381120234a5648dd811202342c294ad14111e761d883e08db34cbc3cb46b3a92e23740448087011652ac3598a0913ee26446c689810f3a1c7c36686d90dc61b3c51489412922240c0d08db10afa37641cd8ddb1bc616a42d383272916258e0b881de92831e6c3d088b712531c2435a92ca8f3b021c0459493074a1e744a089630fa20b7c13a89289b1b52a43838089011636324fbc089011627dc4c0870712c61b8450e4d8d92c628764628343265e0e224fbd49729561acc504808d07460f0c38f87290db21b8c36786e514524aa450e89f70aee1ba432c8d8d0de11acea5594970d66240c3828089011a52bc38f86d9118a2794962948ca95f1c14044808d295e52c42b254af8112022c35886c7118a1c2499787a1071252444c083a313211ace38294ab292e022404686b3295b52344f246b38112022c42d92c50fda231435986d907121c7c1d38980a95752aca578902a95752ac4c88089011a52443ce87970f4220bc96294ad14121c142b286b10e1152ae044808d295626041e187290b2252cc50485870ada15ac4e78de11bbe52d699894a4a967022404687050ac652c642c94a9119552be044808d0b12163c4f28a09139e5234a52882f10ad52ae3838089011a022ca55838707120ec43598729115e23142c8882f258a158c50494ada94a161c4e754ab8fda1c24a54c6df13c9529e1a18388a947095c1655497a92e528ca5289cf0d0e289ca478a1ca94b02340439494a9470234045882f144e1c0c34286af115d523e046808b291d525e04680871126222c418949729431a1c5138a1d0e061b74457549f8e521c9c1cc8329293b140c350549b916e223aa4cd3492595525e4e794958a2212a2a48c089010e5242a49c089010e0e9c4819491843606f2a47c5e10d0952362988564a917023c07e80eaa913163c95b83ab01d6023c0f054878e361c74267541b843e506c04f50c580ae02d283dc4970936104493f504780b20a32820d04103e241ea820d047208207e4862504783ee07cc0fd9046a0f707d40f9907aa90b1d8c4085483881a11c4a40c453274a01ea7b2c31b1ec94eae101810b27554a66032854b11924a640a4547f80820194078947b028e51f63bf8760a8f706e404f54798dca0a32a3bc58d03c951d601f846b08a651ce9d28078a8e346f47ccc46b23693e3e7cc86251f1d51be02580b4a8db0c8ca35c4f70d4151a61028123034d519e34584d68bb315d491c45d38bb21c3c2e9546586420ce2a31c09f28360882a30c10528bf0144938545d83ee4c2aa2dc0f3008a12940515459834e) (q (ReplayFast.packedGroup 6 0xc5c3db492facda11acb34886d0a2a15ac07180d100de0094294917b242659bc8a682a7125d59be3069046acdb145407180d100e259aab34c86d2cba145407180d100e259a40b8966b8a524872b34c47110da597428a80e301a205c4b31c529245521b628a80e301a221b4b3184712ccf14a481a56658fb20d62b31c51501c60344038966290db145407180d100e221b4b31c529204121b628a846b2bf640540378fe90ad6580c7ee82a710d9598601380190dca11146e4565fa3c611c48fc565d8a2a038c06896450a5247bab2dd65b08ee11ac8f3565ba3a611c48ee5659a3c2582623591d6923757f4b04486d925e21b448d565783b202cab2ac0230032072c0a156038c1a580ab29c60d05ee0a2ab28c03927a60282a09c1b928253cc679890a1036e3d02798c1b903663cc2b27c6c70d76153ab26c77f2615592e17d8334ac930c5ca7056478d1602c426c56458ad6155ab21c40d091158ee06f80230352495496f5637916a1f641a94e5bac4e397471f81b51cb5589eb138e45036e3a22b13c1b90366390aa09c0a1282604f2a40c06b010e023446b8e4d09763b3a2b5c56b2c4e58dcb1e963b2901590619e8eb8ac771be407080d100e201ac19e8eb908de467ab1cd6311d99520603696272c7a1be4037837106820dcc1d89637131626bc4a6899d134658ec3ef880300da01ac1aa963907c10056038806b1d9a11b476b4005802a0014a40563f80e201b40358e8708da39f2b1ec37b256158ee036806b108a21bc96b85b32c7304bc108817aac2f0e9cb0b563786f257e2b1ac03f00f210e44058756a5ab14bc96a48eb933a04dc475563380e258cc2378475202558ce038806b1cd2119c733563188de11d48e9562f804e00643048444ac5b1a2494f562b86f2565ab14c6890e3d589e1bd9362a8eb1024a3a562580e201bc8aa562380de455ab10c2a71d89587eabd8352a66b4cd445251c9a882472277bc06b1ded587614e92f90291586e1ee9610ac33006401286870d160a3aa6bc3ad29ad585e2c481a103bd5856089814cac27163c220561181c2034419e560f87860e8c200560d8b121c7ab05c8470fc5449e037806d07a60d241ba4ea980de01acb05960d224e0aac754560d80de01ac15482ad1d61582e037806b1dea45f4153914eac1301bc8a955fd854e44aa2b5c37b0ad657f2b02c07100de57fe2f586408ad7038c06f85ab0e5e1b8c0688071004e006495896050a5247842b59609088a57fc48f844f122558260358ed100e247848eb846b122515ae0358ed100e24784036907501c20344030802700320a9c8d09141067a0ce417182f705a60ea417c918f1ef61c7c188803901de161c2b5856d088247ac85f91d709ca128c0f887aeac0f01c40358ecd054e44f2b02c0e301a201bc2949164ac070064012828cac031bac9ed92d490d34b542d8884910d157fe3378926abfb47c4afdc0e301a214a2afcc06f00da0f241b9457181c6009c25885710925555e38b955690271d6c40a846f102508b60359271003608b4075473d8e7a0a62afbc6d10daa099aafac2d1059657ce1a495e1874a0e6a9dfc0f303ea06dc2ae9409277e5782af8c58903c957be12395ed86320a629f3c51b27ce20daaf5c80d10494a4e9498464abd3140423255e78c6654b2af2c4bb2bc7104424955e1822a06dc0c855df8aea4b7a92ac3a724a957762ae8194abb707ec18d83baabb307c408d8148abaf01940fc8774abab107c36b55d386220a72a67c1c9299d574607d9270ab9f016430b55cd8396533a3ffc8410ffd572e120851f0bad57261d681e128ee571e08e92deab8b13f420f8494ab8708a4ad655c1915e222c33f55bf9116215aadec8810fad536e1d194daab7701b4035823f02f956e603782a5005603aa0dec851037956de1d1871eab6b1b9c377529d8e724a72ad9c4312b6317842fc55af8d721aecab055ad8b1a175aad5c3c92ab54d0638d870d268156a610094f8ab4f10c4a5b55a5915e20bc25654c18bc2530433f5331a6622242ad1c6910bc619faad0c3ad0d1602c4184559f8b16147c05392bb0e361352acec057017555de3709576ab373abc8af846b22c156668a891630cfa45b2acac6e12b29565e39b86fcab2b22a495e8352ab27222435f8542ab2321242a8558f87621c9aac2c5872b0956362ef86dd2499562e04a80910b1215faac4c5112679561606e80cf012a023c016801b2b0a561e06e80cf012a023c343954aab0b14a422284d0ab0753ec2d95581847e05fa364c6c92aff21142a04fc98b1e13527dbcfc91f6e06d478555738b0a55caabec3550fc222fc965557b90f61f72ab6c3ab011e0244ab655799f8a06d478154c3a9861c22abbc25b267d55c636d9570aaeb17842fd5573812a02442cf857eaae34d24ab7c6670ddd55b62c6823b03c155ae3238612aad3121433f55678cba17eaab2c4850abd558e2988542aac3150caafc355108f1f84423555d807201daaadc7330e5118a631486d6aab322bc3a786a4aaaf51e41855555914222baaa9c8af10f617e2aa8c88b0d01553e06d80cf0679520e2729482aa7f006c015828caa672604340509f915e1d3c3544fcb8e0e222279fc7072a653cbe797953f1f9606dc79f4f2f9e5e427aaa6c40d29e5552e29484d4aa930d0c3ed554784660ffa3a8c7510a85551606d80cf0671) (ReplayFast.packedGroup 6 0x53aa8a4c5c502d247da823c46b1c46170c8a490469c473fcc71151498e3e3dfc7cc504788de225eb3191ee8c9739944ee89e11dee170c325807123c6487423a920d2cae598a325ce6513ba278477b921f0b8601c42dd85c523c6443471480f5208e488423b920d1efe1c7c8de8071004a0fc444b9149007a01c403791770556038406880770eaa1d5c98287ad0676091c16982e50502465c325931b86224c6a44bc2f5112d411e77b89e100e22774732921f0b8a443407a8e2900de45dc8f185bb0b8614ac07080252cea59cc9b99149112e411ca3886892c321c7ab39c06d00e2421c2e2910d03d603d40709672aceb27840368071210e27747328ef7243e171488681eb01ea01bc8bb852b01c20094b37914926e659ce3ad87a904460f74a2091bc9eff038c0688f7e852f0a9c14b527b87e249ec19c566b804600640a1521f80e2487a2e1c7390b8601c4b0891bc8b871ce4070846f2392170c914d611238947268e492289def27844ee8e6500e201ac77b8ee72c8201ac77884671dbe595c398966382d2176ab2bc0270032162c220564180d63b4a77bc9e100d63b4c07180d11dee1492a25ce8d27d70e940d34ef793ba39944f08ef727d63694a25562f81a20064b2b4da580d63692a25d44b0b8616ec07080d100e201ac7738edf08d23be4b17871f0d160ce4762562f8e360dec973561987e25102a25c02300320094b0c889728f249a41d68142a7d727744f08ef709863fcc9f580e101a20cf490153eb80d649a41f88ec4a40701ac7624ff3804e006437284449eff130c29249e193ba39940358f7f13c216f47f949e19efe399403589e11fe705c476a49e19cca27747bf8ff30a560384068806f00d617042dc85bf13c2119c0b88eaf1b3a3b2c74990fb0e3e480c18883171d6e3b2475c82e52895480e233806b1d96009c00c8441093a520407c806d1cf207ac26f80e101a2018441087a304460f74b20510581c2034419c49e19efe01ac8828e64938b06841a4839a932f265c4e2842f13c144160b88ed09fe73dfc732807100d605c47664f7f93ba39947f98f7ea07b038c06884b30a493fce2358475084601c481e85bd1fe540f603881712cb13dfe4ee8e650a5601c4037806d00c2009c00c8f7f0b7a17042dc85bf207a03d40b89105088a43ec372871f2caa46dc8f09075217e45942388089023647ccb019141007a091c9b987550efe1cec22588b8a36f006407a807100de01b4011846f08f241c48f3916103d6580c89e93730eb61ea49f58220a20b58c48eb50fb804e00642228687088140f60388171207343e423790f6a067440c23791049eff3dfc0b8816b21f53dfe0388f7f1fe705c48f24f7f88de3fcc2e385cb1efd40b69019451236d3dfe7bf817123b5409629286870cf13dfe07a806d004e006422284410dca1a1c24e84c50e3e05c4b2a90c120ee3dfc08d81f11cc13fce0b891f09fe3475c2de91da93bb59144ee4fad854e45024eecff101c603440358fad13ba3b7c233967293bb14ac2b58a1913ba01ac7d6806d1d063fc403884232bf64a9437a88b5107e15142a489f29f5b14ac7f880e301a211bc2388ff32cc6038c068806f2c0614a48bd8fad22993fce235846f01c6034429492129fe3038c068807100d63fc4b228ee7241a11d4b354ff18a5639947f8850500e201ac01290251fe63fa2812c07100de01ac0b88ecd22c211e48f396032c0e248a7f8c52b1cca038c06885291fe1406635d83549fe301c4037806b004a47848ba8ee502e23fc27f9cee71fe33f047f5d66f1f5a45227f4c07100de45da7e0d21d08f24882732c52b1cca01c47e090211fd201c40358e6908f2409cb19806f1fce580c7d68fda9fd33994038806b1cd23f048108479204e408c07b96331b9640940368fa900de3f9c29580d1004e00642e085b90b7e3f340f596032c5e11147ed871f0bea00f412382a726e61d5c3ad87ad0f520a04110822305a606c41ee83af01663c440da82d51f760e3c7f84fdf916a20fc2a34fddac663f4e013801908813f060388e65204a57ec2de90229ccb038c068967508de11c4732903b206a4fb481e4e65acea14ac73295fb08d611bc80a8fc12c063f727e0c06f1fd23eb615389229ccb59d4235966108de14ac068806f00da009c00c8e651f5a3eac7f49015206217042dc85bf1f9e03d40f596032c5e11147ee871f0bea00f412382a726e61d5c3ad87ad0f520a04110822305a606c41ee80b3075e3c540da82d51f7a0e3c7f94fad80da01ac2de85c502f93996b30806f00da40e48198feb1f5a40642e685cb1fa603d4b28849d098612bc732902d1f821394206963b0ab2122441296030eb24dcc7ef565181c603442924e65823607ac07a849d098a3c64730c1b52ca1094e035806f1cbe038406883171cca4da4730425184a609443a2567b8c4a0c64991931f08b2004c0a6567580d6398c03580e101a20ddc19e8e608a57038c068806b0b5a145429596752cf314a47365677902a4c7c94b932300160522b3ac5ad2ce93b762348edcaceb145429580e301a201acb3a85291da159d60b8852b00d6038c06885152ce714a477856698bd6184ab2ec0230032163c0a152e78cf219dc2f58616925f038406886790d120ce2436c08925cd14ae436852b02e25972295d6690c8e1454497852b0de959c641187b0acdb)))) (q (q (ReplayFast.packedGroup 6 0x1c4292965888ff038c068852520290fc6013801908820fc40c1817108fd170e036806b03de07e473a4599900a0f7a23fc49d0886225c27583f11fe6060c2c880e101be0344037806113c228042c58da503f2152c23f859908e240d47f68f7f095e13142e685cb205e3c6c7ea871f011a03bc2e196491f86400c808838d07ee0ceca6b94588b33152c0fc85ad09d601bc03580611cda397c73884af0c4239ac464881510c6166223fc443112e060c1f889e1140236942a584230c8e1be4737847f103a22ec37a89fc9cdf060c1f886f90886225c4f08a010b163fcc7308e6f1e1213147ff4e6f9fe6162c6d286f91cc23ffc25780ef0cf219dc306861b00de01847f18ffd1fb223249d293729cc324bc7324da58b163fcc070806d1f563dfc2e5871f2c323e92500c9e10886225c1f88ff3030601b450084711b4a57ec7d581f91cc23c5426584cd1cca3ffa730cff32bf61be47ff892f1cc23996b0883f787ee50da730c06d1f56127406f80230b1e161c0bb81a91f9e170c7de4da581c60344b334a0180d6038c068967893c3110c44b84eb07e2060c036806b08de39642a589e10b5e05dc72e49e180d6280428b89e09403021c0468e3f097639aa4f0c06b04a601b472c81f900c21ddc3fcc7f90b31225e1f88183088601c444b89e120421454038806b1cd211e481381771f9a3f74038806d1f5201ac7348a0103f203dc0378fe700c2369478884bb203e54943aa960326e63f6a6d2c07100da3ea40358e69140207e427080f700c2021c9d987a90446586c7fd4a0180de01c47f383171ff6403c4f7c3e92c2127861f889dd82e2060a44bc3f10306110cafd81710b8e01c47f98f7f0b961c7c2e6802700323f3444b84409243037c01192df123f0e9c0d4489780d601c4734806d1f5203d40fc85ad0b22037c24e84af098a3c4401c85c31f76225ca2c81b12839225e03880e101a20e8c1d2833b1ff5170e07a85c287e33fcc0c1844301c60344038806d004e00641f888971efe110424e84c5123e40248388f7703f2248429449d58fc20d62490c06b00e23b34077806d20e217342e590f70e3e59542e190bc923f225c0138019088212bc7bf83f100d63fcc0c184430b2201b448f8e631cf23b3c2a595fb0b961c7cb2a8e8b0afe15744f7491f8886225c0c180e301a201b4238891f20f2152c4ea8528923f247c2388897004e006422084af1efe0fc47f9818308861644037806d2c0657ec2e589d50e3e152cb2a907320b640fc82a857f0aba0a9c49049d5884615544ea89fd1fbe1bd248fc89700d6060c07180d100da14a42e6817a912f01ac0c1844300de01b448f889720163b4483a916508e207e42a591f32c0605ac8a090f9007a0a9c07a80770eaa1dfc0a548978886247c1f8806b030616442378e6302d63a4c2d788970e62175a44bc06b00da225c73c491f8306110c038900923c205ac87b85af00d601c476691b721ed0fc67f98183088601c401380190e321c3c220858b0982161c25b963b123e0fc480491e123be42f42ae816b140216bc87b491f80d61c64013801908821c3c7f985872c7612dc260858b1da2398c7678e8b0aba05ac50085af1d250fc601380190882163c260802308de050c80541838306009c011801907e2162c2c68441028627721f8c3f10306038c06885230982247c4eec07100d639bc811846b202d247e0c183f101c60344b2e85228c97086c2db45c3823639821f8c4430b2201c401285bb07e2192c0b4891f0b863fa47e0921d221a11d42d78feb2419247e2c8864b02d214ac037806d004a2774235846f242645ec848966f0a964534153891e8c9705a42e9418380d6060c3258ec5208e11bc8e2464b888645240c18da51cca57ec80085910c9627847cc51498306411e03891bc9def1bbc96c83549ccb060c8d14da58306480a4f0cff31efe4f2a325c71102d217520c1c06b030639bc0c183f101c20344325846b2cc2405cafd94411efe4a7419c464b80e2408a1f8c07107e2408c237903087e301ac73741838886060c32585bb07e25842325c7170e221c6c2c880e301c2034429485d5289a51020c1c06b0c963b4c2dd80e301a201c429491e30b7601b4035846b1c4647647bf85c9030516ee038964123c611bc8f7452b8a5616ea325c4430c960fdcb08464b8b22038c06880710c963fcc0b48da50baa14a43e0846f08d6484a3e0ce2708ea3872325c5910e3e05a42ea96112bf60fa432587c113bb01b40358e9b1de23a0c2d788978a9627ca3e0c4eb00de01b4030846f222e45ec848920901ea152c46d96488c9757ec03885c31f820df449745c380e201ac77345bb80e201ac9528ef88a5711bc238922a8887038473289dd13c23bdc2e1864b08de11ac29584430b7647bc93785da8b7711bc235852b1c46170c036806b0b763dfc38f914903060384b0c45bb9c46038c07080d123b2510493d85248a57595c90b85bb2425110e77b864b08de39944ee89e10b86225c4f08ef70c963e644f08ef70c9611c48e58e6513ba278477b864b208e01b48348e6513ba278477b91490a56037c0378027003200948ac90ef2cde03d40f59135007a0a9c12393730eaa1d5c3ad87c10f5a1ea4110822307ba465c16983a5050257342fa90b9088606d42628f6ca32f06c403791592c5e0ebc7b6837f036a42e41c791890622) (q (ReplayFast.packedGroup 6 0x9c00c858708811f0606f8023035209441f8806b030604bc068806d003202d4059868b1db605ec2c387c11fe639923e0c0710f82399276dcedb01a2006405a847500e212ec8d74edb9dc201c477185091db53b8e04691b89dc301c40118317062246aca8e91849db707ac08980f51cdf01849864ddd836606c403880d10032377479890bd218e02d426584cd1cca42da733c55511e623dc484852f0dd2273e2a7884f139d23fe28a88fe9beb0fdc6fa4e5f830604bc714c06d00d605ea708c0df01a2008c00c81cd27d602ca128c25103d601b403881ef2112060c035812f2bf616f40be425181c6034412885289beb0384068964a8cd701c4b1282a7225d09461f8818301ea00ec09780d100e2006471487a70eb201dc128866b0e3654ac2628df51c2202cc2aa82fb05fe19a497391be9c230384068807100320094a6b8339050e3b6a6fac06d00d605f2335c75900e201bc3358e031b7e45da335c0f500d604bc03693730cd605f46dfc5c71ccd19ae0388019004a51e46fa425187e2060c07a803b0f4e1d6403b87a50ec61414097807100de01b403580611c2251dc72f88d502fa155447988f712121b7c29786e90cd61bbc45d88b3103a212423d8553085a109c0898e510e7e3d4c6df82509c230fc40c180f500761e943b180e301a239bc70893a101413b6eb129373225d3a5e00c93e89d1b03840688e7d87ee0cd2708c71d0e2e1c6c03880e11eee38447b44e6f81c2037c0688071004606c40dc8f31034e0e8c7374e298b5a0fc40c180f501c2037c06880710046088411181b103720f747148f31034e397c737c3a5066a3da272fc0df0362008c038818307e238a479881a90b0a06e47bb8e6f1efe3e2423b8f931f2a16f437c8e5e9cdf01c46de871f0b963e4a714c1b30362037c0688023003202d42c584c5096a39bc73e81a901a2006405a84b50b1601c474686cd1c5216f42bd4e8d81a2006405a858b025e01b40358e6702f939f60388ddd1cce4332737c0d10362006405981b301ea00ec06f807100de01b4030802305e20bfc1d281a72192429c85790c72156410c2059373022639b43ab4e5183723942736c08b049e1cfa728c0f101410fc6035807107e23b9a23fc77d0f1d0fc6035807108fe3b941f88ecd0306038c06f80d1004e008c00c81771cde39b42dc85850b16163477481a90882124c05a8e8d1db63b8c7288e7180924efa737c73107e139b60c1806b00e20fc42d68e9708fe3b9407c8e6d1b42034400c871f1cde06c40dc8e51016a1a2c0594e6f830601ac038847f1dca03e40368e7d03d60fc42d68061281539b6035807100da39f40f58061281601c403581b91ca2037c068807100d6008c00c81b10366512c0594e698372507272ec019004a0c0414349dd808203c4a09447f80d601c476680e106ee510475f43f180d601c4766837b00d601c42ab8ee68307038c06881830a5211fc1f8807100d627747668ecb08ce3b424eec3f108fe27726d2c07100d63a5474c84671d2d3646038806b1b223b6c77284731dd536466c88ee108ce3bd24eec9dd1cd9110e72a84671c9d094e75e84671d85060e23f83f10306094c221806b1cde17340b88e5c8ed7164472f444384a611fc1f8818300e201ac7668ecb1d26119c2e68ed084a736942d6847f07e2060c221807100d607bc1298d9d1cc63b3476584eb08ce3b442e38e690ed6393473381d92cd51dae3b580e301a201ac0308023010e03c40228777062e0c442928ec91d6e127405081b1036a54747454e6980d601c4766806d1cf2152c27587f884a711fc0c1807100d6094c0b88e689ccf172c38f80e301a21324292425388861644108818307e211fc7cc825300d6277473384691ce2155472f4e5980d6018472c877701e2392a7d3c4eb03de16b43fc4f998b8e39ba76ec06d00d639ec2338e809b2311b476e425387e211fc0c18d910886094c38f85cb1cdf05c4736c06b2c6639b26c8c06b02e2364272fc70d0e3239bc2eb4e5986223ad26e5c06d00d6365473d846708d23a0474385c70b961be46e5425380da01ac72f825302e2396272fc06b08d205c473342538a9613ac0f78e5f1f3201ac03081711c7e094c04380f1261d3e6600c802505fe0a1a72fc71b1f4e01ac0b88e709c230fdca204da588fe060c037806b1d5e05c472f4d9980d601bc6cc8dca88ff060c038806f08fe36948b081711fcd372e737871e9b4b369401f847f0306110c0388f991f563eec2d685c70b9a172c7de81ef1b964024708871f2cd603d400c802503620eb47d482872c0d372e2e3807102e23f046e583f71ff53f0603880e128823fea7dec0711f9a05c487b4fbbabf63eae6d2847508fe060c03891e102e240827d4d41100ed3e9e37c92e69f33369423b847508fe060c7cc89dd00e2408481386f91cdd3e666d2847508fe0fc407180e101a201c4b2c85250d160ce48cf4e6f81c603448124e6b8b9a57ea6d2c07107e211fc8e9818302e2404a4f0c5eb0c2111fe238846f08d6110c1f8818301c6034403889e108fe5964294806f22be152c0fc84eb00c2173487a855501ea236c4fe967b14031bd4a8286aa88ff060c1f8846b08de11c423f81712cc2406c50086f90b1639847fc4a01abf640524f0c06d20de05c47d348978b9a43d223fc18307e211ac237847f02e211bc1f880e301a2) (ReplayFast.packedGroup 6 0x14ac23888970a96153437788bd10de580c8a682a70b62248a44bc18303ba0944238846f025e01b403589f30dea05f445e821110de16da2ddc37b13f907760c1812f00da01ac0be801500d603849378ec4808f0f942db886f10050056128818300d6006401281dd11aa3b4423380151d963ae42dd8041008e3934b298ea68b77245c24e889700d607740c1806d1cf2044c46a8ed104a2119c7658eb90b761e043b18e5f002a01bc7578d9d01c2034403090fb2c063a9c123873f081a3b3c25b84bb289a3934079936d0145245e03581dd11aa3b4412884671fa63b2a44bc1dd00d6094446a8ed108ce3b2ca40849d1fa516ee72f81dd00d6094446a8ed10b76060c0368e79022601bc757807128ba3b243fb8ed50b8214543918ed90c4a284c32283f98da60dc21f7c041022607ac9e98e50852b038c06893c283bb0a5407a80ef04a211bc23583ef234246747b181dd21c90fbe14a80f501de094423580e301a20fbc292852907f2131444b91d887f33cf42e68f7c87df01c4128846f2cb20a540778f7b01ea40e470a83ee87e7009c00c84cb08810fbe07080d100320cf419c823307f20fcc17e80b509961c7a14ac25108e211bc038806f07de0a54b2c916523e64dcc48b429587de094423580e301c20344037829523b2383c8af93732276467419c944105f214a42e3929c852b060c01d83ef00ee0a543e2960312351f167bf8ff301c6038406894410a4a14a419c84c125390a56128847101c6034414a91ed07e312bc292429584a211c41f7818300de45ac8d39373228601b483c811300e2597c01d807700c20234272840d052a1e04735814721f90a56036907900de45ac07080d100c21cfc736829523264c3417181eb03ee0cd487e83eb23a10fbe128847108de060c01d80e301c20344038806f00da018401287570ec60fbcb2d965f22d641e48f98e5f0b9a044c291849d095e13148f68f81081a028c73682d30596464a1f7c7550efe1d5c128846f030601b43e28e5f11aa16ec83a811328ba473c4f783ef0b821fdc8f843ef830609442378ff30ec600ec01380190882037c011849d097212dc25d8f7b014206c40db927d217e0fbc1f849ef83060944237806d20ea044c03791650eaa00ec8f5808d081a549c48bd6032281235672f80e301a24dd40358183025e01b40c047f783f24fc23e2c7550efe0944237846b030601b48ec91d720de044c3e285cd1fe243d42a588b88f8b0944235846f2bf6475a1f8d5b7034d09461f88071233e0fc412887c501c20344a1247c580da01bc1b94769a69a1bd21f8c25100e20fc43b491bc8f83009c00c84af088107767f980e301a200640ee84c52a551da60bb82508cd707e4985442585ea3a5a1f8c3f52c210ede06f80d10b1e4e2a0eac1d50e3d0af623b8e1c84a30fc40c1807100de094487b90dd21d60af488282fd076e0bdc86882a701a2006405a80711bd2038c73289170b1a148c491850d22150ede88282fd00e237a473284c709960eda15ec07100da4134089806f21ba00ec030802700323d0404380ef057a19ac3b2809f01420b4c24e8e9721a24dcc12387570e7e109422091028cd701c47a080ef00da4134089806f21ba00ec3ac878300ee4dcca2e82ab21a243fc888960328a20ede881847522150af60388f4101de01b4826811300de437401d80e101be034401181b11e62069c1bf866b21fe07dc18b945d0f6e1e1c153840321a20edc1ee833505a60b8c15e90e28cd7008c06f81a706fe0384068807107d25474871936d057b01bc03890dd049e0c44077808700c2009c00c82bd0f8a1f243ac87410ed201dc9b988a30556434424e842522221fdc881425180e201b412887c111aa19ac0f590648cd701c48dd83f1030603d401d847508f2145411087a70eb201dc3358071235e580c8df48d59cbe060c1f887c11bba11d423c88d513de01c403680270032375483e908721161be4b098e609bbb1f0412883f1030601c4036908513df044c9ee961091ab1f0412883f1030603d4097807100de01b4035817b02fa23544f79175210a432c6ee83dd07d24d649024ddd80da01c4842803b00c237743aa877f028d37760368071210a01bc8ba80f501c203449b99147066a0bdc16993d51f2127be1f8847508f223fc2aa88f311ee242429786e90dde52bc45a48d591aa0fc40c180f501be018401181a91bba11d423c8e0313de23fc2d68e6703de13849f74e0380e201bc701916f1dc645e24f7c0df004606a418b89ef00e2386c90092071dc73b6c770c6f91cc1377601180df034e0dfc46a807100de45d46ee831706224814a8e91949bbb01b4038908500de45d407a803b003200946ee9373228e0a1c16982f705c63e449a891949bbb07ac08980f500c21d543ad877f10421ea445c82210b5a1654b2247c184a20fc40c180f501be0344038806f004600640d881b903661f048ba8f91219602cc0d382d306fe377499582e7228e46549b9824706224e326eec07123751f060c181b903620fc403880d100da006423a84790f8237548388f2120fa421c84580b509961be473090648f83008c0d880df03060fc423a84791bba06a4038806f0f823fa4701916122de45e437c8edb1cc245523e0c18301be06c401183f108ea11e46ee81a9037201c43e08f771f123e546de8f930df23b6c7308f689db7))) (q (ReplayFast.packedGroup 6 0x517418b8781261a1cfc73680f1048e3ad472593671d4911360358ec085e3092c221806b1d82005412881dd0496094c164844302ee060c089806b00c2103422687110e2e1c742ad8e110b8a012472e82f10f02051c9838e8885e301bc03580610e7e0bc43b5824f04923a823b5c06f00d63aac1238ea285e3038401282f1059517160358ebc8ab71c7438d817701c6034403584d70a4616f475e871b0e3a135c06f8023003200944cb855b12420e342bd81a70da20eb42b8c2870c2d156e097806b2c4e076c479842d11e11136128801503ba092c129844303061134afd82c902ee01ac2e385bd0b9615542ad81eb03f23a722adc55b0e3e038403580252ca21274a3382cb0ae211a42e28e9f0ed63a722e2c06f00d617146cc8eb28b8b139403583ef1cb2395c2a58fa68ae301ac74a83ef1c9d156e03587130dca367c26b8996889b01acafd8d9b1b7d0b2622682c9011a038c068806b0ab612d46d18dbf0a51156e16480e301a201ac29188d71b7e23642168d9e889b0b24044808d010e038c068806b1b1e390c7298571207a14a41c7c5cb0e3d0b2604480870116038406f806b004600942268e431c920e3c16483ad034d1136044808d01a201ac00c8e112a5612d4747425384a2092c03582530887092c0ee801502ee09440c1806b089a36946c881eb0df224bc882961125ce0b4c1ee82f7088601040dc852b81e2506a226c06b05021134225c28102ee038c06885250a5244142e385bd0b961554345844a889b36a42348d9e8897038406f80d100d6008c1fb871f06760eb417d83a5034e589c48488f70a96199477d428181c6038406886f9288224bc29486790672171c372929c8497077400a817704a2038c068801908d60a04125844d052a379c87493e308963992226c24b0502094423581dd002a05dc037844d21b61f1486b444d84960a04128847108d6077400a817701c60384068844d0a56379c88386f9288224bc29485c707ed14ae7f98f7f1fa61304732444d8496077400a817704a2060c295844d01de3cea226c17708e200ec08980611e7643c42269603219d14ae125825108d6077400a817721d1092e14081dd01c60344125844b8b8e14a2125c28104a211c4235818303ba005407180d1049614a40f580f50076044c0708027003216b42de85cb0a56112c220849d1cd2156c3fb945d1f0e51447b7455b81ea03840688783252e1e9c3ad822326e60f7419e8f712c063d22225c1eb0226112c3c187a70442088c0dc83dd28823d9a295c5ad03d603d407080d100320a542258783252e1e9c3ad822104464dcc0d883dd01660cf470483012259112e3fb945d2059092e0f580f505020944238846b030600ec0ee811300de57ec2de85cb0aaa092c22587f7052a45c2225c5ad01ea034403780190f061e9c11081b1016a02cc26484c522e6380418092e6849707742de85ad03d6060c089825100de092c7a8917103724bf43fb424b83ba16f42d681eb0306044c128806f00c2009c00c8441093a12bc225852b2c0639a46db8db51eaa3d647a384e5081a152c3fb89fd0f021e2437a88230e7e206445a8489049a092c464855b0dce22aa295c1131eb645fc728947d0fed112e043808d1ea90a06128847108de11ac0c181dd002a05dc037852b05021eb43fc85c5089645f437c8e612c45112e07a846b08de14ac48b891b0df2225c22588d4912f4dcc44b444b88d611bc295803b02261d543bf88b91fa6112c26684bb1cca4704899808d2a4d246e07a847108de11ac01d811300c24854754914f00ee091c3aa87571fa61dfc25d88b9244a112c046873e922f11ac237852b08e2034448b9215270a471c17b8e8c922f11ac237852b0df2580c46ace6123651716235846f08e2171446a8f8b2c063e7a46ac1b901ea00ec0308019004a051c3c08763278e027a2e2c0f508e211bc01d811300de018446a85c522fa11348a748d581ea11bc0378f571e960a9c9b987550efe4c143fb88b928ba3e742278f852bde1c8c7d048979cc244ca226c08708991fe6235846f0a5611c401d811300e201bc030903321be446c3fc8f43010e03bcb0190d3089b091c2269373089653ca3fccfd3099a3994876444d848e0a9c04380ef26e61d543bf93052a4e052422680c705311eb60c18251002a0774140847108de11ac01d8177022601c40378061004e00643d6903321be446c1f9960308823d0c86984b7010e03bc9b982472a9a44523d6c25108e211bc0ee818302261eb41f987f90fee59123fcc0270032110424e80f5007601bc3c092970ec61d6c72880771eae3e7c15396031e951eb60ee801504a211ac2378471242a171637c8556850316b4235846f08e205dc1bb9611007603440378027003243b48e391b322ae03d40f584452c0617d489982a726e6091c7d48757036206e43d68f6b27020a02295cff31c3d0ede29f86d683bb060c128812f03ba11bc1db852b2b7648a2295c183025e01b4035852b02f916ee0dc81b31e6914ae0c1812f076e56ec2e285ad04a20774089852b03f213ac2a587f70ff21e22295c25108de03848e443b784a2005444b83b70a9616ea1dbc25103ba11ac711818308de0054097806d00d615ac0be95fb0a56484c46a83b71cc2471246ac3f523890ede0138019076e110244bc0e301a214a412881dd08de11ac909806f22f6) (q (ReplayFast.packedGroup 6 0x1b8448cc087011624fa487c6e1010e022c48786890d0e274448c8936927f490c16e490f921e1b84043808b139a1a2c49f8a1f12330b743819242921f2914487868b13a2523c2f0888f10f224cc48c4a458116021c13f82df12cf1f3c95e87d50dc20d4c3608708921f250ca4785e1111e21e4499890e92a30d241b6493384f6559a488c70329410b6e4b38d93112a1f5448882db0d6524466c9888d113a244434894d485b7364c447887912220b6c49986890d1625844a885e10cba36442fc42db965a25bc48880870116291416d92b104ee19bc4b04d93965a25bc04695a3291e1acc4b0866f0d124ac452289329b2310cc4aa4b2d9222259c596888f116e55bc3748958965b0234043808b291e1a144b086b70d1255bc5968932948b24440468087011629144b782dd0f9e1f2c45b88812ade1adc3424b2d916a1f3416e4a5987861c9a526c3c90e4d29161bc870d010e022c4a582dd148a1f44400958f07bd2916488808d010e022c3478a4512660b743e588810d06259a522c68912c2259ca47865d111a22743534a35805e007414647718ee20004007947294330e6c1d083a525710a6ea4d92ca800b001414d4a138d5a541437a49fd8daa0dc24f9d2f500f127be02793388e7b001439e49eb849e574a4cbc7310e5124be02c8142924747b48ff867d2325248621995088b7716ec7a290a491b7196c46d491b8bd618f248bc64f0cce2cb247fc105067923de1cf82e3255523ce6018ce9026e2a5a478c8db1a26199c59548db8cd219945b248d9886610c459048d79aaa10cc69948c98256577a455c0fb28dd0a2e171860d04ae0a2a3e2c0f309c61eba3d6c5f30069170e205849f091112de31795e8889b0974959444b825615e496f43f387e6112c526827b14b1112e13a827714c50fce5198a4504fe28d214ac23307561ccc1ff42818d961b441308251863e0a920c1c2e700ae02ca030c0212535006631295ec802b0054030825100da0064235908108de42443e29068803301b40358e82802b01b40358061002a09441408019030605dc73a418381c60344294846f00da05dc8274019850201b4030801504a2060c455803b08d611bc238829500320fcc22595fb0899112e14a806d0e321c3c2c3963b08961304464444b893a01bc036844b20ba424c7919045096e580c0438e51022a42343d6905687e700642e183f3098e112a2e1c0e301a214a4235829508de01b422584cd0b85006607180d1004e00642918441089523562c781e4915701ac030806d1b26365c140801504a257ec740846d2c7e145437c8a19112f4d2437a45c39cca419a140c061002a09440c188970502170a14ac06d1fe6374a140c4710b7a17340368295115607bc84b828120d522ae03688aa852b11c42e6806d052a22ae828828120950a56238846b00da22ac14a88c9a1060a04831429580da0a5479282811e3d22ae07a803b0b5a39a424e96508b87225c2de85cd00da01ac030801504a2060c6ca8e751d0a170c45582f111aa232472048d589d601b403580d100320a54a958e111cf6127425a8e73081239fc08a81b30aba122497f8190919301b40358061112e094400a88ab0b9a16f474285c31cea171c2d68183008203c40dc88c905a6518a464c06b00c201b46ca801501c2034473e8e7691571c6c7bf8dca912f018444b801504a2112cb2b8ff300da01ac87d8e651ced225e12880610896595c7f9806d002a11bc238844da1261be47309066889701b476e846b08de41fa164c1c50169094e2988540849720fc43585b683bb0104734406183ba060c00a825100d6009c00c81770496094c7f982c90896018404b844d0e321c3cb2b8edb088258ec2c7962711fd1eb63b0840d2a4d11360c1825103ba005412582c904a6112c03080970a0a009c00c844121f61352030c251030600540ee824b04a60b24225846d1fe601bc03580611c8e3acc1f986f91cc23ab2030c01503ba092c12981770f5a094c013801903ba1134220818304a2005412582c90896141487d965709aa155423684df1fe6044c03580610a96225c455808d01123bbc74785bf1c221c7a455c0f903d6137c0898e6e912f09440c1811303ba005412582530592112c26f846d089a1554030854d08460c64128846d0ff227ac35394b111391fe6a8386ee80c303e40f585ad00c2236c4fe81490f0659243d382230f831d3437a47ada1f63fcc0358e4507e63994748444d8306094400a81dd0496094c164844b0a2a27cc2a59644889705dc0358027003211342258e9907de156e24e8440889711347f981771fa61274225855a8ed753ec2db455b80d60fbc748444d80d6113414a855b1c9517162de94548ab73fcc225444d9fe605dc089806f00d63bb47588e991caa139420681eb07e63b0c22681490f12206422c86211dc23bd2226c06b0a963bccb2283f31fe616fc87d8df50e3d0b261298027003211041298ff3002a12dc25c8e6503ba092c00a817700d63a4412984bb093a1f04125806b0592392a221c57703510b260f5824b030601ac02080f11cd2145476142538496077400a81830886094c1648177089a594424e84b500d60fbc725444d80d63a421c7c52905e3171c1c742c984a2077412582530592110c00a8177030601ac178844d09ca103475e806b1d220124089806f00d601840f58ebb1d5a) (ReplayFast.packedGroup 6 0x45f62088494a2f71b941a785ef0dad45e62c98a29246d45de11b8400a1030ef4840517584ea0d4a8b9c6410c7e45c6280929aa2df1b943439254a2af191c3535155830e1592865c349074e432a8a6c09705b9452634389e0a28f0ec47a94847908e0d5a899c34907a60e6a897c34907a60e62896c659222b09fc846d08d2a8144463829032a20f2224882c7fd07c9440e34786a6a1f704dc48150f1883e1842865c399089a432a876c72f0e49439632c86651a21438e3748fd29cf339e435a86c12af9437602980b29d3b3a7437a50db87621d32868c6e10f361e8495e87090d820d52866c5330abd432e1bd8950a19309fc13d8ae0a18f09fc13d8ae6a16f48dc6b450af889a0e62855c39f07360c9c1654e798db639e2853c6db2931429628685b08de31b6c3784e799fa622a435d8e78a12309d45ad508d8d763b62845c349079e0e62844c6e3210b0d2436b4e839d060b2a840c37712a11d363a686eea0ff48dc69f507d86920e82839c5331a7d41ae91b8c14a0bb56c4abf887ca0af14bc6af4ad784fe09ec56b504f8b1e4b72826c6df1111411e94795b0a08b10cc2188cde9d0717bc74150278fc2409a821c433201d40f62188540a07301742225035830e0acc1cf50338a62403a817c433296d40b695e90278d760d4a812c27f1f55368e365863c9b2f152c78c4a278e32365c51384fd1b45407e15994daa0370f5c39450198a5e211a50ac6190c2610f450a50178a0a1daa808d57b06b1400e1d38587091e06846ca857d0da21b54955839b0c2e0c9c25d82cb03c2400c01295a8a01f1b7caa14fed874e06847f65003814e08c40f04fff889a2542770d2bd10823b841ab4ffd84220f927f9c65f2b65393e392868f0cfd248602a80ba895710cc36f88cb1152393c418887909560b544904d958b120e9c6ca4ff1883a57524eac9d50e113fb62be86cd0e3d3fae1d1834925513fa609b8ee29fcf086c9c84ee3ab5e3b8a7f1c55722cd3f7e27884949fbb09ec5a34fdb8fbe1f8442287090d7e15127eac3d30e51394672885449fa71b84a4c4fc3a972151a7e0c52f12053ef61a494e69f77105c27c84949f571c0c2f08fa9a51e17ea7d3c7030bc257024dcc13713713e7e96492d69f3b13c42944f99893613c426c4f958062126a7c4c6591f0f196c68c4e8d87523a327c2c6db0dba31027bfc21b0a2a16da7bec72f0e513dbe00a89c0931700544c549bd802a26f27b5d2e70c313d6e18e82d09eb300bc01882d101d2126a779c0e501ce3bca514c85314513d5e0c394a69ea708441f04f518dc61cd438f4f4ba6ca4b2a7a4c22501d53d1e20f849a9e8b0f4c3964f438e661c927a0d2cd28193cd63838f318dc25522791c5451e43211443e4efb89fa0ca47794d9b9b361abc35886852b7e15926cdc8c51cda4b146cd426584ca095c3094ef58d1e563a779c2d10066126a14dc6e70536568a777c64f2b693ba633286ee9dcb081409181a89dc74b2c729c8b50fb220fc7294ee18d8e150a423c8470a853b7691b92c725ad3b6e08585289db358dc37a4ec38786556a760c8b70de93af632c88969d7722d437a4eb5911222a445a92bd20321bba759c5df0c92554a4f0c66f13c13ac6a5c85449d5722743524ea98df23a4a751c3d106dd3a8695e83589d3b599445a4e99826e2b0a74bd4dd07c928262978a089d2b00841464e8f86660c32746c6e329a13a26a5392cd267d3a1622786269d07095c30b4e81826e4b5a73fc431255d092e09b821b04964b5a73ec0e10069282609b86e9141139ee21e82850c2d39e695e83549cef1b6c36f8c209ceb10f426c4e7384f619749484e6f80ca5382736c703292d39ae00a894c9cd30c7419e4e67826e151c4238358933b00544ce4e618dba393a72fc21b0375397628a94be9cb3097419282d09caf04740a14e5583fa090a727c7031c9d394e2a18e518d8e0d5250ec7071439393e2f094969c971b7c09b94c29c931ba4a4c4be38e0e1c0c5f14e4788622532722c0f727cd390e2c695c892831b6c4a04e4181e2518a3e1c1f30f85077607881dc9c471c4caab481381ee204a116c1030459387e03395229c3b07e494c4e1b86264dea3a4c0f70e9128663698a189c2b07d4aee4e1181e65022707c10d2a1d3826190951a9c070104a3d4e01874e52aa6fac0f32869234627288d0919b0c5446648c78072231a6ccc5891b310a2e02e828a8b8713742e14de98412110a0c1c0ff0305379e0208e509bbb163cb234dd58c92534a6e9c10127c5051e0328146914703bc4514dcb87464aa2526c7331499232610488c8850318b414046fb8e5e1bea6dfc04b2ba136de10485d89b6b1cbc3934da5864a4922513c497092a00cc20e8a27059d368e38687249b3b189439e4d9b8d8615926ccc1a10afd365e38d87191b2b06842be86d5073d364e044808b294d364627f80ea965b140c19480ea942313fc9f949bf8a2216c249bd48d13cd20b63708707115d0b6e41682da921f09fc16f482d926e243c4f389bf011a021c287842d095220b442092af13f527364a18689143d24ee11d95ac926f243c49b86e10e1a023404589cd291e1a0c342868f0d861c9449d85910e0622bc929882f140e52942cf8a1092771c3439285910e061a244579253105e24eca52859f1279291633786fd06be18fa4e6c70313031b844c049378e06))))) (q (q (q (ReplayFast.packedGroup 6 0x406c6cc8fed07aa009451392bb27d603aaa40d5bf247d45fe381917e8f5b17c43d653dd83420e6a4c8d591116512ae2c8899086a34f741a884ab1c931b6c1d38c0b1aee52047248d66a90335dc36d83d3226644bc0c382b31c92526435b86b92902356a9eec4ab21960d446a98351219636243818d810dbe0e9c4658859181635e489993dd1ad152be9a9851aa957061c1599481a6f6231442c88810ac24094340540b84fe49ea952c8070ec1472636e9554a04b164444bc68f0e5912ae95484ab074e225c812913303424a9486486dd290240b681688a8a04b12ac44b86dd18762f1661287031c91225e36e90cb1b0a2f3c61e8b610cba4092255c6dd0956302c44b927b04fe2eb65e28ebc912f12ac60586dd21960d4490a8af9112d12aea058c0b0dba432c8dd83a70956232c42c90cb06a20e9c1e99133232e42bc0c3816523920a2419b827f226912ae8dd86dd16f230b461a8c4526f6164c255884510b2560ca858c1325ae08440c3858f1759502e865940b181652864e094978dba3af2a05c6dd074e34fc6ab87032266061c0d0940b1a8d520636e9498a06b40d491f547da5fe1f5a9ecd17701d53366219843119b121d69ec887489571c0c25550af869242bc4a854118e061b74a088fa6a8f721fc43b8805113a0f7c9a4d3490d4d473e1d3802f239d51e63978729281216aaa37c69d0ce521e643c8dd4a8c7061c0ef44ab890a12aa3b5c5110ed5504624086dd0e121f54170809705b222bc43d95090cfa108ca08909ea8971b7444454378bc21a02823c703208d2f163828703178950d613f9425ac3e55d2453c8a70d5950763569367a6ce0f7aa0dd25d11120ec444e91031b6935de38287031aed504e32d865d15b1504628284d0a81b22bc2f09550a817493c9ae54098e5e36d49f8c5030e514fae2d3848f0afd4fa627d85aaa7cf13f47f8849aa7c756fc33f430780e20c1a9eec18726b94f5624284a6a7a71444a5f53c7886649f29e1c6dd20494efe2c985b2a71b42ac1cf802f27194e8620d8464a71b00cc29f95309f571b747d5538b9e4218029c0c43320b94dee38188ca9427145450953678e9e20029b2c0e70a4529162f58a44a6b31a3c2c890eca6a3140c2d5534da13e49749a4c68f076236d299cc4fb092d4c3e3338a12a5ff4b142b048a590de22921a8d0cb06a14bd62c892f387623df296ec42d201d4b6628886a8a59b0d7c1cc52998c2e4826211900e92c705dc4b150cb87a6432a433c867113545ee019917aa3670dec37e507f878646ca741c5b110d620fcac9435186a2302e0d083a722652eb609781de96af10b4957435196ae39dc1a88c35242a3924611435196ae2eb46108351182630f473b8531188a48249294bad86a22d5c73b8bad242a41fc7418c0aa0d716442d84c0b98161214465885920d5393e2c88e4ea0ff3a0c60f4bada42a39246124b5786a22d5c5d686e123762f1c45787d1074e44bc15982d91a3709d45ac4bada53246ec37088cb10b2353c6ab8d23090a41fa5abcd1b175a1b841d383d3225e0acc49487d50fc22d5c38188c51152526444088b70d6e1ae435d86f50d02403c1a986470d1e108c13487270e1a18625abcbc505b209d45ab4bad8dc2270445787d1175a0e9c89782b305b209d459f4d1b86a2346c94cc6e11d0546562f586149d071c141d386e52266061c465911110b2108ca8585911d0646526a0c5910e5134f625086a89a37346c6a087050dc20e9c899912f030e0acc465885926ba4a6469e4d1b9a821c1437088cb10b20e9c899818726ba346a6a0c3a7226644bc0c382b31a814b1e2c8855e8a1b10b42868541094e20bc42152c1a49e542a959c531247d4aae00f803308814aa6a6d844d21014a9638287031ae535064e08d1d1a82353494cc4851b354a3e37285eb0dad49ee49487e106a61b0435d9498a3570acc04b82dea0071b041a94e758cee18426a2c43b0c2d30ce8888c3293831c143818d448e43163c34380ad1ce915c62c78687004202b421e8f9886a345bc2c78687074e15c40d089c10e420e6c1ce86d50da60d440498581235602b421e95cf03c5270634390031b3115c62c786870ae210ec21e90e3138249ea871c08f012a033c06e954a938326f473580150e06268c87189c0a4fb14bc807527ba2f64762937d22b223e16bc917517b805e14fc8bd5249869e0e62163c02504ce0b1c0755229812200ac85545718d0e15c4893858f0d0e3e64914808f015a45ec8ec5229874e1b4436a853f0c2e06749554571806600842f68570a44b144428a8bf894534d742c98a28a443125c90fc4fb09fa43b290bc5e30d221a0290ac7050e0630ca904c5931859481e332866715d948163328c06a4071b6c44b520187360e74049834ea3ef0244049839ca3b30e9c1a78035239f06748554fff87a6465c1cc815d1ffd47265e3935d17790d3e1a783510069471e048808f03c547162f78266a3830c5c14b51b3873a024c8d947db8dc21f6a8dfc3c307fd46ee38287031af946e63828703198d24a645f89289f333e6426b51b7863a0b2a8d9c73307864b041ce91af86521c9a8d5c1a1074e45bc24887212a5e39f4960519786920f4c8578374a32b0d247a283d323270e6495c86d6a30b04f497982209d071b547a283d307320ca4741517f918a4b1491f4e838daa1ca41cc870d1d05) (ReplayFast.packedGroup 6 0x2782b2dc2a1050d550632392b09f531b74aa086b70d6a3ea2b2cc4fb0925595e11583c707f509f613e933eacab0174a8454c9896a5322979d2f307c1503636e940caca71574854565185860d42988c1fd0122042c98841d783fa069a0eac1d703a9592e3458336ac9300ec08a81b301ea0644aab8078a7430d749d0564789ca10342285645822a07a40c85641820e16f477555f986ee57e2968c51125a1206e41f881aa03340643f14d41876235022a8c4df261914d608985350aa158fe2768247003158ee36d8fcaac6f06249ae563386860e12999c0f5043e4ccc03c562fa2c2589e2a59168ac4b01bc03683f8ac471c1c1a187448ea31d44377561f80e201bc03686410da60dd24d7c015135d586e31d94109c3707cc70d56138e6646fa8e7c0b1239d30ce2c48c32a7d7161c9f5493b8e7224ea73dc68b1cf5380e0788e02abbb1cbc4f250cb8b12432aaa6c6892a993e163708f84a6331cd41bd95dca62f0c6c98b530d80ca4c32269c0652ced1346269871909a100663129319003151ce0f59504917311d401f80789027204c23792971172004c0019472ac0f3a5c3f14fc38dbe3f0a7dcc6dd1f71580e199833101d556ee39885852b7557f602d944ea0ff0f0c200833320fd27964f28724abf71a7c39355ed8a6606242b0546da8da1caaaefc1370fc557762aa9278abab016c22055d38b4a175aae8c42d0dd24abc42288bd1dd1573e96d92bfa57e1f8aae6c727065246bc1ce812903515726247857aab830ff4adfc3232a2d56f61e683cb01d54d0639883cb0e4e0c8c9a055bb8b3e175a8dfc3a3237d56d610d85b2ab670c34185833105a13a3e0528e8eab53015c02d81daab27023c04a84d6ab23024404a8580ab1f139c2ae9642aaff053c1b8557d814e1352ab3c0fb016d556e30c86130bda110273ec0db1cf9555e3c68756aaa30eac11d9476aa9b17bc141861284cb0994168554b83fa4b7aaa4c19f027e078a764d15d054e3b229bbc035033a48023a6d3770e99287615b8a1caa870adc16c552fab7a1a0213cc279267d537613a94dcaa5709d4583439f8122024c1cf55278e220792a84c0952a11548e107839aa197067c865536581a64d9297dc0e525f538460228e10aa37081c96f5509882200d2a83c00b104154160898148a9f70c9c16854b1a9622de2a7cc67d057d39de3708e76a9e70db40b283748f270cac152418f822a063c3c98e1aa9bb0f7ca6e933ea0af41cc82b8d46a9d7066c2be54e7a92e1b5aa70c03b00f153561a18f3ea9a309d415754c784ea4cfaa61c371024e1b5aa58cbe5056e3112a55c46d08f23b32a50c5570309525e1a5834d00693bae27a85229d0f3a1c2a58eeaa8230cb4152540b8d7215029e3c19b044a077a9c6c16f03b54dee0588fc8a6871b541b652ff8dc2287295dd1532bfa3ae23b8c0690ee14ae62c68f50a453047c09086d69e9308c47a451d9a2a60aac75c4e838dbe3a0a8e7c58f28cd46ae2c4857aa32f0dec1b651478a1e52fa8a2c0a503c144fe11480eb014a390a865c53d0af942aeb32889ca08714542888cd687830efc1e04fff8a7612527a3c3230e4d3a1637489a29c8f12cc38f4c33834216025f9cd33090a35ea5d6d129228a19f489f4a278cb63022163c5e10cfd02b61a48a27015a528436e8bad17e61b74a0581991866259421982c718212fce3819496945b1ba437840ad869202b24b6c59f1bb1254e3488e848d1b0d442ffc73904760e9c1de934287af4bfc46242df8e6a1554a634199874e0f5c0cc839a838b10cc0e242c786a21cc41d392290b1a465c89783d31ffe1c9c19490af1fda05942ed40ad85be02b416390730e0a1b741d385ff0bc244cc89783d3295517fe6ab90431a690b7e0568a27058e46ec6a38d5f278e34b2163c3a706a216343468f50838b10c466b40ad815a0b1c86581c5176644442188ba2838b1c1436e88c5258a22bc3e8887b20e6289c1a88731239e0e9c914827f05be061c0cc85610aca164424087290e4a0f5434785ff0e2607147b78fec838b1634ad681c509a917fe0cc858d29861b5c2ee85ff084652c4a088a2c85bf289c1a88731074e48a41cd90ab073e4aec9c683d507ae009415994f90e263fb416f85a3012e1c9427e9286858f02b451386dd06a20e9c86591bb1afa351c5e38d5f26f622bc13f852f108a1f442a18235025e44bc8d59476815b289c1a88731239e0e9c91480ad047641fc1e18ec3080206641cc87270b46113418e92b9059600940198257058e3fb429f849b014e53543899286815b538438283510e620e9c91486dd0b1a02b46108c4512da41cc5fb937b108a216444491110a861ff4211812f12a6061c0cc948d0ac212042c894b107aa1ca24a9c3a70736451c0ef40ad874e0d4439886e32452473c513938d298653541ea83b10dae1c1405689531c8e4442056c199074e0d443718a2724521b74a7380ad24ba2fd4a688bf2815b0d440cc8fed074e17cc8ec80ad29d6168c1148f4711aa016ca5854eb8e621c94ad6869d045141ce2989072a9cf105420f94b0a9c3289c6119215182e14bc807843117fd53568c98726a9a3192434891c8a987066439883a70a7e009c20a841d296246be1ea91af073152c6398858d1fda13440e280a72b5a168c0754fed8a3e14740754a2786a21cc41d392290b1a06842cf839b2156)) (q (ReplayFast.packedGroup 6 0x11c42a584eb0ee20c4c7848f072ec70b8c19c5761aa1a38fcbb18f1109da5d82bb1d50d1c7e5d842748f13082e039c94d5761823602240f38746aa1b38fc05f831506363c1c7868f090416081c77e8eff1b2e3c0c01e82ad26f9365e1e8950c8533097478382551e0600ac01297610c760a646cb8f10aec300ccaf48f110a961c8c78c575d922a5d74bafd71f1e195d7618d8f091e3a043427b9396800b11c4155862100095d6e9858f1703d605dc7805759820a0c7c9dcd3b91e1553be12a94eeaeaf54dcb9b8f02aeab0da436b8415024e14faba9c4dd0816122aba8c00b26155d3e3518f14ac3b11dc232c465081e3c3a006c00b001a5872ba6c29d25f25762ba5d74b1df90a6606b80d301aa033c14c92739c7e5d0478442998c763c443188f1b01da00f423882ad00f61d54784810d1e2a0a6426f84e31e2218ec78e429982123c040868f1501da1dfc407861b01160a6478888b1002649cc06383131e1a0dac9858efca4e7018c93988211dfa07b4ba5c36b1e190a660868f15007a18cc78d84792e56186c3aa930505323c1431d86331e3a5d263518f1a8533092418882a705315d1e26e84df2e8b3c4ca628f10ae870d84785574180d60414075573f9e0e5cf61718336ae77022c1899322a73f0c44784939f1e0d5ce620b925eae6f0a9c78583631e0953b620a94ecae6b5c9478552f7a5ee088ab99d7131df95cc60af8f16ae5f0fa4785572da536035c9384d97a512365ab95c0f700f55ca671f972782ea3c5ab92c3631df95c8e1b18f0aad5f13ecb57572182a20dbab8fc35f1e155c7678b971b82f23c2a6cec46f1b3959fe257967eae334a347895717aa7a3c1ab8acf0b02ca3c5ab89c1611e155c466f19632ae1f0eb405281e4ae1b5c3476f846f24255c36233846b1de1320e3818c829f6f2d8c7db5053a0a60b5478f570b996e2a2c09b8bf6a9d71624a7553e38a664f8a641c7050e0e320a815d70b2056128c78a570b894a127c78957098a025c22925c6e524955c26b0d863b00661192b83c11326195c160298142ad77016c0a1544383e24a5c3c287a90292510c0c851d9aa7a54dc185512380ae5aea763c01308a10aa6154914322d60a9c76b42a99d8e0aac1548ea69d8f44941568eae9d5b47648d34ea58252069a58ccec71d5a448c7524aeb95d62b5c58c4ead9d8e0ab41548eacae070dec1b95701893a0fba9fcd3f90ec90a3e2228033051d5bfe00f96fd80661112b7dc21b25b55bde36d925c926316acad5491592625bdc3338914adf31c0c37956f78cca24c2b7ac5110b6d5bce04a809301220e741d0871d0daa16027d9c1370fb516ee2dd8fb2ade316349e556ef8b2256aa9f1c48527c6157ab76d2d70dbe52e27ecc2d51fb155e60c4917e9f4f1b747d352598d16496284cc02d08c93f16369863c9263597c4984fb1aaf23ec279bcf37213206dc7e2512385560ab489156eb8b225ba62998560926324c433489c2adcf1c1cb72c21b220d0e7e1a4839ea547024c048834925453ce60db8f38adc7024c04883d320f95b860da8220adbf024c04896daadbb024c04883a507395b6e1d1839c942b1a1c50a56d98d0e1842b6bc70311115a9633096a4a7b30eb49ec5361872e1b5a1a3c703214d04c61a3813106a9228e9b088a2adab15dc941540795ee30dc13b8b76a1930174a038444a12343248488bc8ada71b141a956d18dca1b8c33c53d9ac064f629d2d3a52c8d5a1e25a81012d0d5b3e0f781dcad9b203c40456cb898a4312b64c5df2aa55b1e084830cad8b03dc45c56c38dc65b066778c092d7f04dc54e56bd959204dc6a756bb8dca4ebab5cc343056e0e22b5bd5ab2a462932b5ac2031d8557061e194091efa36d41d187332b82584ab59c70724b95ac613b9574ad5f10742b9849aad5b48a401a56abaa620b2ab54cef507bd5a9e36b83650c8902ee02980baad4b09ec84656a38e0a22a2309c6890c2529163978a451b695a8628786acab7f1a3c52655238a0656fa8adc2092a45254e32889529d8f3b1c8ad82a7226d5a7e019802b004a007c1d39248ad3b43b4a108db4a30b044c0f59184ad2716142c681a8abd71c6438e8308aacf102c24595eb08712e0e025956696d72e0c5b5827b15a921d629885e1086617e42428874a5874abc29792c29e5b14ccab24b63ad262d8c796569b8d0e1862b4cc11d024215f2b49c1b91e593ca60dc81b31e5136762768d9cacc30b542519660a7e34fc4350509d86520b427e8d1a722560aa48a94fc78e6656f43944dd78ba2042c2ea4db38cb2411a6d8cdb31bae06e46d84db3836e06cc6d94f3d9e7a3c127dfd25f004249c27d9cf171f7e06d47e84f3d9f6606d47e34f2d9e7a06cc7964b63836e4272324cb632d262d943248b66ad2f2d9457f827f15cd5a5613a827718812d8e33386590c9e2d8ab49c65d0ca6361ab48c03d00f15a3e13082a4ad1b0eac0f0568b89f615dcaf156898ab206a295ad53125695a1e2788524ad0b10342728452ad0700e403c568181a6039c292567f89e245f2b3ec209034d59ee04580891e5559e60da8043014159de027828d050e59d63448610ace7041c2948dbf0a4213c426b566f8e6a176ab35c5eb0cde184ab33c105269d0a0614095370c2d1a6e277869aacc716142cf857cacc3597c5d4866715b50a3e02e828eacbf0decaa0565d8e1a) (q (ReplayFast.packedGroup 6 0x30e78283111e0e0c3c01782d106323c7427e8f130a023c4420685031e32008c1888f071e120c5c78680c501860444018801d00520dfc1a7839507163bfc70a878f11ee3c0c1238741007a134a936c3191e3a003c27b939e86c307ec1b08f0c9d8f5cc47804e6f806611826d7c1f903f65d2a6d5c3190a961894ba64d97864603ac19e85032b55004e0fb875900ca054cb9d8f070eaa203c005801310420c5c7828f092eb238fca9e861b0c7622c478849f383ee01940a988cf13e61d543ac880f0efe4c2c00580130fe63c74b848f1109be22c4b9d861b2e2d27ce0a98dad11723c3c20a807908de11e47888f1b0c661182467c1f700ca054c0008007000600f49858f030f121e0ca9b88190c3622c4788863b1e3a1fce271831b26451e1e78681f71dfa07b43b6c15d1e010b8e18e82e287730c8c99d4299853207ec0f78f0d1e025cbca15429988de054c2768069062a022c9d988210eee4a5c3aa881905320ee43128f052a6e3c0c01e807b2eae3bf42a5875d9d8e1fda1dcc08b062a13b414c806902a61dd49778777103211bc3a184571dfa5d5c4668f04853301a40a98777103220843aa846f0c364e1c458425d862a53e20fec61b03fa3c1418f833d06720ea48ec86890ce20de478541fd8c36189478e850302930c8c3504061862e01b477e81f72c220f741dc87f326de1e0cba893b2801f018400781491e2a1d7478880e708ea0a62007c1491e2a003c26e8f130eba4a34788400f801e018671f875d00c23c42007c1491e2a054c00780890002002c77f8205040e3bf478689f328b9003e0fe8f0102923c540a988cf001e3c140f38dab1b5e1e1c78d82ab04ba1db478c83170b5e01fc3ad87a924ba088a51bc83b0a351e1e3ae8f110f0e3c743178f0b263a3c5a3c3c1491e2a054c3ae8f11001e3c1403381e701ce0c64991875911720a620fec1491e2a054c0078f0503ce07fc0fe82010f0e3bf20a9c0f701f2054a467c61b0eba3c4407384628f2301e400384528ebb003c782875d1dfa082c786831703ce081477f808902923c540ff8f0101f2019c3c88e3f08de137c991931f1e2e233c39e8453054e0aac2048f031e163c6c9fd8f0e919f1d7477e800f1e0a082c106861b0c423c6c7be86768f231d74b99477188ce507a3aec1491e2a137c0078f0503ce1d7478080f90ee2152c78c820f04121e1e7868eff29ee0c5c737477182923c543ae8f0109be03e440984d28ebb052478a84df001e3c14b9381fd0406080471f8eff1e323c3407b854b119d05260a484d3ae3a38fa0a4c1491e1a3c2ca288f088293003c782831701ce034c0728dad09a6052478080f5052e3c247858f0328ae586478b82f9071d134e0078f05062e079c072878708063c24a2083dd07710b8e171945688ab4dd478b4299a7e63c3a12fd53105a109760078f0503ce08341078efd2cda3c320a9d7291e0105260ff81fd26e23bf2007d7232e3a003a06fc6330549003e77e81491e02080478681fd1dfe003c06f84551e3a4c1c3c38403262d037e78082011e1a07f477f800f01ce039406f80d91b5636bc12f825d1e0e0e841c08f49146e36340e041499c7e003c07a81531e3a115412a8f03007a01dc3aa877f02921d74a78414983ce081c14c94f70291054e71f80f503ce541c0a98001000600f49868f03062a1dc47848d971e0d054e00780f503ce054c03b800b2a71054e031800f03ce03d49be87911dfe0c6c1038f0c80c3039c069806124e1003eb8e81e701ca38fc007952d2a7a3c0ca868f072e6e3c7404583151e123bf4785961b06be51042698f151e025d1c07b81fd29ee4c32007d26d1e3638fc30d86310c663c7478884ed001e3bf40ff8f0101ea51d478780df01b236b4150973706d2054ca768f02801f49b478d86311e3a18cc78884ed1c7e003c78c820f0406579ab0dcf0b1e120fd41f495e789a63c02007cf110a963c7430d81e702961e2440c845708b201d40078013261a54ee18d975ea4db034c0728f0b1e120d8c1af8efd0eba49b4780445581ca0a94318961b1e223c5c78d81511dfa11542a58f19041e080c780971b0eb9115607281511dfa3c6c152861b03ce052c3c4929710321d6cb8d8e3f08e201f40038454aa1b3c0c15694f1a9e23c6aa83c4ed09d25c647885317a62e3c2222bc54b08ad4e8670d8f0689a71d7478d8e3f01ea3c340738dad1e1653c478e84d31e2218cc9d054f181ce039431886a089a7079c18d84ed09a6152c78c82091dfe53dc737c0892619134e2698e6f011649860078f0708b2186ca9e47718eba3c6c71f80f501ca0954af3952d1e22186c3188f1d09da51d4a788f0e8ebb38fc07a8f0d03ce037c06c8dad0eba3c747849507055a3c0c78582552a6e5d941ae861b0c6e3c4436b84710ee23c641048eff29ee4c1ca9d8789252e3c3c40c875b29da01e429e80071162114c78a84e524c1541e3ae8f1d1c7e03d40f395071e0600f49be80771dfe1d54104877f1e32052c2a597091e21541e3ae8f1d1c7e03d478697651e2211c43b8807f1e321d54104877f26e34c1c77f475d9e1238fc07a97611dfe082478c84ef2a1a3c340f380df01b2018c6d6875d055a3c0c78582550ee254dc1ae8f110c721b5c09594ed1e1e4dc4a9d95070ea91d7678680f503ce1d742019316aecb039431d952c8ee303d40f380d301ca) (ReplayFast.packedGroup 6 0xc74783931b260a1d543da929702a63c5405e930b000601f423b845d1e1d030e23894e4818307bca924023821a0ee2006ce3f001a3c240388f1109ca3c4c06080cb00de3c1478580e101a2136c6d682971e060ce421282f91cca49a42588526801b00340078f0906464eb2006c0010056006c0168095122a3c4c78d84e51e2218bc949400180621db4788812d1dfe000426d84eb09ca134c78c400180023c140068f190eda3c440078f170046054c0ca8f151e1203a42de8323063a16ac78e8f070c4a27acb38821880471db478881251dfa3c5c0008f05001a3c640968eff0222008c01480c303d607dc7808f0d2e4e17043918e3f04a23c747898625081a100c9d58f151162205494b975b1e15100e2e080d501d24a0c1e5819f1ca9030e0928efd01860444986800d1e3204b477f8031011a3c4c27d840289a73c4c201c57709350b3616689ea8003000418f8f08843304b477f876d1e2215642bb88d11e2500060008e3f2eb23c22000c1251dfa08640068f19032a030c08880010e8e07dcbaf425189f65b52000c76d1e2211bc0068f19025a3bfc018800f011a0004789807909f615dc249875f0b56127441d85ad0a3508660068f19032a04b477f81251dfa030c08880230052003c78a93ab09ea3c0407581eb020e38fc78b85bd0b5615dc789808d0e8d06560118029001e03b40a980eb09ea3c52006c00d1e0a065419581251dfa07e43b68f110a9604b477f80c3022208640a6808b1e0e0e5472c4219805e094430d82a4832b3c343b68f110222049477e87f70f1220643c1800d1e0a07e42a58065018606540a6973b24c106560968eff025636b4784831f2d1e186c128400d9e121db478881951e3a189410c81251dfa07e42a580c302220944006814c84331db478881251dfa044418e8f0704321fda0cacf09024a3bf40fc876d1e22152c061811106461f1c0a6812d1dfe00c4017808b011a3c1c78984fd05a2069424d412d9e1204b478e81251dfa07c4044876d1e22030c08880230052003c19187c7032a03ac08685511e2906560968f1d024a3bf40f880890eda3c4403280c309b613f428184f70eee3c4c78c8f15103210342a584d308a104b67848e1d01d21db4788812d1e0a049477e81f10222003c18e83211e0e3c3412783811b5623342018f191e2e1ec40a9878d1e2a17140ca44038eda100c7884e1d8eda3c44276812d1e0a18940928efd03e202240618111261a09463b68f11024a3bf408880230052003c076815301d63c5427a84f11e323874789412d805e04b41288f08a4db13d42de85aa825b5c7c092812d02a63c54784831f2e3a51041a6836f1c7e0fd407a8f00825b04b478d86310eda3c4478e840389da049477e808903e20444061930c825b3c340c3876d1e2204940118029001e191c096832d0806136c26f834f01d5100e092876d030e191c096832d0f8e3bf40f8808900ca030c3ba84031c360eec783837f1cb104b67e2863d0da204b2763c4f31e29218e06b929a8edb1db427f8f19024a3bf426d81f909e63c540a98111018613e4789808d26191db6018929a858304449854219a5f227aa092c219024a3c741918f08824b49cc10c81231dfe02240938125018636b4784831d063e3c1c78282c10f621db430d931b2e2638fc1558f1b10c64a5478848639e0a019c276876f01ea3b1a3b6c2c104323c2418f8f0500ce048c77f92730112030c936876f2e263c2c71f80f50ed90b060918eff04323c241908f0d063a3c1c1c0831f1e0a093c93980e90186044401893270f1a0b040ca867d10c549ce10c80e902463bfc011802903d207cc7808f0d1c123c22722d4511e15086610c97431e19218e2ac849b1e25209e00782ab24e508660918eff024a08649b783b1005e39149d04635893612542c3857c843308643e381231dfe07ccb918f0500ce02240938125018636b49d9882709be13747888f130c6a5312413c031024a049c10c81231dfe07cc04480c32e463c1403387c7276600a4011800f104e3c6478a93ad1e11209e6d684eb1e2218d4af447c7804600a400780ed02a603ac27b8f148433048c77f81f3076204940888023005200bc0078f1d0f8e03b40a980eb1e2a13cc27a84f11e223c64789855d1e2e086441388d11c8a3c1a10cc1531e2a13d478c84f11e261574060878510c606442cb821902be3c02936c4ed09d25d123e3cf1d02463bfc0f983b12e463c140338089024a030c0888031005e3914783824f07021f1c160867d1e2649b49d98785032a1564945872ca4db00c427184ed1e2a497c78847c78112030c08887c7264e1e143b7819509da13a42ac8f11254e3c4a722c2d12bc20b2a70ac6390dad0d3e78a810d1e11030e061834f2a763c72269c46f09a50e2e70e8efc869f030c187802f069e0b4478383132ebd0d3e014830f0046030c018801d005e36b41a7838b054a23de31b86d687170c3c017812b071518a6af0844d07410e2e1e995f520f9030e05f830f022200c400e80230052003c7828319062e0c4478e8f0d1e123c1c9368f1501863824ba08f011c7e4c1c1bf834f072a0e2c77f88f71e061c8c350803d054e3c642d786290a7a126c78993732aae3852314c61b019602fc6d686d70c6a18a47888f1b08de520c7228f13093a571298bd3f31e214c1e782830f06223c1c062c02f05a1)))) (q (q (ReplayFast.packedGroup 6 0xd84aeb8efc819b3c1c04a892b019a3c4a092cf070116054cb8e8e3f00c60c8c1908f1d1e1a1e1c3f940cd8c5e3c7433e892c80fb1ee478440259e12003c0028f1b003213cc03e8f05004a01c49cd8f07049e086478e807b066e0b4c4f587b1264e0974b8c407d863e18ccadc4025803213cc10c8f1d001e01c49cd8f07025a383c24e807b019a12cc2618f131e1e13a433e840b09160e2c412401980f636b47888299004a086478e80190a4a04b403e8195093a13b4b8e8e3f063a3c1c06684b309863c4c787867d08d6122c9ce845280fb10342048f1307e23c3a030c525025a14a4345929c80330c1c01282991e225c7471f80611e260fc4787846b1e220a6401280611e260fc4787840904323c74276807b2e3a38fc031845300324c7c722807d067a3c34780831d01ea12da03ec02505325c7471f8dad054e0cdc78182f905ea17242944061804a0a64b8e8e3f00c203d422a8f00803313b400c963f049e3c0c1718f0680c3023401282191e3a0c6478884ed2e3a38fc0318e45067a0cdc785831d05a61e1c78387750cfa093c9ca402585323c4403d800f1e2a009478981251e0e024c9cd93971e0a01840368efd2e3a38fc03e8749062e07f203ec1eb03ee01f2092cf1100f65c7471f8f15004a3c4c9c4881725de04944f58f04824b04941598f1100f65c7471f8f15004a3c4c9c4881110460a640028f1b001e10949cb94db1e3a024418a867d11a23bfc3a4818b130904960128f131e223c540928307a69e3c12092c07b2e3a38fc9c48811264e093c188874927523c2c78e878704ba0c849b640259e223c5426f971d1c7e054c14c8063001e02549cb8f05004a0184783833d27523c2c1908f1d1e1a1e1c1834061801e58449cd40258532003c04a93971e0a3c4426f815300f65c7471f8063024a3c7419180eb004a0fd478382d10786018478643f589be5c7471f815300c63c2c1f48f0d0f0e5cec1c5c7b313d5049626f971d1c7e054c0318319024a0a9c7818f0b07ea0fa47808f0d03da1ee47838307ae761ecc466429981d24ee20fed72f1e190496b8e8e3f02a63672070d71d0a4e38fa066cdad07ee3c2a03ec9f31e1901ee03d8f050c3601f49d48f1d0c4a3c44a6280cd1e2a383c93384f3066e04b4a3340cd80fa39a40028f1b00fa4ea478e807b1e0a1894788861b298a3c4cb8e8e3f1e0e03349718f0e819b19f428284e9007e11d481595670bea19ca03ec61b000a3c6c03e942f06720c846da867680fb0014198861b1e3619dc03e8f1103fa5cbc7be407d8c3601ec782807d1e2a003ca6280e109fe03342808f1c819b3c6478984dd011a054c1ee971d1c7e018c18c972f1e1a07ec06640e180e24264075407d8c36003c10c8f1d0c4a3c442799099118101ee30d80051e360c7ca9b953d00f63c54a20833907520c2c344867280f7186c0028f1b2a7a3c1c007807b1e3a0c7cadc80e11e225c7471f829903fa3c6203dc31f2b7203740378d96800b5c7471f8915000a186c1c5807d1e0a1714a9b8dab1e0600f40708f110c3a11c478e807b09fa140c3aa8f131e32203cb238f0b0a965c92070c31f2e3a38fc06f8ec680fb001448a800f0c3e188478e8f1106460c1a002d71d1c7e00140378f050556249c785800500fa03849b4407d8c8e587a002c9152e3a38fc000800f1b5a001403e82ab055a3c147818f0b272e09541af84db06ba0494a768f0f08ae51d4788445789fe1cb203ec0051e3a2454323971d1c7e003c23284571e0a190c72a939b01d63c1c03e832101164c6c78687b3260a1d5403f971d1c7e11dc7878a112a0e387c78c445788ca001478e89150c8e003c9cb84db0e7a3c447e284571e2a13c427a975d1e263c64b8e8e3f011a11c46d781250e85115eb8e8e3f08e224540008dad02a6115c781825529da3c3c2a8803f10321d7cb95473d863e24540078e1c88cb2454b8e8e3f001e119478285c5063e54dc7818dab08ae3c4446080df1e29115eb8e8e3f08e200f426d948300f63c4c3aa84fb101e3c6422b973488cb001478e89152e3a38fc00783191caa4e6c0758f0700fa4c6c982875508ca3c44276873c88cb5c7471f961d2e3a38fc03d803f08c9395618c89152e3a38fc00780e909b636ac39e8f111c3b2304ba7473d88e21cf26d5d71d024a38fa002c915001e0c8c00280ea87175c7471f82ab055a3c14a9b8f02800b003c48a80231e2a5c7471f84fd1e261404788938910321d7c40b92ef0a063c6426d847902a6001478280792e3a38fc0008dad000600fc01e8f0f1e060954a76836907150016b8e80051c7d27ce1f58f008f8f3c2478187b9863a5d8a3dac33905a609723b6c63329c6118a2a8c4df08ce4f9206fc5510a023c74ba48e6f01bd15462a8800f2b711d1e00784ff1e120c7c2a895b88b8b003c9cb8551821a3c54293cf0b06c60d7c1ae8efd13e63c32269c363030912de78381ed2e75086610c8f08884b0cb431895b88807042c27b93748773103c25b421989ee36b408683230a4a04b40cacf0b021a51041fb868b067104b6292858b0a51049607a8f0101873c5c0bb8f0a80fb38fc07a8f011e12054c78a80ed01d20c8c18f831d1e3a3c14783861f05564c6c3dc881900fa3c44061840d08123c4c78784af1e2e03462e6852280fb38fc07a8f012e623bf4784831f1e0a0aac1918f1d0c3e) (q (ReplayFast.packedGroup 6 0x4ac460f86470dbe301c255c8890a2a21acaac84ab0b61372e36a8ec30aea372a71fc7a70f06051a615ca4d0d1e30ac3748afd0cce1fe270fc733074641fa1fec73307f9387636d88889c1f095c84e4ddb903215422e4c3ab0b91099e15082669baf0de4ae0454f8a9e4c64622415386f2054a4c8c9910ddd37562c593ca9b2f06241eb454f8a9e167c6cb4daf825e518a2a7c7310a9d36b69028c449b3b4c3c57e48b38d162372424c6e52c51153e6ce854f0b16307c6088555180e3114ae88c2a903b2d5c2168843103a48ca2a7cd9d0a9e1554622454f985636b428285d71b3a1ba428286ed02ea057c6039205183e143c774852f182222d4459883f109239fc9578c3f084611d423386e50d0e133c26c854f27964a349ef92e71d0d36b6392868f185648ec45d874f240a1a926cec72912d225946ce8dd70baa17443928dab89ee004a6cec585183e485436f8d9d0ba636ac62285050e4a1a3c90295589b57307c36f8f7d0762497416f8bf49b3b307c36f8585242a084411f8bf50e1220146ce92f3188936762c28d97a42a307c36f88a9116e48ec6154b4b8a5e30aa59bc3d90e4d04b6096921c965719bcb154a1d826e151a0ddc137037527ce2c38687092210ec26b414b89ee14a203bc0ef007201dc3aa877f03f2152c0a541d7869204a40eb49eb813a490c17049858dba1b7c674492d8be60b42495c08b266d249e02d8444923f4044a69490fa022375246cc27b202224ca468c36f06e20cacb4748cfa5b653349df48cd890a520433f48c18dbe240a45cc1b32b050ff61fe8728914f1b7c383939125ea560a413c3c307fa3b0a40bc3b10e59204e10d88a68f9309ec3e3c6e1115e1c2443d87e12da617ea3dccfe121aa3d3482c914b229e12841f7474988e61d223dbc4df10251ed60f582208f671c0c72e47b18b461a7439243fd8e660ffc1fe95230e4d1d0e0d381ad041215ea39ec73d0e862cda3c3d05320bd1dd620d929a8e9312942fb8cda8e8f00bc01992ab142a11123a1d5350e7a10b4595473d91b254d2321c0fd01711896a0592ca8bfb1ce4adb45c986ee551a2e2c4e72a01149e0f0805303bd12de02c805503c5036606780d90485126e15b921688cb22a435e85f888bf1b8428a865b297d115e08e81a888ab014c05a44258836118220fc1a12c2e5484b4644178b4253aa172c27b05ca0d621fbd0cf1d220a9c86b43f5808a03c40da94ff03210fc61ca88c8871714443524361ad264f2a1abc41f09310d3e370925c863305441a48ea2860f10cc2fc42f9875a077a172d57b0bf90a5e14b829885c70ec49b386a685af136426a841109350b362268374853b247c1cc42998d6a480a14bc6670dd22d2a145cbcf0a222ea212ec09509f65452007c00f1ee10946386871b07f9091e10493e884330d24a7a41fd8daa0dba0cac6e11439054e39c83ab1bb504b6b8684751dcd04963458524804b01bc01240e1868609fcb5c82b7121e06dc1ab40df85ae4d7c1a940cb8d12185a064c52f08661502061c7050dbe4b0203ec68b26f501ee369836c80270cbca8c401187561002007d18b05aa44da006c70f2a4d002e07c943c800b015ca84400381fe0b9ca8840019e120004782975f000a043478a80011e0a002cb8a8efd2e3a38fc00180cb018e03b418d88cf1e3a01dc3aa80132c99000678597151dfa5c7471f80c3000a03b40068f03007a000c18b8f0d1e120fa41888f0700160004007833705ca4df477f83952a3a57c496f400d80060c5c7868f0907d20c44b9f400b80065c7471f807b1e0a0c5c18882a71e123c347838f031e160fa4b9e40038006002c78880c92e2a3bf400280ed01ae0354067971d1c7e0034782807d09c6137478e8f13082e1edc41394031e350036002834f00163c44b8e8e3f09c2138c78c8f1d0c761d1a005d71d09be13b42758f151e3a003478c400380063c14b8f801080073c2400197151dfa0014076971d1c7e042478081eb0f6d000eb8a8efd000a03b406b80d5019e5c7471f8063104e0a9c7848f1b1e0604340848f151e0207ac00588210eaa037c001930c80175c5477e800502123c040f5800a81bf001407680d72e3a38fc45c80791e1e11bc98b4011802201ec78240cd8b82094203dc07b00fb0d3c002407b81c23c22012c25529d90046b8a8efd1e1a07dc00280ed01ae5c7471f80632cda0a5c1558f031e363c240868f1500162084991930d0eaa1ecc0018011117201e414e8f0f08de186c22f8f10801700140868f152e2a3bf4076971d1c7e022c0058f0726160a2c94b8f0f0eb622e200cc5bd24e90016b8e8e3f1e12001478d8019004a3c5403d8f05063e18cc06f407b804a3c54784801900e2003c066807b09c6137478e8f1306460254075407b824a01f4783831101165c7471f80251e2a054c784807b00c60b32092cf0b1e12508c3c340cd80fa3c1c12783112e3a38fc78580251e2a054c784801900c603a426d84ff09f2140478c8f131e3a03341b081f91df9033604587750f921ed203ed71d1c7e01f415387c680fb009478a81531e120064038807b001e3c2c066939b00fa136c27f84f90a023c0c78c8f131e3a091c04695ef06324bbc0969308819b3c2c0128f1502a63c2400c807100f6001478d971d1c7e018c0078f0701160c4498d87b325de049406680eb09b613fc3ba8f19025b) (ReplayFast.packedGroup 6 0x460a82ec1eb03ee4402799c087011a3cca7cbd20f094a3e5a10cc219053a4b7a752c5af1d4914ae86191dd21fa3e040f8852aa093199c8d3452b808a06d42954ffb874a0e6270dc80b0871028e26e84a10a364d4c0514a839f4648c4905903b244e03cc18d8a828fe3102403484ed26411e360f98e1b07021fc43c681929f5f29ec2d54f719cb20c22792c7312bf52a9e36b853d8a7a2a9a6d5c2350b1a0be2553c53b00692a26027828d0bd659da543d08321263c948248faf212e39c48474a858dd255c2541c0411ee129f6a3f8ffa94f71cc4393491b954e1bcc54f488784aa246c146486985a627ba427d44101d2145a40fc5110d521a3c87686278b2226fa2e8c731132e17546d585d08aa724bcb5d861688fb0dec53f8a7d0a5e29e423e8a870aa64ac4323866f150a41745444553884610c42168a7a88fb0dec98c8a8314fe29f453c844f0a5e1454328847d110e21a4375859121da1a3c31385e3151111f6375852f103e2114427886f25ae154c089847c94f72a148a48a7a88fb1bac958864714f2145422785b708fa4d6c2a943118996431215fc24f06220afa828c5bd0a4140ae370813713a90a7614e83a09b4b3694148836c9fb313f424a4ec5a90a516a596c09316593a9626e80f901824f8273ac20707263a9272fc0d301ce14a26c6ceef2936485a484c1ef03f2414244dc06b009a5ab2400c27f2aed1fee7ec80008b3b16142ce857e8f671c9ca9187288cf719ec0ed474583b607942c4951a8cf757c40d74517821a14a222fd34705610c066c68e5e85eb02c43458f9884f30eb48e48aa715761c743888a9d04f21bac56882f50f62117c56785eb0601117e5588909121a10c48888ac50b3e265c392832f07b63fb4075823d0bad0c061d68a6915762ac429783a514ee1c1c807902b2aed0bd61d68a9d14d21b845648a4b0cd21ecc5694279875a2aec558852f074a29dc3839209075a29a437083a514ee1c1c1a18abb156214bc13c8a9d1592117c56785170aae4724553871d0e2e1c4438d80cb06020bd426c84d720b24a34a388ec484f30eb455d8ab1153a4724553852f14d20e9453b83430e0e1b84484890d0e3609e433d83b1132e16442d285a30e8a2b44ac6844f2c022b3c96185dd084639d23a2c7112bf63fb485280ea8cf70eb45588abb0a5e0e9453b87070cf6403c1d68a9d07522a2c5588a69074a29dc1a1842308622b3c2f580cb04d2501233dc3ad15622aec2978a69074a29dc1a187070dc21c6c568958d159e49f42118e750a2f17749264279875a2a741d48a8b156229a41d28a770686241c48587110e8a2b4c2f385e9149619a43fd87fd10021f643f2874f04f21f8c35386ad02661a54271867b0a2e4c04a5381f307051fee1ef83b10b3e1ca23a2c3ad15762ac454e83a9151614bc53483a514ee0d0c38386e10e8a1fec44d8a4b0cd20f9435682110a0a56ea8e4c3ad15622aec1d28a770e0e29a437088cb108a2d5c54e518b8b3e265a8bbc59124a5453e1ec95faa2971dd432250d78dd6563286ac65d0f912f76382870717b9433e36e9046a14b02a416bc71d0e360b5a84cc209035541fe28886ac9d6b1b6c75a5059a4c659ca081c10326294156b528b10a0a71b9c32a86eea08717ac065502b884609a4065501b84224e42787c189026e3c3a808c18928fa1f8a195c1fd065627f27f0c05d28013f6e95696ba9f8b03bcaae4f71894213743d74f4dac16558a0ddc13721a206ea798c70724053c7644c8c609e3741e482a85f720dd289e32c8a269e331b7c3708be89e2f1b4c4684f1586863c4e13d94249e2304dc7984af18dbe1b845784a63986e298c10d8bf09e1f4afc0dd4f0da68a143218bc31706264542785d5c50af53c2636786d504bd3c1e38290431c2d3c163a185809e0714542878d2887db07a41f64dab821636aa780c1e92c913bfe1d591769dfb03c4b3c4e8f87563a3a056c5f501593ba627296429dcf127cba944258d961092769c10d02951dc626f87709d8f0434a184ea3811e4e62748c0ef2d053a1e27894c89cdf06ccb224e6586ee595a603c58b180d1ec639887b09cbb021cb3d41af840a06ba72ac1012d9539161ea95cc8d931b7c3644d9b8e0a366a6d6c3a726ed36761a694c2988b0ea4ad94c3f8e06472261dc6e124f524a636d892898571b7c7ed418f83e6063a60fc589278d30462d4901a980f1ce4ae54bf5a51a117426a4b4b8db61b8461a42c981fa0b22123c577048d096602c825887db03c4b7043e787ce0fb438f412dae1a04b49064a67ac724782212c6d30849153e76993cd23dd14362868c451b3a153c5338c3a92cb2d2c2868c450a9e30ec60f86b50d7e48545f187510dde04bc45e886f12ca16dc533c515180d25964b28bf50a9e30ec108821b2c2e299a023c21b008d2d2e2868dac95fb1414356450d8e5e153c61d8afd182214446038afd1822307c286842d1696403a286c42d0a9e30ec4b28bf50d7e48545f1850d0a82120441f886b214a16dc2c8821b1b32299a57ecc1f1c8a30fc60384310a9e1b8c615896917c61b74457900f10f61b0c2fc866315f925a64b483509c8b301c615916f17c6153c61d896517ea145460f86df269930ae4b28bf50a9e30ec533821b180e145402349698d1649524b2c96512d230ac6228e451bae2f8a722cc2b188a1ccc2a78c3b06fa))) (q (ReplayFast.packedGroup 6 0x8dc8a246258dba3aca2e9d08128d116ee1d183c323ee209a2a7d5bd07f914ae33c864089d3344479f8b9c87e30c9c78443ef8a2a144462843ebaa7a25421c6cc2b06aa1b043638eb086d3113c8cf432591aa163c38d84d883af4244a03408181023ec20b6d47f21f1056e455874b0b164f02081d0e51f123622040cf37037206cc793400f801e031c081876d232a36fc15082a302da0414b33833924e20f74b1582d30752007402682ef0102058c0ba929b01ce13cc27c84ff02b60ef43a281a70a562a1a0adc3a907fe0dbc386834918890206169800f25361db431d810309e613e427f8081245e05fc937836b2456482c88f8fa3243240ec25281fb03b902060ad83eb04660dbc0eb9041150e0194040416d801e031c081876d232a05b40ba870105de47e20b6c2a1001e18e406381030eda4654192816f02da1c041778e18864b36fc00781030eda031c92f91a70c76465417791b3251a1c34388800d09a20c34192912b07e60da43a491a086d343d40dc9006864b3dec3518f82835b3e040dc90fc82db013444d80cf24e10206541922a80d71f54aa1400f82f205840b9816d06ee0dec0358dbf018e040c3b691952cce0bbc181800f1b7e4a3494d925f09fe1ee42e9926f21222dda035c06b0d9a0204226871d0e221c6c46e8e5881030ddc1af8081035a1132177c2ef0cb223c2177c8db11e2197459841ad8e1a36fc1b440818c761c9a035c06b06ba3852035d72d06be020400e801b1b7e05e40b9816d018e040c3b6919500d61c4c38b86cf0e2a0794192838d06160e6495381ad1f320bbc6d883f31bed0e366df8377089a1c5c3898369818e599c18643258e2a1b3c38b8369064a4a34782857b22b636421b4c399251a3c12177cdc71ba237340008dc92cc23712175c4e309de13a491141f7888a1104343966882070144938840f10c5031e027825524e2035406b952d018e1db49f98a88818f013c93880c701aa54b4318963d009e0954925927101aa54b406393cf0c622a24211826905d6040ca27835d06920d040fb82ef1812412457642ef85de31841b1c7072aed0bbe1a083530fbe1f8442288bf0c4907de5fd8cef1646199c76c410385d601ac0278255249649c406780d52a5a031c31b8107051a18c454481f70c1e0a1c16981031b7e10eca4b80351136539c55394d702560d8c0bc82ef0b7628e43338a9c86c705fc2ab93e7250d0bae175806b009e09549259271019e0354a9680c70c6e18c454481f7050e0b4c0818dbf02da0d740bc94ed0dae513c09594d70b760bbc334866514950bbe84a911f1f4651fc81d42eb84aa36fc0279271020e0354a9680c7050e18c4544806b2496033c31b81f702060bac17782d321f241d4a3f8f7a85df040c17790fd08da43da177c04f050e0b4c6df82ef08da41e4a3f8f8085df41c4a3f8f7685d7013c93880d52a5a031c318836305d605bc177900c85d7013c93880d52a5a031c31882eb23f10d8e0279271020e402c0b791ee85df11b480442eb88da478a0fbc369154e5d52063c2ef018e05b40b791e2818f0bbc6df80c71f2605e47bb40c786c60bbc17580c7009e49c406a952d110e18b407681032496021c1f78fcd2226044c271930d03e207dc0fc90a121fe0e3488743ef86c60bbc1758065009e36fc93880d52a5a221ca7780c701da07ac1f790292026138c252804510d21eba1f7c1eb010e044c1f7930d09c63e5a1b1c2ef05d6013c9388107020636fc7c8921d221605bc810886928fd0bbe175804f1b7e095493880d52a5a221ca77810702060d8c1f882ef02f2445c7cd9031050e0b4ca3f42ef809e49c406a952d110e36fc08394ef06c63dec027927101aa54b4443924b020603b4083862d018e53bc175836307e2021c1778fcf223a044c276930d03e207e482e90a3071a4462177c0870206013c938810701da36fc2a784ed10d20bba2a7c1eb261a044c80543f180e605b40b7854e86c70bac063804f24e20354a9682550c3603b49e781031b7e0d8a1c6d6a707e223241c6912e86c7013c1b1816f239a43bc7b691b503d6021c23387f086c70a342fa836300023cec7b38ddb028d0d8e26f808713de43a47fc81eb2e0d0bae027927101aa54b412a88870c36041c9e781031b7e0d8c175904b1e3e419c834816f051a3e9430681b920c63844a42855093df1294022846708121544b66843886c70bac843817920e10bae9e7836302c6468a063d3cf020636fc06389ef05a60bac832816323790bae8de90eb1ed205bc53e40c793de031c027927101aa54b412a88870c36041c0818dbf05a63dcc17582ef1d8a44840b7828d1fae183408991091bb64c2a762cdbf0206013c938810704aa0b4c17780d52a5a186c762816d02de47ea762c28d0c1a3b14a3f81471f1a376e6ed87889d8b000480e8ec50aa10bbe916911d1f4205bca3f903685d73dcc7ae82ef05d60b4c9e781031b7e3d941e98f709ecb0c6c7b290e7235a51fc0b78ff69ee70b4c06393cf1ee60c6c802836b02c646b2802c04f24e20354a968255110e4f3c0818dbf20d2412c78f816f051a3e9433780410372155c2d68e409ee74f3c836836323513d7616993cf020636fc7ae905f21060d8c0b191fa9ebb3dcc18a90e11eba4624a3f816f1fdd3dce8e68f7321e605bca3f9004a1074f3c836905fa79e0c6c18a905f06d6) (q (ReplayFast.packedGroup 6 0x3992467c4e905361cbc3718103130a16cc92c88cf136e1cbc3719259075226142d9853106fa23bcb778d9691df00544778912919f1b8c39792590b66315c535853121f62f62274c4e90f8f33a45fd85b321aa2c8a274c29b2cbe0a6c08189851336233c27489bd0b662e245f3827f0f8d26f62d9941a89d316cc601955506861a3c6da83b109d1233e371872f0b66496446789b797fe3c4454948cf8dc61cbc92c88cf130a26d429885b3115e365c3a78591220643b24dac6e324b226ce2d98a5f21aa28e2467cca111e62a5c98c8d0719ea086c467406b80d655d24cdc5b318b62f6486a8b0093170ec492e442b8d1e30fa14dc29b19d233bc5fd96a516450a6e4c2829b085633fa14dc2ef130a040c31288751a323eac823842318124f0c5d185b3181214c4481812f0536262c11a94d691371a2c058830a90eb2614163862585de16cc9018d1288573414163c5b31d790a6e1348c0904fe262c5d18ddd239e1d140868f9c80d701ac43f41038206337c66d8b210cba3eac13d8bf8838b04bc4814103930a0a6c0818ce5038a340c823865d164d040e14d8103130a189416384850b6623147d392c50d1e10ac87646a38a22339a163c485086614c41298843107a222c96282c726b2157a312c29b0b6633b482290328537040c14d898519d2344467f84850a6216cc46288af119645fc929932f11021d3c43781890b22568c54b8d0f136610d640f8d068537317c62d8c5318ae0a6c32e8b00853710cc242887526b25302081c10319c2336c32c889b0dd23352081c9850b66040c6728c53133e33b44cd8ce9053633ba215c591219a338a14dc659090a23146d98e611f4e4b14997842b086a0aec15c868f0d260a6c312917f0ac61b1c2c88817070918960c5818d26010a6e28994be8207261414d8625136a10cc0818d051b66340a081c985053618944da84330b66231445788a9110221ec41788b7136e040c24282c70d46129a4dbc4332b620c1c68c86b72ade2cba4dacd1119fe121429885b3118a45fc45788a91196494c9978881030e0624417884110de164454b89b31a0e558cb7a9495025e084404b81da936700544da873129d21ec44cb8383065e570c15b82292d0214940808e431739189662f8c5b18ae3184298865927010a6e14d84330c4a34546d98d16853733fc6888d131a1e121414d494da05e3aea49acb210b6643545fc491387920ff2478c5b324b918962d98624913716cc378464fa92615ea2d9c703122616cc49a8f7d0b3e342c2c894091b6a253467688f1194a226c4d986a10cde1bec958850d0c9e05dc0b89617153526ce38189130b663df42cf8d0b0b2236d467688f1194a226c194850d0c9e2a6c1d381a1073925363818d1119da23c465285b30e5e1b8c489889b126a3df42c8859f1a1614343278a9b12d2337c21f8521208a25324d7c587116526761d3960c929b1444710464f8d7e04dc4a645b38e0634646768913113626cc37285b30c3617ac67c864f0b22167c2ab899d0d7e1ad44e7499d933a26bc717499d8e061c14206968509ca54a2327c9130e0633b44d985b30bd6186c68c8cf9126a1ca44cb872d0e1a342c2ab868f1c6e1654327928d1c5626dc097899c936f17d435f8dcf247622d445d883f0e9e1504211804908121844229864710220e2c70d464f8e06226c6cc8a9b1fd214322d9c7031a3233b44788ca51226226c68a8eef0c9e22f43a8886f025e26dc2c8859f1a1656d42d98a9b0422585a4dbc7031a3234543278935132e155c33b8e3a93671c0c68c889b0d6a344408186ef0ea222d4097902f0a1a337c89681371742380454d49af8ae642124d3c3a72951268e10d96f4933b1c0c2868e791a31174600a859f2ae617444a9498bad7e33ba4bac23d2b75254e2cf94e8929b150c96995b492271c14489493587a6226a489c7031a0523c600a87031226226c1e187330b761c9c34788f10d6a1fe2489c01511361c0c2dd8b2f0cce23c61be8d1891d700541e196df1bad236e2cf95aa852b0f2414a489b8e0e1c0c62f4887802a36546ec82c50a790e0e394872507621a3c1c186c50d0121a6aa581e490c71a1c93f48278e0a49423f8c1091cd11ee608693968f5f178c4a9476d881210da3a8c6b50d7e1d423a6c73907564c923a4c9bf071619862c8868f1e8519567498ed50b5e3b4200ad5f90029114638286f080e33c842fc406f874e2712036c4df08a1009e32786e70e910056013837b002a01c40378f6f122639ac330827b136601b432386550bd619143478e850ff11956013837b1ede00544898e6b0cc219dc036c01504f626cc13a89350d1209a44c5806f00da184cb3486d3136e0dd432a86e721b519860138e6b06f63dbc00a89130e9a19844db9053116a1f6499f912712e9198600a9605136626f43308faa8e9b191c4c580271cd60dec7b780150e9a0d4c3f088bf1d0a1bba3a6c06f00da0d0435d874c8e931a443fc4745875a02c4380c68b061915ae1d68689257108e635386910d2a1fc205ec0bd00f1038e0f78220804f038c714812f004e3dbc7358ee31339038e036806f06e60ec4108898b004e3dbc00a82391345009e4c5806d00de27f4b129089002a1cbc1b983b10dc6038c013894d12ea244c98c89af0ad6268c4ce859320321644a6e89a711d624d48d59259092918ee34886a48c73) (ReplayFast.packedGroup 6 0xdc2553cffd29ad226e1d6889a95370cb43964a97a77a0c1210ac6d10daa452a0e2ca7d045203ac08094768193071410a88eb01912a3e1e187331d864d443934a8d847e0ddcb0940b981fe02e2544c3b1069d005600a8b2c950f0054553453d802a14f22ddc0150b75096600a82588f6700543d94a83802a57021fec01507f9097600a825c8e8f00543a34a7d802a570a3d6c0150f5929e600a9312800b00540024a5f802a53b2528c0152ca9008e00a8022802700540094a27802a4f6250ac01529cd224e00a8892936b0054b5b49b3802a3f1a4d8c0152d3926b600a924893370054b014999802a56f24c2c015262124d600a8dac922700547a44903802a54221e0c015078123ce00a8fec91e30054a4b48ed802a44fa467c0152401229e00a8a1491230054a8b4875802a3822425c015291508a600a8228903f0054a444801802a4eaa3e3c01525111bee00a94208c4b00549db40eb802a03aa01ac0150069138e0c38300886b4b4c9df42158f8e26142d98435042a10d42718ca1038a1cbc37180c90b6625a464b843317ce39cc5874435886a138c0e2872f0192261431289b30df6086c2d995830b223f5237dc5b3180243545944625886a22422e8c1870a330e9489944e984360f92271d319038910d60e286e301921cbc21a896909c626142d984e90e5e14642cec64723651466467887489d32fe486a8b2089c71b8c064872f12d226142d98d0719b6232c444886f113a207a21ac1c5130a16342d98889113a155427486fb0a0a191c356442ba036175a1f1c21b0ed507164c281c50c490b1e13f902a838b07142d982c71812435459842c78dd216cc7e98a270de107162d981c4847322cc05641c59d7a33ea081c59f2cc63ffc2bf40e1826e4062064c7c702060b1c06481c50472161c4db899b130a16cc1f192b10c8e10d445488c50e124af4420932f0faa138c2158a9119f203845fe442ba5ae1464286842b1499146609b93c31535138e5288b6f1d022e5a21ac23911210f8e1638379038908e600a82c7020603240e283ab04720de4ac28912847355cc2ce41c5886a26142d981c5042b232c4228a7917ce04dc96b8c9a838b0b1c40092b10c8e071421a80c9133612744c285b30ba22224465884b113a21141f184e3269a555445385190d1e086c2d782151b6a2a4447683b1255e2a6c79f82392c9d138e4c282c7019212744cd81c5086a200495886470ba20f8c4798a5087c716cc38487d511121ff44d689b117362a549a695550d1e138c6da83b119e60f8c29782170426240c28d81dd10660b7418a88208ba30b1c0e284351336261447885d111e62a422e8c985058e1cbc064899b038a10d444888f10b66232c42292d70ba2297c479c21b114d23c62d98c0119e62a5409b8fc0912326142d988f31f8233d2400c37b058d174609b89b4886b0b1c39780c9038a266c4c284350ba21b8c92c8b890b6620045f345d1838a0b1c4c2899b01921cbc3719259086a16cc2e8865d15da2004a0945d18b6622242a7c89d26925aca21ac5b31942341c9a68709119614143ea884519ea1cbc3719259173a4abc96b88a7084604bc10883251a22025c47841c5858e040c06485870aaa1742064c7c7086a03241638103130a16cc44885910b4e24d41be92b10c8e29f466a852f038a2a34481813717f1071600a89990e5e16cc2c483ab0466153c20280ff038a079253ec8cf19e614bc9c08d0a926b26142d98cdb2b12341a448d5ab019110d606488db02050e16a2c857e81930b1c08189850b660e142cf888910d62274448843502060e142cf8591130a16cc4548841111221ac49a80c9137e33ca1c2c2c7020626142d985f7111221ac44e83851123334c40f8ce690eb33648238d0a870b261408182c70bee16cc444889d10d60e1464b881f193d0e16081899b058e10d44c285f710ea33542d988af105e231499788a910823df41d88433201e151c29686c7070a061c2c1857d090216249c8889103662a5243ac5b3115221040648934886b0b1c08189850b66336c444889d10d610d42fbc555139d0b1e4cd8103130a16cc31282c70b0e21d467785f72b5616442cf8d0d19f6560c29782111206346453e8ba3056e56fca064a7d825e27bca6b96c293df1a2c94f45f799de16cc65389ef1a1a2224454870910d621043ea85f70b2233ecac185b12b6a4b5c95782110a0a2a740978423064a535c04b8d19174623c615b82dc8bef16cc6778d0d0e121f54454884114fa2e8c67d92af0bee1cb41d888f08bef16cc34795551a3217dcaa14a7d99f616cc67788a910824b5c957812f08465b04a6b8ddd0422405a535c0150162535c6ee91cf2622078a4f7c0150b3e329c4e185b311121ff44a9899707620cbc1ed8fed1ea656ea40bc68f102d273e2c285d0858f18944c285b3058e3af467749c5a01e1ae485342c78c4a261416389850b6633844548841019233ea4dec0150f623f1a4dbc68b1d19167600a85870b3e57747be8c07079a3f1c7f6921f0b3a24eca2c48cf886652dc435889d137e4d641c544e98aaa08d4b37432785a24274193872685370eb405891cf03c612048aa4103820626142d9829b0dc61cbc27488cf19ca314c6748bfb06fa0b7c67192b119ce14cc2c986471b2e2a3c92c8b95278633b2467c4e90536233c16f83c928f223be07280d30672)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c9a452c5150b6222943554fa191e64a1a7cec6911d613e6e7f884d69f330edc30b487990f222a27cbc01f01653e4eaee86a09f2335a496b8d529f1b12146cd4aa18a2a143c5504f8b8e0e1c0c64a4f898fea0a44393420184021ca27c1c5a929d50ede20a83b6870b13f41c24f2382fa480a783c5210e0a1c1c7838c7e860f10cc79183069ee7027449f4ddb9bb63b6a7b8cf9d09ad2536ac5853d0af9108636a84208cb319644a64f65a46a3d927b7c7050e0e3212640c7050e0e32027b6c1f921813da612f83029ce7023c04a80cf01ba39ca28bd3930a2d3be627a85248c43188472d4ef18062111259ac5150a1e2cd276fcedf1de211cc23a8ef89de33bc423b922a9ecb33842888d0c9c872664721462181020a9c71b461f9eca3aba30ec61d0c3e18848f4461da2c218748b64f67a3e647742528f809ecb458423791649dbf486490984791dbd3d768ac962122690a3e306828e9eb744947a782d522a13d4e8cf919d08d63ae22b7c56f0dad38569f98e149e93143c216809d1f153cf61b3817a9e7700ec01c80009e7303d41114f2989ea175270ace151e71299e5338f292c123b4279cced723e611bc8f344218da6108279bd4152a2643b2030c0610671040e2c281029e6719bcacb4f29ac62119c7654ea9a66a1ab274fc431271639fa2fcc6df115e21ec21885f90d86403a74dce9f1d523a6a424c58910913c9e4b185851776167c4a9838509fa12540818031034d2eee1e9918a92eb258c3d88b2d11e625d40754ba7833e00d25d0cba717622eec5ab8ba09e4b296c09b8bb09e431bbc45a88b710ee119278fc5852795151636185448537558c129812f05353c46049808f06153c2e6df8eae95fb108c57e4f05a13a0e443934eef9b7e51841864ec58d0e4b9cb4d47f18e8a1fc444d4ebd8cee47e275dc30b1eb60c32759cddd120601f25b6c70324052b5e56b8aeb04ee2db231dc5150c75337e05280ea94fb113c8f341a3aae629f2014c029034516862c285a087a30f4466f4dd78dc2588a443d58b110d08e62c782388c730ea431c474780561d1a3dbc0f50f6d229e2f688a6934f16244d349658e0625924b1c7311bad17b62f6896287e30224799439187220fc26cbc7071b2d3ac6381953288cb1b74232441f8b12107a749c11b288539160728e449d1b1c0ca064747803e1d1a005c1ef001526b68fb89ac8f5f1bac3d748178b22205a5bed2af16f93a160be92030ea2270273cc17d1907320c9014e1b8daa386cb314e3b9c76480a73ac8f30bad39ce29484d09cd71bbc45f880511761d3cb5486a69b871c1c3818b851b8629d404e8c669cd30f0c64b4e6584761634aa8811d2d190a6e211829a860b1c34388830494fb167c3d8873129d21a7c53e433f85ee0cfa0c2c23f0309390ea368400919f14bc6e7420b841a082c39441a3874a00c400e89ad119e0b0c0d180ea9c6f3cf47948f39213538be3838703161538a66a88fe91599388629895648b4308bc2d04d0b8b0a342a70dc59f1cea265a70ad4ab1da211c48f04e098dca1a1c6ea49c5938a37de35f8540970b1c1c3818b849a171b442cf8f0b12a531361d6884892c710ecb6c491787b65c8248ad2af15bd19961bb836c86df266c12083a90801049e093836e86bf015402c81e4847b244c0f242198752327a0bed20709a6245c6858647232a59a434385eb0c261b9448a92ab02fa0f241ec83db07a60b2c3328c4d0f6203ac11e822d06ca0864028944e845b17acaff840f22e508661af836b06ca57f40bd417d9a16191cb348687232a4aac38d87190e1a17ac30989152bf61c9c165869d225e199464f8337189a05f4931822d0bb605e48c0417d922a342c32396690e3617ac3098687232a4aac38695fb0596327c394912f0cca31342cf83370e4e1a7495687191bee03ac11e821912c6176c22e81012bfe07847ed817c92c7191cb3486870e361c642f58613232a4144087959d12c64602626c3370dda31326fbc6ed0b4a31362ab91889603325c5808726965f1c1c3818c4c96030cb41ba46198d0e186256cc53d0af51996332866715b22cbc15b8b008df70ffc2ea86fb0bb5245e332891689a709a461d417d89a605f22d0c5a10bad05460a883728c33245432386190876229a6edc0d701ce090a6ebc3db0b4a1ca26e7c13711813736239900e9b9356d46a092ce816f007405b4c8f8e0e323a6e3c1fd2d1d371629380b72d1936ce11383fe859b3faca6d8ee5059936c69d8836c9b5b05dc0af83709b2b0f6407543cf879e0f440754d91881e45c268ac4f30ee9344e0a088f09a2356ac2818a4c852b0ddc14a4013847a004a687c34d2afd342e37682ee944f140c5134cd38d3e1a740754c9f8792327a647c703191d211e2978137108d1a8e3518cd294d7163c5354d07875a33fe058858f03c133b639c823b00210a6e2c7829a99d354c41674cdf86920834104862906e9336e772837499b31b74aa941bd837a1592650c2b7286d327e1bb83fc992f4fc43934c5f8a22556262dc7110e4d314611b8227250600540d096da985751941ff4c03868650d25fccbf91806128424f8f74980747542528f7897f33dec8f584a323ad2f66a8d92df0b4a265a434c86903c52e7696f968c97370e9c1a483d303324f74a3c4afd95fa37725c4c12f154d2dbe3478726965b0f647924b2791e2) (ReplayFast.packedGroup 6 0x28b60408aa5156a309c7f48d388d7329cc0be8a2d0d7129ce55280810e0e29cc6bb46b982fa2a9404086db1ace1c0c46286f111021adc35c4a7382fa2a940408bbb14e51f061d887c094e729cc5f04aa595b605f43768adf15d2246e552870312352ba6b528a75026e2cca56fc50d0e061bcc6064adb95aa05f4b528aa908662d1c3818f2295ab05f471546b98d721b6c3988f27052e1214727925295531b6c79086b70d6a554a53aceb50d6a1b0477b4a6b8e62574a4a6c58912991bbe1318f048be70eb453542678be6099a2d0c7390b4119962818c508cb31c141eb436f819e0dba11ed1c7047911461e4866487eb07a41fa438b9a2255b44b188ec853305f414a808108a20a64542865906310a6614c96a508a22a145f18318853329343478451010229d454282990dde1bc445d87070e9e321c1c58c64950b0ea49518c9e94eb56ac2c88d11149a0f243998963231629d464086db0de21ae4374829718f6365c55a4a75a546536c1b780148cb31c1c32c4451810229d4526868f08a20e7c54296a5222a2b6c56a874f10592a1636d8fa903ae2a145748aa915dd2a167d486db174209dc35a8c5f16e111461e48a7523160b342288a85222a2b7c5bf8a2c950b29d41e4918b059a5a94228cbdd1f522a1457986e908a12a1613b8a8516e90b361e4918b05992e863788fa90e0e09dc5b5445188a22bd253aca4d073e29d2554c70718bd29d63478a750d6a3f0253ac081191e1bc21cfc3a3073e327a166c3c906920b32539ca731ca631c2504cfe91a3d0ba61de82e929b524a637a88bd10de5bd2424c377237d1b4635d889d0fb245d22fec3ab2c19020649485eb0bfa032c211817d01021b421b0c3ad1091020649485eb0bfa032c34492ad010205f43728349074a513c20a8eef00ae0c2c18682c328820cf406980d722660d84376929b0aae369c90145fd925217f42f58aa90c2e1c3438d817d174228249018c3b14ea2e125d0c349181627148d78b6da2f60b2a554c9290bfa17ac0be86e508464ab4368834918160eda4e2c3a7225d1b465548b6c8bfb05f449489c50bd6185c38685fd1f461b424e2c423125205f437686f50bfa22d47d1883f0aae271490187031bf22d1c286827517612b664818ad896db26fc9014aaf9c5e480a53ac2751c5d24a649486ed02fa19dc37685571c7529be950801494132f8c9014929925205f44b18731046a270414e8c829383254c8c595bb07b251aa051c0f30145268e79485da853b0d241e987271602325c0a7832905390fae1d283d307d644ba4c8c83f1bed24a6040817d132224a435a870313821bbc5578d21196a3c9c45e8d4d10de268a4dfc7070e0631d24c8c99102fa26fc50486e91ff2480c72987070e0629d24dfc3a507a644bc1618c970e6229bcb7c86f5117a21bc45d874f0a1a394c5638aa5137e0e2c2c8868f1e8929be5b68a6e94133cc45044aa98dea22d441f89c494df14347298ab8947714bc6eb4a0994de394c5ed499182fa264449486b50d821c0c377850d116a22ec77b87d90e9e3c948ba8b51147628245a34991810205f4793873112521ad473591b892531bc437486e718522adc7198d3a8da31bb42ab817d01021bd49018929116a22f43818df9100a20fc437850d174209d45af8b1d1b9229222fece8524061c1438192151d3227022b7c3ab06ee4e9a198c6d11e2d0c66526868f1f81094621292e30c2d020614a8080816f02dc5ce4145847616341d58dc48103020434483a91b8617ac065825106664314185945f06621b943768fdb25564ab416881451fd60ddc18c94a1035215bca26414586ee17f2040c2511b8602041e585eb0dda551419c89b5020a1b941bb8c9f29421c6c05cd2290aa502066e1825107960ce407689631a225514ba089b51e4e405c0d595ab0b2229341e480b902fa1bb41bb8c9f0e3659a47b586311fb60dcc0a2808115522642040c0811e5e396c8e08e369b8709443768dc30d120ea41988fff0cee0c2c8ec861304ca1b4c1de90131fd5370e1288fd3017205f437686771b86480a7e9c2510dda536c8db92ab0bde3f4a75ece59213a1912128cebd06ee0f2452683fb04a259a4318837302be468a133c34b04cd405e1a483bd29b63fac22690138ba60dd27ffc6771ed6015caad4ebd86ee1bb47ff855702fa3af2802c05f00692e7611d858d1cca2e727ffc3c9047e0ddc1fd456f869215bc7f545fd8e7217f47f591bf045e5a4a1fec3c907f93fe65f186f09ca704dcad78e530ddd38ce09b8eb49c572db42864da78b66369c715846f1c653f162d280ea9147228c7e24ff79b7e51841814fed8e3a0c326fbcdf71111336e66d95e09faf54f49664fd38cee1852764cec922713e663438f98953f51042bc807c93231b6c4c88fb715662ae49298a9e93231ba44c84fcf91262a1a7e6c68f1d193f1e07283db192d36561ed8d9499db16f447983d9132d0afe9749329057d0ba61748cec9e7f34c46bc84851b112b6e56d838b15c12c0e21d8ec48cb32c14584865916050cfe15b8f3f1dea3ac202ac055067d3ec6a98832687971ccc1e595fa95572c3432e8c9095533ec4554853315553f0636d9554919b178c0c488cc9f6314c42978ab29f573604567821b19993e9627e8952947728ec83f8a4296ff1c143838b7e85eb163c17a45f98cb617e27d1d57312ea)) (q (ReplayFast.packedGroup 6 0x33ee5ea8cfb18853c261d8918a871b1b7c1c64ed98fc229ca758c6e11885151642285449d131b844544d4584221daa678c29519e133ee5b3836299f316446bd8f2d1ad933de13a82d896cf09d45b34cf1988633c46498ad119eb1c1c1a18fb31aa933ce37087031d621b143ed4cf1a9b654f48404ce3895e10fa66ac0f527dd326e306843e952733945ff81371525315659e8c1304ea2ea215ac5772cb109c63b384e7011a03c470193b304e20ad49224bfd807203bc5fe4c1b8816128c5fec5c5254a02825cbc6dd18352c960459428960731c45bc435f96065a5a143c35f050d18a62b8862896072a44b4a90c716f12a465b2969517a126963768b03010122de36d902d2ae11b6636c89f68ddf0eac37287331acd1b461d38e0907a644cc8978c0b033a15c431482c506a118a634388931a8a24d22f6c709204e1bc21fecf410fc508561bc83fc804b00945fe40e5856e54bc3f14025964a33e40128cf70d221b842d986532aa900962d9802519ea2ff486a8b24804b03943478bfd004a191c592866f19f608545cb85ed113a227c44688b72ade1adc67c8681056618a462a83a5225d18a62f6889d17fa184e3708fca8bdb03943479157004908563fc86d10d4d00965fe85eb0dca039434e8025042a17b41a483d30eea4a3c320844d0c5244bc4e287111b6e3f522f6cb9719f231547d48b24842b17ac34486130c2209a41428a91042900965fe85eb0dca26942f696d91a7210f48b98a1503ee0094377812b04d2146410a4a918dca0d24a2747c1a4ba537c92246ef8bd617b4b6c843d22e6596c0fb421586c63152072cb2501ca293464d40e597fa1b842d980c90bd6291467d8fc1172e338c62a80e50dde1644b5787c1042a29ea3e0ccfb0b6633ccb738a91261e5624282807d19a91bbe0648a4519f616cc396821587625bda072c0c9148a33ec0be80e50f821cb2072c0c9148a33ec94780e517fa17ac6718c5506861a240be86e10b66164410a836514f633ccb738a911db25624134889b19a908565fe80c9148a17ac322863f0ee64a6c2078f1725cd03965fe80c90bd629146718c550d121b941598e590c8a18fc9468cf10eea4a6c10a83910dde3c24207872d0e1e03949738faf04d216040c38e8899e303242f58bfd07ba291467d8ce31cb2191434486e10b6603a474c84ff0f620b44392872d19e6095c38883b11fce0c3404080b11521338e06486e5074a0d247a291330dae16440c3857519e2030c6714fc1819217ac3728cf917fa0b4c7d48c5506923d1462d86d7089a1dcc10a4fa984ea550c9af94c698b744bc1e98c5a9f2b29140644f9388de3cea7b8c7b112c62cb40754f6d850a0a0c01a466b822619aa79dcf3b00f12fc67ef967f21e12e4607a807e95d701a404684e526452b5e56b8aeb17e209d45c84f318cde184a75dc05d00ae3aea797c08f012a1352767cecf1daa1574745451d8b3e1472794c52f25b9379633e86a88c8737943218db89e4b19a4b504f218e72396a78bc26906c53c16922955504d255aa72dc6e51cb5275637089d49de3129493585509d6b18bca89406181ce034c0728061288119b6238866c9d3f137424f88d281f7041c07d84d087270e4ca7a4e47900e170a3aec77f101e152c275875c9bef00fc03c96c501ea437a258c4b11c8d34563ba8d151bed3a66074938e9d2b3fc47ef4e85803a3bc2249cff1092539ae06a94269cb71a1c9204e4f864236d2721ced3136138eea0a95130e4938de086904e8ee7140c3b94e33a2c213ac8b44b7f8dba2dfa714c6e129a937e633786fc9bef13fc2eb4267858a099a6ebcf9321d937262c895889b8f1c1c2554bbb8f2650446da405f80be185a550c71d05fe519a453d54d006a0a144534a9595422a522f7c6890bde0a0c30b429d8e62258c5dd829c9b8b1a44aac4dc38dc6370a093c1270dad370e39792589b67345c6b68d5516ae34ca29ec5e31d610a86150853c9b5f04dcab192c92df50ff61d583fc8c77194431d4da7a5ca54b41968db49aef1b7c3708bfa964f013c0b18b269acf163c9e4405f80be224a69cc43b087a23c260dc6df0dc2306a690c90309a9347e3248671226d33b619b82ef0cf244da66ccad3026e355a641cd55026e2b4263dc137169131c65d9813714b90f161e292ea98cb16446cb4c5f84f63a7a628d00f0d863362613c3a907f9301e286827b180d303e7b88520981b18b41fc4c078a1a09fc5724be18dc6371c1b947fb8ff63fba5eec1892c652f6e386871b080924c66888930878f0eac1e38db297a717e4218807090cf0d241d291af07a6325a31dc8670c752e869468bf509ad01c635e86bf0b6640f432d807090cf219c3d74b7fa19e4a44b64850d04fe2f4a56bc5f515ad2dd6049808f06112dc66df9315020e1362599c96319d92bce367925895df006c01684452b2505461ed815095d30f4c4a84adf80a2111256dc5a72b912ad67ca92de944f1ccc1d583c3033246bc7618a270e4d2a965528f6d207d2a960f881f520ed26f655182588a3b55b411d8739075624ec60389bd0a3a390a551c0331d2929ce3f18daf2c6502de0a280b725bd298e12b8326945b02bc2224a09968e3fa45244929826e292235cc27b14910a6614c8081154a2a8c5048c0e85332a9414c80810d7205f44948a2d0dd21bc43818e28925305f461b8a631251) (q (ReplayFast.packedGroup 6 0x3d3c0da8cfa81fb21842ac81292152165c0d880fd21b206cc7f2811f2e0904a62cb81b110c2034c0948349034d165e2cb8cfa95a305bc8b3485d894a52bc7084597832645a40f78a8922ca16bc0768221032645a40f78a8922ca16bc27087a3088721742cb419396ce2a248b28cf10326457c5688eaf1bee1d5c3b184431c22324a221c4431e9e33c486c8d55215206cc7f28861023e2e9cb824d558326457c5b38a8919e22b447578df70eaa201c5d3886122ca034c09481a91bd23552221c19322be2d9c5448cf115a23abc6fb8755100e2e9c86c886122ca034c0da84432152458c09481a90ab2170a5d3c1b10326457c544916515a23abc6fa8c928327064c5d34d6d83da07ac8ae836720b5110e0dc844299073c04854419399e243640398a1122c2320c0c94d6782b2459a678c0cf01ae03546784d558ab2170c8b14d3389ba458a221c4431fc9345e22b90a8988728ac21c486195a2320c621916110c2035c06a80cf03264364678c89122a5064e7a78eaf00722a248b284df16ce03b46ff8cf10eca1e3c3d38825106e3a443aa876d22be064c28d83ed093a12845ead0a92d16458a0c9c0871512459426f806901da37ec2d692a10ab22f5425091630aee42a40da81e9043e064c41083b32d652f5607680d31bce02847748bd48edb3a443ab880b0eaa203c01c84a50ee2379cb76876c988737f406b877490c32a248b2916910c216bc67d4861a2d2310c8b08c8310c23d3a67dd0d919f304248a949ad82aa416a430cba710c22a248b284e116ce03b467888370a36127425084a522c6457c2088fd890c32a248b284e116ce03b48a981051d5e21848b184a10a3633c441b4861a2da454c082810900d226b48a9810921b207bc0828eaf151245942708b6701da035c34b8ef122be33c441b88610a36165c24e85592bc533c65b38ccf8eb23a424d6d0d9010e2a248b28b6700161d544d64c43992645a45d38a8922ca13845b380ed01ae333c3af883b1885333e5b38e9099273d3c641c0ff22a5310e28d84a518852f567f2844322c52d9e5b380d717aa310e9f9915e97e706e497e947297ab2a248b28475174f2b447574b679512187c568c10522a52ad63b781eb153f058c82d4a9b9512459406b849d094245f48b14a89821a454a221c1b1036a42a408e8442945717d406449f38eba056482d49ad9d223aba453c39522a11e4626f80f70a3620dc98f87590f2121a66e8871e8e431b8c39789688da31b946b346bfa7d6207a035c2770cba01aa2b8c25d100201f21ebc1e305663d5a1c4c7e30fae4cbc1a183ad11360acc1c49607030e084467f4397a55617ba132c283050a3f3a112c7451c1e56820cfc5e31f3906060c094d7075a33fc08e809107ae02c40cf889b2b420a141418f6d1d664d5c4f9944121164b7a0cfc18129ae0eb467f811d012202c4372819f1eda10ec4f991cf1fe20e5c77994f4833f0604a6b83ad19fe047404883d70e8a08942b88893019610ec01a82c5033d08963a2831d075a060467f83d70dca068454f825e833f4d5c96f418187ae02c42c783ad0d1208940c087211bba3f24797843b04ca078c3f882831eda06740cf86bf1eb203a49aa95a084cb1a240c08ddd0876163c797813f0da106066e18869046a09940c0858f0d124162132c2350b1e561c1eb80b1075a1a240b481e30fe23db44d6819d1db6213c07482652b4106064348a2b046a163cac380b1075a229c09f81e30246155c0c04a2b87ae08d42c7958710d21fc44d6c0b10b1e0eb43068f6d2a920bd2434c231044a02c42c783ad087627cc8e78a7909e221a416189c490d308d4018886902aa05a494183d915360dca368c3d71eda1fc235fcab513e62e9a33ec7390b910f5e2c786e513dd01be6788ccf0cfa324c0378ad107ae355435f8d830436310c2e881ba8d7f0f5c35f86890dca355436f867d19260e946ea8f1f1a6635ec38288c51b164b142e892b28d7f01bc6aa8d871886320c1c684311a2d0f5e5ea806f15a235546218c8307ae2d9c81543d78d7e1b04ab0406f8cfa324c1eb835100de361c3688d8b0846192486748d7876226b2368cc4300de361c36e83d71b0619f464988d71a661b442888d8b0e0656949988097090a35ec6aa89a7025e0e3246bd1cf0902362c0378d870cfa324c73082b313891b4603788d71b0d01be0378eb11b161c0c45488411b6501be037867d192628ac368406f99e2333c33e8c9307ae0d44621826915120acc7588d8b0e060d3c4448709118a0ec43fe87e111020f941ac8353042204bc362806f29ae2fcc3424a8999e2310c6c58703199e2a2433e8c93074e53621ebcc4319f233ec6bd87050dc219f464983a70e6235b429991331faa061c2c883d699f70ec433e806f192533e66788ccf0dc249743818d8a99eb1b8438388c527221c2499782111db119f633e8ad119ea310a33eccfb18860d0c3708cf1199e1c1c33e87090fb620145c4467d99e2333c6218707069e1c1c6c58d3318861b8446292c5076219f47848cf9132d19f66c58d3318861c1c6788ccf0dc23f2c44e8709100a360c2888faf1ffa19f27d7c3b10e4e3cb634786a88cfb310c1a187070fb604bc416882f19f61c3c00682f9012e061ca4a92ff0cfa0acc7964f418e1e1c341d680a52d8e5c3a796ccfb18861b841b18fcb04d2227444d92d91a65) (ReplayFast.packedGroup 6 0x1140298007081e5aec971811f03ed00fe022807e800f03f4090804502de3abc2d69161007e459430f84df01ee01548af811b093a1e4428d861b106e1d640038e912d223d3c89290dd099a162c30682ff1ea219d208dc05522be03dc02281210b5a03f486295d51e9e104474891630ebe128451b403fa2c20484022816f0b9a16f486c9169007e457c0ac855520b6152c2cb8fda807f04842e690d90b7a45a40b78eaf01ea4584235803f00f227cc3aa4055808a04842d6813f2d8a4dfc4694045824216b40d880451e9e07440e490d9215207a402a915f0236459407c82210f4e1d64b62850a823701548af80451e9e074486c81c9215207a40ec8121036216b407e8dfd15a23abc01f80f504421e9c3ac80792b36459c279852509920bc202ac0451e9e0764029812100aa37f48a991671ba60bc202ac0451e9e074486c81c9215207a40d881210b5a459407c82210f4e1eac3ac883b02362b44757861f2d22059c892805522a5046e07e811b28be3aba08dc0451e9e074486c81c9215207a409085ad0362459407c82210f5620ec3d3875903b2163407e807302362e44b489125270a3d440b3805528723ab20b3c49d097634cc28d411b80e6103c0228f4f03a243640e490a903d204842d681b122ca03e411087a903b2014c04781c308f245ac8b385bf2baa3f8408f8cff05d600d2022c1210b1a06c42d68097008a457c5688eaf02ce436408d916501c6070c30f870d081e2fd4aea40e381de3a44224875b22d21ea4071411b823642a40e5816721b22b4475780ef008a457c09081b10b5a03f46fe91670b7a0bc48b484c303de117421f822122c217d4304860f0f4e14948b5817d055221c427b861d0cd9046e0b390d915a23abc01c80ef008a457c04b81210b1a06c42d680fd030e0fb40f087a70f4a1c443ac87830ec63a44050849d0386046c77c85d4823704842de95d522d20564207905b22c2046c3fb41c3ab5a284430f416795a206c409081c3215226b44de93d722ca3abc07787610eaa540c7489163251a187a022c04501de03c40b38eae808b04848b38d6720b605bc0228423036216b407e8eaf1bea45942e690d90f6a1e9c3d287590ec63a44050959b093a543a351d3f90141151e74880ef2865142e5688eae889303e401c8e910eae1d6c3b187a90142540c1f6849d17a9093607c88370eb23a44b488f4f224a01fe9959152800f45ac2248eaf263e1d64748807900fe3d3c0038ead055222c430e8323269504fe07e849d094a11547a74121a2ce04840b590d8824304fc07e916702de3abc07a812122be00fc940815920b6093492f91612b36102403c80250eae152c405916905833bac24e8c42849b459c09f815920b607ac7f1928102de3abc090915f22ca2e9cb6287550efe09341609704849b457c8b296c50eae1d8c6ff8f4f0eda458423091711f2904fe8b3816f1d5e04848af81b1027e45941268df51e9d09365d381b1039242a404481e902de03e407e8eaf00c600fcb6293330eaa1d6c1ee87a90442142c410830f067a454a09fd16701fa05bc75780f50a8e42a4126813f0eaa201c93a85210a523a1c8b484f322c6458424e958e827f04848af916702de3abc01f813f00f10936090915f22ce05bc757803f036209322a3c12122be459c0b78eaf007e06c40e4824d9e9e093405087650eb204fc748424d81fa127425193651cd629e48b1413fa2ce04848af80fd174e566c93291648243459c0909161049a151c2579163081a13147a784c3098212740ac905b02de3abc2ab813f00b637f435191690a960094238916b0dee1c7c0a181b103962ff485446a38a8e03f493a4547849a12740b590d902b2416c0f5816f1d5e04848b091650c3e1edc2a591690192458407a85572562183433786f7224a5a443aa87570eb2203c3b1854722c652ec1238f4f1dfa42a22a3caeb2d0a0c3c34b916d0e464fc2126c16f1d5e05ac86c80f502b2416c2ab812122c201a402d8423025e37f46ff95d5080e10448b1808d09ca14848b2861f0f6e152c2a685490d46151c41e92c52562326c892944f007a5a441a087550eae1b244078807049a22c439f85e30236158424645979d5e13147a784af22c62d9c238916b09ca10342cb93f708b1165e75780ef0072127402d88110ec602840d881b51cae42a209fce851bfa459c2ab92290c0a4ac2090c05b1bfa4ebc09f96bb25c617ac914411f8242047c2078dfd0b2d04fe02d840f08824ebc2c79587027e016c207803522ce016c9d7840f088206040d88893215228440b7815902d645a45528eaf20b6436407a8e9305d63f8411692e285d71d9c07a80630112127407e91250e8e3bf41dc8f4f22a645b426294bb06720bac18793b29127016c9d7840f08821a1c048811d1126154c02d93af081e1104343858f03922fd2649d28d22c52e9e23a816f1d5d2d9e9d28e90953711748b0416782ce4362544c17522cd26f62e6916690c31a5c8b644fd864613f49da485daa7e26f22cbd29508c1064e0af905a81fb324c0c9916919f243640f78a8922ca16bc2708b6701da217428d88390f5208842cb8fe519f2436407e80d3036206d468b485d951245942528a9b22bd165e5449165032645a467c90d90b5e13845b380ed008206e442e915f153652bc0504129a2ba0e448a840fd8ab2165c09490a901fa)))) (q (q (ReplayFast.packedGroup 6 0x16b412390a9011204540f481b30ef606449e2873b219a14cc1a185e51159014e090916500ca457cb62875b0f52137c034813f00b6436407c8095000e3f9407e805301d60c3c0c990a90aee125a0c9c08903d206cc66a413f80b64364090916501f203f48b481ef0b5e03cc11081b1027d03ce088806522be1e9c3ac96c51d5e4c7c8b480d180fe1dc2066c06522be119c088405ba2ce03f402d8f4f019a13c425a80d0819b459408891670326137c8b380cd00ca457c5448eaf2d8a1d543bf875901ee018c07e87f722d21704123825d21520c3c04481f1264503360038fe50226064a02dc06522ce05d402d928d2b35016e003916700ca3f9402d90a9036e05d4757915f0092151c24e81d080b7021c8b380071fca057c82d8113019a45a40fc80f3130a0c3c94691611c66152c0a680ef00b503ce8b3815f20b603348b480071fca044c032915f22ca03cc088d28d22c103ce23384df01c71fdc2a587891032507a032d167000e3f94a5d8f4f251a45840f39165001203cc0dc81b721b242a40ba8eaf0c3e3cec3aa815f20b61d7406691688083001c7f281ff040a320c86c403fa74a01e2004d153039207cc07182d30012187c2079393253500260e480e305a63abc0f9806500ba001c7f2803f022a42a4048811320b60024088916501e6010407e85471d221274250875922c6104448182b504ae45a48a884e103b2436427e944722da45740fd8b24839307cc032805d039101960f9806503d701440e4c0fd24e101968a9806501c73abc0038fe5007e044c82d8115215207cc04b88c70c3e103c8b3929b02be4e4c74c90810ba60eb433d403f807e459a032c2d3012e03f48a995111eb500fe0f99165000e3f9402080651d5e00fc8b184a10a8e187c23c8a1122d60ee401c90ed0aad00fe0328eaf03e6459407980071fca010404b928d22c2187c7c985470eaa1d5c3bf878b25e204f407190d90a2200fc8b487f7032500fe00380f3012e4a348b08f930ebe20ec26f8411012a170401f82470391038e8b280071fca07cc21181d901c645a42d68247222239bc854406583e6108c8b280071fca37fc028817521b2058c82d81f522c201948b1841103ee07ac2ad81dc83ef459407985ad0b5e45a412390a90a22001c7f280410d45019626f806501e6010404384a1081a02844ee87650ec21df43c18741100e04eca398345091615242a685e90d9107d60f9817521b2058c82d81eb22ca001c7f28a1122d24a342d79163094207720f9d165000e3f948af8df51c223abc3b2878322ce05d40b190d9028f051c82d41c98ab2072485441e7895e04820ecc0071fca06e42d780e28393001c7f281b7022a1d543c581c9032107460038fe5215206dc75780fd22be37d48b2916709e203420e4c1f503e645a48ae84fb10ea454a0e1c0071fca141482d81eb002e070c24e8de703ba1d842d6880714523ba49e891608387416c00b81eb000e3f94108817f22be128c0ee85ad02cd05fe82d800708ba05fc8b096412c4d059e07e93fd1dd658ba00bc1eb000e3f940898065037203c4020808d01fa37ec6ff947317e61e0494b85ad0ec64bc46f3813b093a128c8af805108823bac203916904e2005a08fc49d090212bc25a811f22be3d3c3b287670ec6021c07887830f52070c854973902cd070e0038fe50a0a04541f683f522f2576454f416782ce08242bb926c836b51cc82d4167a2c201a40038fe501fa45a471981ef00fe1dbca82830f20b6081453c413f816a008424a412189e203f4292411f800e3f9424e84b5023b379c7a7411ba0b6028e08987f680ff152c030ca9f22cd00e601c840f25c61ec494d4055893a128422080571e9d014e0038fe5041a080c104905b21b242a40d987b4807316b48b280071fca457c8b3805303ce015475796c501ee1d6c3d4803909c245a42e0820921b242a40d982208073459475796c50ebe20ec2d6804522c6234c24e91530072173a02ac1e722be16b48b280071fca4a348b1849f02ea43640ee8f4f02b616345354053a2ce457c2d6916500a617048b484e100aa016e0ba8eae80ab5b14022875f22c620ec469849d1f75014e8b3915f0b5a459486c80531d5e01146494053a51a2a7c8af916522c6127c26e808d01f216b40038fe501fa01940f581dd1e9e023c0ad81b10f6a4fbc3d2830f104603ac77385010d2a45b2022d6c526fe3a7a01fc4fb2cb2579424e8f4f01e6146a01cc5a126ad001e8b38121000e00fc01c915f00b6103c9d795d50b161a1c5d0403980a603f4090816f1d5e00fc7a7803901de021c03180070b5a37f402a91650b9a16f427990d922d207bc03f916309ce102c25180a32152024408d8f39008a20a40308776808b0f748b180450912156422b92fb22a5046e0778039014642a404881ef00c603f46fe87a32a4a018618780eb00c2454a051c1b518350156003816f1d5e015426e8c9280a7014c8b1807fa51a001a029c05322ca0b4c090804502de3abc01f8f4f0072001c2d684dd0146015423c915f22d6047cb5d405385a603f4090804502de3abc01f8f4f0072001c2d68dfd0b9a171c2de85cb09e643648b4812503de390446e81b521524a3492f811d08321d0a01fc0fd024201146fe90dd08aa1a2c01f916505e20bec8a9403f8a0a048407e804508aa162c86e8007007e4a349e0403f807e) (q (ReplayFast.packedGroup 6 0x12c6e982f105f6018201cc0bf22ce00e482d81630169033625181dc816b459c2e385ad002e001c7f2806522be012400e91630052139c0f78591011a3abc0318cd5264606c43ac8ee500f215ecacd853b24bd00e68b380bf0b8e172c2d68017000e3f94032915f009200748b1802909ce07bc04680fd1bfa044c8c28039029a06c47a7854b22c2497c018802108321d0c05a88b3016502fe8b38017003a458c032915f0816001c7f280490052139c0f7808d01fa1484294849d09e64584034805326461e0c406843700ff566c0b1807f036901860e6874a807f11fc737401781fa005c01f8eaf00823efc8b0404180fe00a201fc07300ca457c6fe803f08ee566c8b584f308c618bc8b6877506360c54094403f80ca01cc187800722be00a410880fd00824584279925f005a03ac01f817a808302fc187801d22c6139ca3a861b28d6218201fc01d22c60814b298040802f02fc0038fe500ca457c024801d22c6005c82d80611d5e03348b0959b007d033618780fd09e6497c2318025005a11dca1d916b22ba18bc18d916c80c3005c030405b82c6459a00bc01d22c6001c7f29473019a3abc00b805a819b4a5c3ad87830f4e02fc18780071fca01948af8049005207bc07e807300f2566c27985290b5a03441114065805207bc0038fe500ca033482d811728e61e0c3d38119061e02fc07941198052033482d8117000e3f94089801d22c6139c0f7808d029a03d48a994611d5d045e2a58a9a819b0334032801d22c600a427381ef011a37f49318eaf00c603d408b90a9040a04648b5916708ba04748b08559081a3b940d7811f19aa2bac2d68593263e116430d86770dee25a4290411f812203f418780eb09ee45b418d8315114e457208ec45d22c2498c08b90a90422047400e916324c63abc07a806300ca00a427381ef011a33543b785ad10463ba424e8520823b048c1028091000e03f418780eb09ee45b418d831522a645748a89441072a54741d580030cf504662388a9a822f3abc07a80071fca018c032801d22c600a427381ef011a157473787850f164ecc3d1830f01e7087c068c3dd2882454a066c06522ce0334854809101a20814079811182c63aba079c01d22c600a427381ef000e3f9407e8063007603d403c87550eb6203c40380c10f520c3c11080eb09ee13cc8b69161081a591cb4285930d321232068c029000e3f9482d80d11d5e00ec07a80790eaa1d7454d40d1819a084400e916303863d3c262817f004903368b38029003a458c0038fe5022a15747808e6f1d5e1e3c3c1816320b61fdc54d4065800e3f940d881b91caa3d3a01cc4a313b900a68b39169005200e4032800900b6187a032d16901fa006202dcdbf1e9d00e68b480071fca03f401c805b1d5e00ec07a80790eae1d8c03284f50b7a148c24e84c5023901960038fe522d2016c757803b01ea01e43aa877f028e45a401c80091e9e015c04780250052458400e916309ca10340038fe500b63abc01d80f500f21d5440784530dd601a404680fd1bfa37ec6ff820d00ca07a46b681ed2152457409187c722da10543118035048a1cec08b811927b614d2032c08f003a458c272840d101e114c034808d01fa208418780eb0a06218202dc1eb007100260038fe503720022029c0f101ea3c2c7a7403981fa00e427a805b0a5100e600e916300524584272840d22be016c01c875700a6114c0348211011a45946fb80f91d5e2ad430d830f0d2e52748b6405ba2be00748b1802922c213940038fe50b5a16f48b280f9093e011428d8eaf106a20e43b187a91bce3d3c0ad81b102c61ed482d4053803a458c0149161081a1394408931f106e00e42d685bd22ca03e424f851a8073202c0038fe5009200748b180fd00720b048b240399016127c621402981fa00a401c84ff25360084a0a80fd00524594508915f0aae1cbc6fc92711d5e11d4064402989fe4fb200ed28d003a3d3c02d90d9000e3f940dc800900ca457c02491670242127408f8eaf2b36151a00ec11100b6436402984b522ca12740038fe500ca457c6fd8dff003a42a4044811503d206cc01480f301a2033404a80fd061e03ac107915d062e454c1738f97059503ce0038fe500b6436400e90a9036607a408a808901a2033402984b522ca12f424e806522be025407e8dfb1bfe37740ef83a700520c3c075820f22ba0c6c18b87f522d900a623384df081201a407c804910424c8c980877910124c7c09d84390aa209cc43c401d81a2014c25f84bd22ce37f400e81cd0e3e16fc123401d819a03f404a80d1041203ac2bb8de92132007405983d50051034602984b522ca01948af846709be016c86c80f9093a45a407981ef0b5e088428d81b1106e093498f80d11d5d033602984b522ca01948af846709be016c86c80f9093a001c7f284fb091e45a407981ef0b5e088428d81b1036620cc854875d1dca416a029c05b21b201948af80071fca03f4090916501f2014c07384db09f645a407981ef0b5e08840d881b3115602d48548eaf003a5b140d487550ab2110a029c111027e016c8b3800700a63abc4558b83019a16e417c8577267103360298eaf170622ac09f805b000e091c17c8589092d014e090916509be01948af840900d2033409f859100b6436407c80071fca01242408dfb1bfe5b14a3a8755101e1e2c3b886eb00a6) (ReplayFast.packedGroup 6 0x8a201cc01706a200e2014c58f2b263e0c0758017003a00a438587110e5e00fc0c080b1239e37743f88a3510ba269c0f1857707b21cb40118224807f0d4400b8211007339dc01c8f8b0e1220141f28b1f17ee313c5c98fa919a100e60be92030d6a2cbc7a58f8a8053005c7c1858f2b2603ac2ac81b100521c5c1d381d3075a071c67483d9066e00e48cd91810f1a42d201cc33702ee42e48c49001031e46b2014c0eb0da2583437186cf07b257ec33886491c320574580401d8b3e254c1978996802f08cc39980290b1e564c00b801d24ae2b6c1d5803b0b1e564c71b8733067226647a340298e661c4c345851d005225a436a803f27064e4caa28451136a0c7c3dc8ea300721afa01fc7330add00ee1e4840080730c94a67857909a100a601492b7014e035439983c92b563bfc2bb862509a100a62c79591042a00a42c78adb1f0656440758733133257ec3778671002e1c9c196814916323f440b980108053163c56d8f832b2203ac39989992bf61c4c01d8039005100ee4b6896880531bbc0148649155d00e62c79591042900a634587130dde1ccc3248ae716d22d9457f823918062c3200ec73311361d1434591cf1bba3a3c92d831d1f0629e200bc6ef07561ccc14480b10d16473c92d8af3091e3e0c513899b14c60c22005c73314b1002638d870d18562f6a003c00722ca002c00490d901fa4dd48b34007803a458c003915f0816005c75780f708ea127c51596348017001c8af80171d5e002c00e916309e613fc8b2916908ea5b1402280250eaa164c7234007a2ce002c207929b22e24b8c00490d902be002c27f916908ba459426d861b20b600a400391528053005c75780f722da00748b1808d22a2566418a95d710ca1a6a003c00b09fe45a482d916d000e3f9401487550efe19aa014c00b09fe45a482d81f9002e3abc07b80071fca00ec031800921b25384014915d0636143c9c9800305a61f147a7402981d250fa005c00921b2002c0af91668017005c82d9161003a458c0038fe51d5e00ec01c800b0052591a005c039000e3f94757803b0016416c089801d22c6458420684e500d2002486c808d0c3e459c201916d007e45a40fc87f727fe1e043c482451046206424584592b321a640a680ef22a63d3c17391b6807f002493b90d880730104757800b20b6458400490d90a9645a48b3803924ee187a01cc00921b2170410180071fca00ec00e916322c21034272803922ca03dc03c8755101e201cb428ee9007e122a01cd1610012436400e9163250a00e42ac84c51dd23d3c66788248083001c7f28eaf0076002c82d8113003a458c8b0840d09ca002486c915f2b36038c8b491670b8201048b292850ab23ba4412880d1885010600490d9040600748b184e52d8a03dc3aa9475100e3b9c2e1803f8d2215649a8916c8073002486c85c101fa3baa014c81510324a5c3af80bd2a09005e0048a8921b1002e82d800b22ca127400490d928a6459a005c49d003a458c00490d90942127c7a7915f00ae0b24854800b01ee2a24757400b8a0a001c7f2800921b2459c0ba8eaf0c3e00ec9bc80788013001c7f280fd005207bc00b9165001203e42d78f4f0072457c005849d218a06c411087a70f0600fc8b0805b023500fe00b91650072457c005801d22c6103c02a400b802e00247a7800b00c63c2a005c029002e45942d780f9003a458c27381ef011a001c7f2803f1d4a002c99193ef0f4606c40d982232152012c8b0805b0c3e416c02096148097005c0048f4f0072457c07e831100ae02cc00e80290b2237ec6ff840f27e6039c8a9925d28b2060c17d88d6807f00e48af803f20b6014c02d8d9122da012c8a9405b802e4584030805b0c3d018600e9163081a1d6498f801722ca03e40038fe500da0104a708eae80a7005c0048f4f0072457c02b808f005245942d780f903de164400e80071fca03f43d38221036206cc05983112152454c17382f702463b9456c95f70af500fe1878017005245942d780f903de03f48a9804b22da00fc3c187a725ed00fe0038fe5022600e48af803f0051012e187801700123d3c01c915f00ae03f46fe831b062a45748a8951f05ce133426583e7067500fe3fb8d9122c100e600b80091e9e00a48b285af003a458c0228f0a802f459c00b806522be00a40f7801d22c6001c7f28039007e3d3c07884a31bce03343b287610b261e0c060947300c6044482d403fa2ce005c032802903de00748b180071fca00fc8b0805315d6012c3c1807e807f00fc03091668097005c0038fe500ca457c024802903de00748b1805315d64c7c3ac80be807300fc01c9167002e00748b1806522be102c0038fe5009200a427381ef016a3d3c030916100a62bac025931f0eb2208c244842d017f01e4b2380411d5d018600e80fd1bfa018205ac40b0946379c952848880c3497c20c8021006213cc030950f098e0e3c38881cd0e862374059406189920494a5e404b802e00748b1802909ce07bc046806900a61dba01fc03922ce00748b1806522be102c01480071fca42a42ae8e6f0f1e1e543c188290b8a1274251842d1e9e3c04757816311562e0c82d8dab02ce576201cc0071fca01948af8049005200748b18039215204540d9855d007e04f201cd16700ca457c01481ef003a458c0038fe51bfa02fc2d680cd1e9e00e407a8eaf22a6))) (q (ReplayFast.packedGroup 6 0x3a64a16403f88be4cfa00bc8d90d7a4352000c001002e323461d8bde802f01dc05d803f00be19bc00b833706f6469a05dc05f0d1201dc4f0966b0cde00fc62c801706f6469c4278e99279e385203bc0f3007f00fc62c400198b2000401fc669160d00065ef8001160e09a402f827517021a240c083ad0102323462c80410dbe017c37280ed0e5e5832000cbdf000229c413480ef191a01dc01f4001808229c409b805f18b21a2434380011702318c7ed80bb0a423d22000ca710082017c62c86890d0e2e046318521013a10b428780012b3a405203bc05f18b259ac6448657160d00fe538826901de323402f80f92cd601dc1348a7101de323402f8041026e03d407c966b007e1be4644805f18b231e42278251204500fe6448c5918f2113c01f900908c63a647fa40f980be1a24a958b8081eb09a453880ef191a017c07985eb0cde59a430a86871fb503ce64480f3191501de020805f18b201dc211842d2d36318a03bc37b00ed03ce38180410dbe1a44aaa40ef808205f47298bde81db31fc382914718c5017e64380ef191a316432f86f5116a03b4643805f17bd03b66438bdf01da03bc6468c590cbe03cc05f8a7081e703cc09782951896445437a8b81117e2014553405f80be5992079c05f1d3903be00b8c8717be312c0298b0681db31646438c63085e2f7c583866304f6180443e884518f24abc02040bf826e010203bcc8918b2477463c92e314f9017e13d8b06802f31e41be8c59002e017c6448843110a1ebc645405f808214bc2a1812f007d005e5ef8c590082005c583403f879231e462c8b0706fa01045ef80171912113c39b85c914e204dc79b9008802f1cdc6fc9597190e191c62f401380263e8c07a4013802603d44a9869f0b3e1cc439487b12ae6068c01f80170daa105c075835b06ce041c0bd401781ea55cc0d189cf1666005c07a81a30026254c34f859f0e621ca43d8957302063a5410387170389005e00980f52ae61ec401f859f0bee254c34f87310e52236c2c2857f0af6081c36680eb2e1e345401480f5139e167c2fb81a312a61a7cab987310e5216142bf820700261ec401f961701d65c3c14888f3038a1c6c083810101da236c8658023030e14140d883b10d1e16b405f86470c62005c0b2805f04d22804ab980f50f62004c4a9869f0e62167c39485850afe081c01f9617034623cc2bd852d030e17dc1d88f8b01de03cc44c8c6925ba31da02fc08101f21fec3c3805f07ee38fc3da40178c8e005c30680812576017ea0e8b1e802f017c1348a011ea603ca009c0f512a61a7c2cf87310e52273c3d895730b0a5a6400980170afe15ec10386d501d603f403b817102b2050408840778dca050cb5d9705125e01340b5817102b2465468a8631234a418475c919f1ec64aec03b401781ea004c2f586e50b0a167cb4c89cf02d656ec00b8e1b0aa612cc74a401781ea273c0b595bb2cfe5a1c00986e50f62045474a86870a3e005a08ac0f512a6236c4e7816b2b7616140098731189a3b1c2cf967f2ae64a340b8816f0bd61b942fb87290daa598c0e5897506ca1c7c320860b01024aec7a98b30802717dc07a89530d3e167c3988729139e236cab9858512c63f547b8801311e604046858f2702e205640a081110af64a347ef803305a214ac7ef803306ca00a47118e9482230a844fe40138b3e1cc407a87290f62254cab980132b7503f6084810d2b7503d607a89c081f32ea45c38bbd17662e8c3838f2881ef38b42358e2481eb462c4a9859f0e623f544b195730b0a08d41c2801281e73c7460440ef9cee1614398859f12ca1c2445787ed111603bc6208c4d01e606846cc916f1f4a040a079c50d17ca52c41c140ef92ca30842fc8c0881cf1cccb0740e38b1622ca068c137071903361a48cda8183109430b40bf97e2193a05ec3cf20f902d610d8b8a81670d7c6f840af874a0c3418280af058a00d203fc241045e0f2c3d880ea80f308741f2406d87460b0c1df839c80cb0cb41b940638a620a6a030c17d0de9012e2c783ad01620f5c44d4041983201041bd804a80b72284416404b80b6352401c8baf00c234740c08aad1682012c657804113b61cbc6fc8d4b07d6339c6378d371e6e113c8cf88c3109e43dc8f08509042e084c1a187070dc2497445483630fb60ecc441826d03661ebc49592fe80c3016c6a480410dc200e45d7872f256237e432383eb19ce31bc383914680b7012c0208b41195e014e32e805280ab0de46134053a1aa51ec35e89328097277c02083790072309c5d740419a9a1c0c6a7817d0de21ba469b40399a9a1c0c01c8d4f02fa010418c8cae807335340208caf11d600e463740419a9a00e469b8c6f0e0601043798d4e80831c0c169837b18321b841a7888907621eec4a890af05261c448d9864729a22d0201ccb411f523062014c02900720cdc33c8e0d240500e60be802985120d7c676401d96c236145e78c8d1f5230f200bc0170b1e564c26b8491003a16a42bb80eb03c2076c388914f07b21c9c196802902ae05044788b008053344c1b6401d8b1e005cac9801d03c21c443948725065e0f6c075401d8b1e1364ac9819b01d6007460740178b1e564c00b8211005200fc0208039075a02c48e787f10ae615e425b894d03c609540aa816913f901062c795930d9a1cbc0ea891309ae15ccaee403f803a) (q (ReplayFast.packedGroup 6 0x364a042d3190109029636b839b1fe204ac29f4085814a02141a840a5814a0214044808b01560dec85640ab8e5e3e22052c72f010a3e2412d872f0dc607340e78256810b0234043808b010a02940d480ab03463d841f88f7d2bba0314a8d41a3a43e02ac05280850dc60aa472e8dc31efa068c24942a9815606a40528efb21d902ae0d480a5010a0224043808b0156082410783f11e563bec6da40ab814a06a404293e90dc60fc496f94f5119200bc36b85ab010e02340458f6101d2140c27f892d01561aca0d4c721010a023404381a906f63de20d4c0a50351096e043808b06f63d7a0d4c3570932107484440ab9f1e0a947aa40a5875a1b8c397825a810b0eb4371872f04b602140528089011606a4055897d25fe256a055c089011a1c14055948c83530224045897925fe2552055c8590dba232a052c08501120234052897f140e25846c987eb10b252344f140a5810a0aa405883970e5e0224046808b24420c9c85840858e5e0aa405886e3010a0224046808b014a48848588ddf1bc20bb405581a90d66067c4e894b5142d02ae04286e305521cbc0528089011a022c15a8a071b36287a052c0a501560eb4608899d110e0bcc2d3839d07aa03aa15ac0b10dba0224046808b244237844628e61258a279ca468a0a85531cbc0e783ad0dc6095e16d871e82ef004c9104015802a0b7c12b890b145e27b44b7870302ed0a6e4fb896e84e752344f642578756021464f4015810a005412b82730536261c150c3a3193d0a6e0468089002a095c1398a0d13da523442d87ed1b2625ba149cde31b2509ce0428089010e0df4139895b13e226a44ec852f150625f46c987e70fd621043cf903d16ae27dc50389c70dde23ea139c37d0e6e021412e885b0fda09cc6c98a83052509ce12e8855109a21044ac894f12aa14cc2c9903d25aa09cc4b0429384ba2154426884112f225ec4bb85310b2640f496a897f04e737e4359425d81120234a46923713ad095e00a8a1b140627d42998089011a159404d885b0fda364c4758000837f022404592fe82ef02240438e4a802b02240438257037e25bc00a89871b261fac3cf8177121627dc4f6417792de00544c38d930fd2222c0bb8a23291e28ba0bbc3ab0e661b9412d40158e660e8c1e18dcb13fe097448581a11bb23e0c1ce8727002a05dc70f425d92de022404389ed026e3e7c4fb41bf837e1ccc1be85bb2b2e25544a789490c8e1b7c6e341bf837e0974139428f8c625042139c28f0112021c47582731b260d0c3f387eb257a1e7c4fb9175123909ce044808712f204dc4fb92c904e50a3e14788eb11cd0a3e6c983430fce4af48ba88de837f0b6c3718733010a17f40df805511c106fe0448087052606fc147879a85271b84399813706fa16ecacb899f12f2191c6e3428f90824af404283550d8e150c02a893884e70df42dd897904e34b5c4bd4257810a286c12b80551279095e04d825d1202095c0448087008204dc4fb8ee10f35097637187330756096e16d960c84af09d449242518d4a40942d8424d8b0e27ba120cfb107a61c9a117c89103c103e607c8726844b480c3608224844f1c243ed87e106860d645868275170d08961a98e2a8023089c0084223a51a497c268422181aa4daa106c43f088a015c380420384f6193448f4003858a000c8024201898614820ffd0ab0d4d07ee43a87b283f30e9489983d3225e3f541048a6f0e4d07de06d8c9683eb1cc42d2820114d507ce317940f21d907c6702925c83d703743d6877283d32c74524821b16bd079e1918e4e83bb26c49ab802283b31c1c46541d59f5a3b4205ac041016a294a0e9d63303661f8a0e8c5110dbe532c92e874f1f5d072e2698080839304dc13d835905ca15143ef41c584ea0d8a0e1c58d189906d6209844482d31ce40b441af80262f620d4c5eb1e61068e103839283371b947cc41938df610120c8c6df1321060e46d838a82ff1b947e74177847619920b9c6cb066105ae1ae8fd680bb0174147416981a60dba0b3c1370a6206248088d412e21056e345868700510556064814716522bb43708155027a16cc0ad8b0f06fa1bbc9588b210c8e4f4a0adc13d0e5e2bb437085b324ba0ec44448db5113a46cc347915682ab28e42d98b23004a233c5764147a63204f209fc6db0bd904f6598813b8b663c8a094c3a70731049637088a904ea3a82090ce530081047e2f1956881371434081809b12be047c36d8bc4823f015461e411d8cde46ca04dc09b15ed045e41f885300c5026e04d86691801026e5f78e2b187a045c04d8102823719bcb1e4119adae143208bc0010e0e010436f904d0a9d04463978866820714340818af70a1a044461e8b770d1e1a4461c872f148a1c9c61b83b100d6197400096b1078621fc2cc8bee822305f4286870302210456b1d88b482231bc43748c2482071c0c0818041209a22741bd95410d4d040e6128c3d0dd203f60be87f881f30f4c1a491930bb244ca04dc3d31b6a1a3c1a4850d12ca1cbc7fd82b3013622742ce86a68137223434086af1111026624281892b9e5c443f181ed0fba1f5c3ef888b258a4cbc3cf923f0ac6529c0df86c30a6e14e415c82bb0136026433f84ef260103d637088ca81e703cc13f82e10dc2096c1ac81b9220d03ce13f896681df061cb8840ed8dca58b205dcdb726c101de1de80cc80bf) (ReplayFast.packedGroup 6 0x95c0948c1680e310c432d86dd0e5e01c4255425797a6012a073d6b501cd087e1a1833e8097095c12e804b019105760ab815d03c9012e10f804b030209ca025c04b03e22d2c2d98cfd027a335c33393d2809707c410f82970526315c09e83430cce55bc77b88b5025e1f643f2835304d202040258a9285271a2437283a52de21cc44b183d30692146439380cd247223dc14e429181aa035c476427399ca2a4c77142718692289a137c04b0ea62a9a12ec1f11a09096e68d836284af2e6410f81f11a0a16cc09e8275116d09065ac82a1190a3ea46be421f83e230d457a86671c5507c6064872f236619bc6808647263207c46818fc70d220b8ca3c41f1993a00946728bff13560df45418c5720320a5454941ad874e4ae20a6d18105aa44aa051c3292d55013670381f0806f00dc08291a6806f00546df8f8124e20134806803723fa09048f384eb01461d943d391f902c605d483c890921fa06b4089854b01e2380c10f814d234e0b4c1ee830f066909068fc803723fa49c4026900d28be4774010801f1b7e3e040ba81ad25364a3492f824123da47cc73890c2806f36fc938804d006e403412b81ac806f49c4010825b006e4a6c8f340379b7e3e04938804d201a00dc8f9825721fa47e40b196412e0241e212dc4ff09ea479c01b91f284af05d48fc40a38f0647e40b180a320f100de00a945f23ba10240349271009a403498a9143006e36fc7c084a51c22119c3b28155101a47e421c81631e3609bc08987408483136c07491dd1f0213e428084ff09e647b48ff91fd23e63d9c2058e110ec21fbc403848b12460b441ca837f2bb647420e7c50d04f636220decd7d15a63254af68d6e834731ec57f4129967e350c0d1812918d9068e6a1827b0cba068c8468d468347350c4758053195904a638390d482073b0c54783a322b503160098d808157184c44e86a8811b0d04094408b876256242c888970d510226097804a810f24fca6589110e9e34f2042cc1314d202745bc4015810e005404589d1010a22d441581cf13cd0056043801502fa0224062948e8113022404680ab142e004c3988085141622d43f28853020627ec0de8fd4815700540be80ab010e143488a8943034624144a09490834700540be80ab0ed22e2453a408b802a05f404580c59d82223a045c703002a1b6c046808b0d0a1adca4c4087818a1acc04288b50fca005404580871b1a040a043c2410dca03143598085116a20ac3e68799002a02ac043808b05ba36344a189cd074a068c9e58a1729225294482818113a1090606286b3002a022c6c68a1e837f0d2489789c507421c446db872881bf17ac37280e90d3e0a8c8a540c5810a22d43f280c507a606fc120928f0a5a00541ed83d3076220fc3f286ed0112022c06f80130aae095c14894fb0bde108c2a0838712f1095e044808d0116466422590b28483021445a8015018a0f4c376808b06b60e4406f91910026155a062c085116a1f34043808b05ba095c12080c51285095e062850c8483214c3f28799011202340438d93018a279c4c1948d13ee57cc50581a1120902ae00a80ab00c1073e0468087296506fe4b08d9312fd037e42987e50112023406f81cf1b2606fa0e7c8530fca25e46c980de837f52344be40df8112023406f41a390a620ac0468087037e282c0098587034506fe044808d126d068e50b949513a103163818e1d002902ae06280aa820714346c98982818b22ec3a7801502fa440c52640ab802a264c38186f3131d021603080158156068c00a80ab010a1e6c420894b131a3a044c740ab810a02ac06281bf127a52443cf880309d1037e4ad948d12a9031604280ab018a021c04582dd0fa61e7ca4881cf0482037c08142418156031413a8102839f4c6449240df8dc2021c04580de82074c64081408581560214043808b11c223d436f88e511be09d406fc0df0d8224620dec5910acd02ae0df80ab010a0054044808d010e073c4ad894b11ca026c4aa8531043606f20e7c1cf037e03140558015039a090409b89b9052625f2120c9d90082263412e88512921073e0df80c501560214044808d11f623d4a46885b0fda364c47381cd8e5e07e20d1c085002a022404388e90346252a0dfd319018902ae05580c5010a005400988e51296026ca48821b0f3e200c3ce81cc815702ac06286e3010a004c39781bf00020e94899912f07a60d247ea857501760b0c12091970c6e325a0dfc1cf015600540df897312f2524409b879b108209c20dfc2db018a1cbc37183a5037d073e05580c50dc60214473872f074a0b6c0dfc8dd035344cc2b68fd48157021438381a911ca1b8405541a9835202240438013013606fc02041a983520314044808b29221e5c997838707620736a4887a110e63df42c895b48353021400a8089010e06a447441bf8db2364a0d4c94b1b261fac3cf81a393ee2632062ca2f018a00544ca808512161c0c0d188cb0f3e52440098a1a83471b844b740c5941a27b4042890b0112021c14d8089011a1e5c9628272810b0214046808903461f2c96280c504e628320d1c085034652b44a341a38346004c0428a0d0352215c4458a2f010a06c413c81a3291e288c37286892de106a60428089011a09ca0d1c08512de286c0628a0d0e0a1b84927808926ba27fa062c085018a302c4c340c5810a06fc4b740aba7ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1b743ec88891f721b0413d802792520d52001c17d004e00e40df80031e461c0c17886b90a19009e0018061116a512c38182f11fba1432001c119004e000c0be80399fd238aa013c061117e201417280fd014a000c2748040800706fc01c80030a1a009c5324003837e018445a87d90db6000c09080fd037e0cdc372817d00720f4c1a496e302563f543938271192e2c0406a832d065202f45748db702ca058436b80af0c0e472a095c34907a605f4388912f089a36c4a79812b015f03f40df83371eba08945194003837e1b9403088b500721a2417583d306925b8c1d283eb0a320bcc7fd816b058a03346d88375034a055c132817f0532008421e8003015d0bce1d2949e85d71f6436d812185c6222208cc039037e046456680271595046656a8fe901fa018445f880505ca010427480a4807300e40df86db019205f403088b5117a21bc08c8ad502425b5c566412181fa0b940908fe91efe029208cc061116a1b6c08c80c905d6018445a883f10ee05f406481bf1cfe394c7f98ab885d703f417280a50082018445e886f11761d3c45a817d037e145417586130b6e0f4c10d8a6c85e31c0c61d850c85c71c1c360870317c63c341aa41bf837e0b8c0c082f0837f0b9417181bf07a6018445e886f11761d3c45a817d01920bcc175d5a705d60102179c2e31c9206fa175c51504a106fe03088b50db60bac179806111761d3c0be81be85e7018445a817d0db60bac4448aa90e0e1c0c4df843318cd0bae647888885c70b941a88f230e0e0b8c00042e585ca0f4c39887270d1e018445d874f02fa1a9a172c0131cf10aa63d88731229e1a2c4b180131ee223cc054907b1f410a1e3828593018622e4b764065850e1bfc154815f079229340328be085531bfc37c962a85372cd40aa4287850e58ac3188a4c850f1bfc1bc83c902be0dca0a6c14d1ec509de30380b881fb03f41cf8e7883c30784ae381e4846f0eac11b92b7014e571c46a42718e52140c39340118e660f349c18010841b40e41064267879234441bb829a839710547cd41698f620f2c1e18ec32dbe05a47e2419193360ccc0c8419b8f620f2c28f88f3032316944d940fd852a06440be80fd240506461d183c32de6327a07ec7070e0626fc786875081031bac51d405f82f22c9a012c02500de30a43708061116a5b5c6b5402586f64ac41bd808118521b8407e8d250c8e009428791471c0e017c70b40fd985206446b280fd03022adc69d819b1fd21cbc037419b8322359407e8181156e34ec09b8fe900de066c2c38d5d1e9a044463e419b8322359407e8181156e34ec09b86e511663cd463e419183362d3c61480fd06f60fac9588c7d0c8e1c1c3e440fd9772064498c80fc83232ee40c880fd81fa01ba0c8cd6101022d3c1bd802518520cdc37086690a2a381ca5f40818322020207ec0fd18510206614806f1a76066c6b280fd177227e40308fe9116a2adc3ec8181010209a499f827118f9066e0378c2900c222d443b817d169e09ecaba8d6a83231bfc0c885551ac1064601286ff18521b8439989f92c56191c37c8a831b8e31f207ecc3b04ea2d3a052c191196e066c07e8cb30396029465841cb97d2064482a8cb6837f2bf4554419b837e066c6588b8b16220cdc13b828906f644aa0dfc19b19622e2c65b912d17d1066e07e8cb3033600e465b419b81fa32cc3378b11066e0dec8d38669193103f60cd8191196e1b9c0c880fd196d066e3488cb483234c64020811599321cbc78c8b110cd212ac3818cb481bf24ccabd82a8816b1f6c36388c080732b540e58115016a0b4c37285eb06921b5c296868707a6037c0df94a30c2e108c5b68061116a20fc009854105c600e205ac0b505e2162c05281150dca17ac1a486d7002645ec0c883a7046a48f4143819a83232b54052817d0322394c52a86e9068e296a0c8c0a517561ba41a38bb0816b2b540be80b50256020209fc6e50bd60d2436b83d301be528c0df40b5822a029495486e50bd60d2436b852d00c222fc40288b5107e1a1c1e980df037e0d44a518617084615045c580b507c904ae134813e814b17ac172811525461b941a4812b150e0e9434482f11baa0292095c28304cd02960c083a50d121b941a486d707a644cc0fc80a5025648e438783b71cbe133a08ac11503210b9e48a8adc83232b5417382f103021a1c2f58061116a20fc17582690c2e108c179827503222c12179cb7d16f50bae03088b50fb20bac56a42f183962b52173cad500c222d43ec82e7010209a4175c3530d821aec85342e780c222d4173963b18d61ba41a38c74822b045403042e78d0e17ac17382690c2e10f421189a515aa018445a883f02fa394c2f586e50a824abc29688f914290b9e56a8061116a1f6499f835306b21aec1a38f0c85cb0a1473d808085c704ec0be8a12844b05f41718224827f04fc35a86c126590b8e0be92031c561c0c13a8a0885b729dc7d48a4a81731b9405c40998d120ea47888c9e802b005404c42d5802a1fca168c01526010b2e00a873a859300543b742c1802a1d0215dc3ef0001051e0a382751811089637a88b50fb2089215cce7d05490ad628880aa8553435413d900285373b6c1fd42978e9e41fa149c10724c6149498a8ec4841337e4386966a840f081c1048f7c84e7451c695425d804626c212bd31900aa23bc49841298bea) (ReplayFast.packedGroup 6 0x2cc05d80bf00062b1205fc0b3017602cc025851502522afc08d872f11fa014c560837b156638ec227919f03ba478205dc04b0a2a011a059c09b00c200041a18707157a3ecc0204061801e012c1e98061069202cc6ba809b157a36d47be868f16aa19a405f80bb177d02fe13a80bf03fd02ce03080b301c2034410d80e316965b5c6be40e3809614541e98f7d0b2216d49d18872817714647fd80cd022218dc05d40d194c21b8406840e190d6012c28a80e10c962902070c89d0a2a19a435640b380960f4c0298cc9198636d428a868f162a19a4755805317da1b84071406180a61b6c03088b501660384071d6d7198d02ce36d8061016622d2070c04b00c222f443788b50db61454b6b85b704362b0a068d6d7158502ceb6b8d728107003c071405380a603f40414053ac56191c98c807100a602cc04d4053a63223ac02980d1157a00040708d5881a301c4b158647016756ac52685910d1e2292041c0830752283c64f4083978e283c1208c348033041c00c4073820e052a022c47500e100ae001835e804711bc038400f82325b44007402185a600a2007ce0b02321b943718679001e0084b8480450056008a010c0450d9601ccb6891731b5200840414073801e011401586e50dc6544c33a80239c5a36a46df93cf01f2008c27b8ed326ae06449c1400f808a1b94371800f0cea19246d48e3902f23862007d6d1008a1b9436586e30c7e368c00782ef1b51003e08292710042003a022c0f7008a13cc086802b000602cc068404581ee4a3438a8713008a04845d04045ada203dc946807300e21b94371843f1dbe155c2d682ef1c6238d40228e2481ef01c437286e301ee04ac71384790cf238b2095c0f700e21b94371846f08e219e471a40f780e601c438a86e50e2e1c2c37187132da203dc21f84c5093a04ac08c8e191c72155c2de85cd0b5a05c471e8deb2d9e21a207bc07301ee04ec15e8da0827711a42388d9e825737046de84711b1d048689184ce82331b9437182ee81f301c438a86e50e2638d46d484671c4a10fc742874700a23482015c01b012600ac0478e232a89034638580d1067902ce38b870b06ee02cc199899b133208ac1ff40d186423d1a059c6e50dc60a2405940c98212090a046c16f02ea36fc7db407180e24c64064808d01f233ac60285b302aa03445cf81c504ea40ac62e835115310346068808d01f233ac08c8071011a34246808c05137616cc3978257039a328c62e81d11b5e3d3466e8a99023b04bc137411980e20dec068808d01f234046758c051a1226ec2d982830e5e4ac412b81cd177618346518c5d02a251e40e88daf1e9a0f6466e8a99025e17ca07cc11b00e1034603880c90e5e047406480710e5e03441b0808d1a123014675805502222a646518c5d026e086cb0340d1819201c40aa808d01f22cac47580d1180903e603880c90e5e35dc04685b306f646cc6fc86472836328a068cb9f038a317205ec1cb05e9028e3709554813306b41a8408d8b6602340aa865301322f9c37095550d22329204cc07102aa194c2d98d77283501563978055079207da046cd7702aa194c2d995bf2aa9022e32e8f1480ef489404d407182763024064809919c201dc54e8071194e1b842d986e5011a0eb434488af0e9e0d3cb788d0d1eca022a046cba3017a01dc54e8071194e1b842d9870906c6497492287e118c20ec4159808d06a5026603b8a9d00e2329c37089c30b6602646308709100a1f540648181174649741f283b10422028c09789d5017b09d409e40a3874e163c0f281df2c2e025c0ce82dd05c20acc134969f0c51026603b8a9d0192060404c8ba280ef0324051807717461a247b5842301a233ba057c73107a63f544b180f880ef01c465385b30dc25b94686814700ed028e2d9826900ef40ac6774071981201c454e8cef026e16cc79a844718c21f4403b4099838a04f203bc07717463024a6d82b319ee055203bcc0900e22a7437085b30e121f8403b8c612bbe33ba03bc0710752032439980ed07861b941a48feb149a56ac0d482f31b6e23dc03b407180e202646308a8506a102666048155014603241b182690131028e0e28ba280e334642ff8c610b1a302406480ed02aa3ea45d140398072000c98c8d528073032401c87031aa100e65a180031aa61cbc5cb86690071014e05187372c56191c0298b970071014e59580af183a01c460a844f12ae010428a87371c76014a057c0710e6e58ac32380410dc212aa038c0af02aa2fec4d08070815f2cac1be85bb0082314c6358c730c7631d2051c37d0b7626fa038c1c500aa2e52029c37d23c2397c12e82668073010425580c8804f009c2fa80c9007210c428680710cb62b1c0e48b5e807317d4064843100062b4c2868b69039e399a013c0270006355c02087330bea0df4b1580c90b76191c4df86dd0955009e01380a50a1a000c6ab8053168d009e01c80031f0e009a01cd65f004f143400180390ffa009c6c28cd115a6336410d850d0006034479a90d103760f842118433192a07040c383b11a6a025c899851920fa1c6c38887170e3a135c7ea87272d5e028a013c50d015e009c13d90030f91009e2868027149207a43608343058e06ec58585d115c902be39786e30a1a1b743ee87e1257a21ec38484650e0a1af43838433025217ec13d8c07161626bc59d40398a1a)) (q (ReplayFast.packedGroup 6 0xc60591bb00960e9c899818707a614340f892c5042a361410cd35d1add085600189972dd635ba0ffc37f0a1a000c7c5834e80bf031c02f41f986920432070c0e1014107de069829083d31a2c26a8a2d099d07860a08eb283b312040e6c57b0095018e3d88b2d12c6004c2c68f71045223cc03140d1885a01c2062c1cf16d101e61ee802880c7029c16b81e08043018c69880d11b0203146208ccd1aa6144401081cd159d008603180d11b023e14010804b0e0a2314962807883a31c3c7d7834e839b092c6b440e79e5201c2031c06301a3004c398804b1ad21c142998071018a33347c2925d1dea07e205ac3b118ca265a031c06300422b3c6208d53026e02d46c440639f0a012c38280d101ce0d44b5188c510824b14031803881cf012c0628d8118822b3c7d58d53026e35a421a8f9081a3012c0628c41192203445678fab1e1e354a068cc91009603146208ccd01ce0344134933f0fae1f7c962884500c6354a073c1d91b01031606281e901cd0316512821880f33cfc85b406d856a1a3c6e48f42804303140ec8c0b192201b466681cd076a1c1c0628d6918823e140d88d5320320d8c309812f04d21ff406880791a62351401041cd981632440368ccd1f0a5aca036c06d03fd039e0fb8c9080db01b4073823329ae310464881d11ad1039e0d082331a0d01b62c48c41144a3e146988233044a085464881a11bb230cc036863909f60f0407581cd01cd08562c48707118a1c2499787e1046608546c083ab0e660ad477a8a72844b08cc10a8d811a620eac2c48a251aa635a46e58c910e0e184cac496ed10d622742c8812f0e923d0c60f970f19a6192210ac3dd199a060c66681ff97a231046c4868d19223ea45b24183875607fc0d69341030507fe39c858d05d204aa0fccf851aa6427c6e6955483ef3104548836283e31b8446241d997a231042d68f8503b22b3c1a88c910e0e0d0c45492bd22ea2d920eccc411aa616b47c281b1026e07c47d581e9192207644228f9083e3354c62081371f0a07c445488411f2107c63838c9103d233347c887ff07c907a651282a083bb061c1598d9a8043310480c8139026614bc2c48ccd06861c1c7c28a2100422f4413c94d705f234c40c3958919ea565480792ff0b2a0ecc124842905a1074609790191aa507360d0841f2db505de1d2908b152d04a6345858b025104b68ed91d50aba42ea092c12d00e1037e1d28e4481331c647f6401797d6005c65e80990d7a037c589409997d6005c65e90d51625005e65f8beb0dc202646548b13002e32ec2888125022319a40384017814a2c4c04c8ca917d6044465f870302ee004c00b804b14fe01c4242856b0cd210b45c6833704ea46c48e1860d2261049608887032ab21a3c3488a45004902665f58b13013229fc65f8703024902663438cbf0222060404c8b8d1f52311a092c0a5002f04dc00b4089a67e1f8c13480888223000c6604017802e32f41c68f350846311c81581250fb609a45c686bb208655c40888cc08397004c02540b58e0602d2007c00f039502be00780ae8393003c12641c1801e12c2093c00f024d06fe00789ca8377003c7b441ad801e5bc20d2c00f1ba905fe00789ee82fb003ca0b4179801e09620b8c00f04bd05ae00788b282cb003c4684161801e297a0abc00f11ed055600796a682a7003c95a4151801e49620a5c00f2831051e0078d9c827b003c914413b801e3ef2095c00f11b904a6007929c8243003cadb411d801e098208dc00f083504660078414822b003c38f410d801e1b5a083c09b14d22f94b1b8c2c817b003c1a483510162302c05e40fd8d821c0c2868cd11d2e0d5207bc587009502ee8f382ab1d99014e53380708097014c05d804b0e6e03dc4758379078e03f405d804b00a6041c5028214820f02ec025837900a60eac39b80f70da223ac78381070dc202ec025962b0c8e1cdc2558070820f014c05d804b12ba085207ec74d02a62e742b583c481ef014c025823300a602ec02583790e6e0f1c47583ab07fe101407b858f136e08dca3240f7809602ec0948c2f11d61b84640962b0c8e09cc038404b80962c5407b8129198903de02580bb2632330c5f686e100a62e6c62481c501fa2e3a025c0f7009630c40948c2f023602ea025c0f7020e2bd432986910d4e227c441804b0f5e308a083c50d01ef04a407b40f98ca201c207bc0bb263203e407b80bb07ba1cbc0f88107066e0dec08d8bc3176a38ec1b44107817607c4029811b03023c0c37080fd1ae201046948b551ab2194c40e40fd8176014c08d8111030202ec0f8872f06f646cc7838647095503e607b80bb00a62f046e1872f03e234ac0fc8d5b19023ca401c40e38692038a07bc0bb05a61b841ee83370e5e46cc1bd86471c0e506a071c2750dc21f0205dc003017503863b182c8817735f45ac8b4b017634b4b6b889d1e4a012a068c11d071102ee6a3804b00a602ec0c08bd31af102ee05d80d106a2014a068c04b1aea14546a38b4b00a63dbc2fc8d790dde332405fd25d213e205c99e40bb801e1cc405d8c8500a649645e3825b186902ee0078053047245bc6bc40b38a1e01c2029c0030166357c56280531a8e415c09b8dcf25ae1b04aaf40538006014c98c8c3481674c640294061886201c2029c0b300c2014c05d8bed150231240018cc9022a04dc80c8cb88177) (q (ReplayFast.packedGroup 6 0x68e0d18238870302cc12b4009825e554433e83ab0476163439c800907d215ba17ec4fb066103fe112821504ea02da004c405022a03fc17e800886df47c42ae90be86d3008c8f9436589ea51521b0c58b1ce9021e043835f24ba021c1d8899686bf1c140e5419183961c14398868f13161caa043c96501e65b9404d403b81e60d7412b850d007601f411480872af100ee03e822901e600ec1158fcb0ffa072c274809a80770d7403e822900763f2c43582572b56041e0e58627013500ee1ae825700fa08a40798189020e089428683a90e660a4424292b310ae222cad1806f0f6201fc0c8803a820f01f41148707118a4b14083435d80fa08a438380f3118a4b141ae817f01ee08940c496ef2a150d7603e822906ba03cc7e587fd013613a4115435d80fa08a438380f30522162c39881cb025208ac13285331b2e16444cb896313ca0ec4479842a80e311ec038435b88ce01c21abc46d00e10d1e235807080eb01d4038434588e201c219fc47300e10cee2138070867314540384335889e01c2199c5590a7d0cc62ac8496835715640d5432f8ab24b7a025c57d00950cb62bf804a8653160402543238b06012a18ec57900950c6e2b9804a8633124402543178b4e012a188c57700950c3e2b4804a861b15d402541a18342012a166c5890095007e00f8eba8023060c0084055965601520b4c169059906be23e81ae8393104c4934193a6321c82093c7390325045e1a6812680fb0e944b280e1034a026c03e81c90456089408b80f304364134882411781c201f411289651c0204bcb76826480fb012c1128e77074a03840d2809b04ca164c14380f3022e21ac2d893bf0a0a084403e94d7090204bc76e430b84364b42070c257061620fc070430b81da227410ecf2500e10386132822516ae01c2043c53304c901ae73b94be808701ac3478a4d00d6004c34a869305a60b2411487070136127413d822b1cee1c24922893f100a010c92e96e507ca0ed410e80e080d70b4c164801304521c1c73b822501da01ac043802104ae1a1c92295550a7a09a4323966900dd0c1637088890ffa13a415042fb8492090c48d84e30a310bde09b825a85eb196c03842f383ae2b5c7f383f285e31c7426590c906150bbe87b86f922190bae04d800103ae0d8a174d25d149d087e10f80fc834b1a2c0d242e5a4ba0922001c0032d7900860018020820f000c08342db80060b6a042c0030109068e00181a2844f000c113401d8006007216bc003160501be001806e85a3000c62a42c9800652c2163c00318e10af60018aaa856b000c7b242ab80063e2a145c00305150a86001970a8533000c8394291800625c213dc00312d509e6001890684e7000c486426f80062512133c0031a7d09960018c2c84c3000c627425f8006332a12dc0031a4509660018ba884af000c609424d8006349a124c0031955090e0018d2e8483000c4e942398006292a11bc003159108ce0018a5c8457000c5fb422980062f92112c003184108660018b60842b000c5d941ff80062f3a0fbc003172507c60018c6883c7000c5c341cf800631da0dec003131106be0018a8a8353000c53b419780062c320b3c0031679055e0018bbc828b000c5a9410380062de207ec00315cd03ce0018a6881db000c57f40df80062c7a062c003157502de0018b48815f000c55840ad800627a2044c8a9118a4af4997808880db000c056916f0041004e001806d015e334405b8c95202e000c07980af19a203b405b8c950746004c39983490352040a05bc0030189004e0018013015e3344399806d01fa02dc06f8c9481fb000c0578cd100da02dc1668c9481bf037c0b48e6881e7000c5b481cf01e6361400180af19a228c407e82a1192903f60018013009602bc668873300da2b4c286837f267e06243eb8899258a35040de40f38006008403685ad004d02be001806d15a602bc6c2821b07ba143437096e519b203f2057c0030026012c28681451ade14cc0368ad307a629ec34789970b2246ec1a486e1019a2f5c05780f30e3619640108187074228641598f04819b0f4c53d89630e62004c1a495e101be033491c8157192d05160018c95018b14340368d5719b240646b740b78006004c02587310a1a01b456981671aad01b6001806d19a214341128c9506863e2caca81e3018901b600180b71b0a051469a850d044a32547c586e100d905160018733044a325428686ef02a200845eb827f06c502de00181ff042a334437781f7002608940f88145016e065c0d741f18006004c10a8cd1075607c4398822501a62e7407f803a842b078c0ff41f1800607fc11d81f083ff000c1128c950a1a07dc5eb802104fe4cfc95e80030a1a08947c58e8883ef000c009804b0e6214341128c9506863e2c51881f7038600847b88d6f00de14cc86b41f199a2078e0f8804b044a078a0f8c0030a1a302c64a81ff076208540018c951f16004c6c2850d0dc2060469a88cb0a2221bc0f8872d0d1e0ad20f8c003002641ac6c241e3800608a40c08d35192a3e2c0f88d850a1a1b8446585111e6a222442c812f113a074410c88cb10620eb40c381e305f2025c10894950aba4b42114c003192a143410acbd7038a2da20f8c0030a1a1b8400987310386012c5eb925d1e6a22240f88709076204bc3fe92c50faa0f9410a8211030e0e048a681da844b) (ReplayFast.packedGroup 6 0xeb41d48b972d7604ec02b931903ea191436983f900f636b4a3483b11f6e06bc1ef87fd0fb20b8cb6b944b1599080e461817a803f10fc345801f02750326742843f0d1608043888735003e0322100c6fd0c7a1c4400f87ac83eb396421f868b054643240fa962b0dfa1c4454b41f59d0a396421f90c911365aec34596ff02763fdc02b8c450606230c0bd836b1b6907a621f928d08ba103c0f4413ba63203262228413087e1a2cb7f85f102763af41788e851206432444d874306521c143238b9708460324347955922220ce402040c9882605546da4099887e1a2c1bd931921923a1438e858f01ee132c04c8eef2d7607d49ab8e99019251540bd8f7d1faa0d9c00f814a83eb10fc34588eb188a007cb7e411f823e3b3c011819ba3ca42f42ae91de80bb4c64100843f0982438c2628e5f0a0a2e5c211837b04ba4ac4931805d03ea4aec5748e2f0336232c0a6884505cd07d69588b970c621134876814d18b60bac2c88b85267907860f0834506ae3b420f0c3691dad07460e88ecb0046474a0e8c35b008a3b320dcc0af014a0c0402041b784b604dc48d41ab867207fa0cfc6910025066e6d28263059d06468eb8ed1068e478204ec09d066e36ec4f5407fab7e072c24e868f0e621b841bf8013090a53a453d8f8905fa0ec419b96b3230e0adc0fb40798bea01e2021c2250bea040c1bf82910086162c0e5873105320644115800900561ec40cd83cb00fe07d41b082650b22558c41e92c52dd2061c0c4881f01e50646081837f0086072c36e8707118a22040c885910cb2209c0c38481033e1a3c0d58d972b3e03ca0d5c5a30b4a1cc41488b3701d506461bf80430dba06440cfcca10025018e081837f0086067c03787311cb60a441648f890356018c1d741ab8bd61a1c0e5858b06fe0a440cd86ef001207d407980b9035606247da419f86fe39dc00982c9033d06960918224834308ac07980870b220c2a0ced06b046d06660d48137039d0616a228563031202ba0aec2cd0e0a39dc3848805115e1d3c387819902ba02947d783de82bb0b3438281851cee2314962815d1c42004a0ccc58d059a1c1473b88c5258a05740c281990a2201020ccd445093e44420c2c58d059a1c1473b88af0e9e163c12b8249056a07420c1c0d12221057638785910e520ec473b858d059a1c140ae859324ba097a0aec265069e005a099c25902ce095c7d481f082530ce475440db8a4e163411d968d297a24ea036c70d001a01b2061c00d01b609641d380b10186382401440db8692003406180db00de02c408180290dc24a3c29680e783960f4c4cb91770025036e058861b0539030e006868c817b0e9c0d680b186a200361d3800d138a0acc89981a1030e004c073868f1e8a1644061400d938a0b1416182b3074e0d241e980db0d1602c42c781a5017a003c006820c824b023c66f40c381863e3412d4109859a0c5c117400dadba036c0108013001a3f34396400d82a20424683800d033a18940f04109821215c208dc0d728a9039e06d80211d1a004a06dc3a700fa060409480e701b6046c1a48fd5138a3d140cc82b3024a01bc8218cd3023257547a041258d1e1b8429e8012823f0dbc8f5411b874e1a240d6811b2ca2422a08dc28505060e9c09480e701b61a240d68181023e17ac1a4913307a63d140ce893502c2046cb3a8521056a155c1478125276247ba08fc2830252039c15283a706923f544e283d307d60dd438782ed02b9036e34480cf01b62dd4761833c81cf0e9c34480e7084616440d6807d0dc2004c0c0811f2222096a08fc703090a53f4998804081cf060417e83a70d1206b403e801301ce04cc24280d709fe13d408f806f20864c5415a8eed24220d1c90d40e7874e1a240d6818100fa1b84009870301ce1a4403785eb2cea0ad432394be82670e9c34481ad07a25152094c1a10a31047e34887031302047a073c18102ce044403e8703014501d61cf824880d71c0c009403fa55e0512015c03f025200ac1448d1f27260524526403f80421924035807500de0024101803e80eb01bc2ef800902ce072c05b8531060d01aeadf8009004201bc324802b29a621dc44e890f07021aaa01fc1831cee00ea01bd0d50041002600482df1cee00fc03a803702520bdc01d4037807e002416f81a3047e1ce416b806b026e09d401b80e705c100de16f8075007e01ac09b825b0b1600dc133800903460b5c088823f0e72025c0dc81b7026614142eb8591030a2154b7481ca830b09d495e87bd109a45d415880232c9d04ce13a8111026616f488d90d32872446c431867882671ce41e4872880d70b7c11282650a5e01d412b835f001201ac80785050b16108c030804506b6008479086871d8a218ca438b7126564a3475f406b85be0d7c00481a3022201aa073c7cf257a2124a6381ce80eb0b7c73b80090166068c08881cb0e0a52fa01fc1cb00120b7c07980af027204cc13c81a30222039c48d812905ae09d454681a9298e00fc3ee87df00ea1efc3e88845055e0b8416c8253049e028419d812785961d82073c705015e039c062412381a2403a01bc00905be068c088812f024609cc1bb82df047e1ce40c280370cf2049c38e89a30526176a093c739080a049c9e794610e324b9a091c009047e04bc1bb9581030a36fc7db8091024651a410283a32d26049a01bc0370309)))) (q (q (ReplayFast.packedGroup 6 0x840f4806d055500de0e78e7703c60aac114849d111249743fe83e5006e07b445787d113aa49141708139062603c405083bb0fde1d8202dc15b00b608ac03c87071cee232c42288890ffa0894553812f25ae099203cc07900c6008202dc3631cee01fc03e80830e2209a43838e7700b609fc92e802107621c9c34795550c8e1864b34814f069a2c0202dce770e0e22243fe80830e2201fc07e83df02220ec45b7805a810739dc38388890ffa01fc0ae81ad010602140ff8e7703561c1c05f40859e6a04bc1f2821103be061c0ca8012810739dc03f807d80fa07da03fc707011101b603680bc80e31cc4041403784ea065a015d33f03320d62014d2af103600da00ec73302410046006858b0e6204840b4868700550036070807f00e202bc008800d0e0e00a40428e77118a4cbc45492bd003a1cccac4876b0b221ca41d881d280e3004400687070b5a00a403f80850a2239dc444886b003a1ccc2978dcf033a1c943478070810b096c0db96ec80ff0a5400e40299cee0044006826704ca09342888029002501c600885110156003201dc233038a08e201bc33501f201c200ec00d0e0e004473b88cb10de007412b8037044a06940ae818301a214b408381d9266100760068e77002216b415a8013003a00a438383430fb604bc0528e77115e1d3c417876b07c60844057815d007608541d682f903ca061c04b92ff1bca525201dc7071cee22a495e933f05a603fa014c707118a4cbc4548841115e20bc0c180d10ed656247e18a1d266212b4957900f03de03c42c881390902120c2cd852d10be0c8c3b181872d72027a00ec7071cee52fc0888166802b0bd4628401180220054009801d00423e1400680290396121438388c51f4e4b1434781f48053003412b808b02cd0076398800d0386007412b81b71e69007639881c303960034009801d00de39dc01d85eb0d121c1c4578f17105e185c21180b327a900760e58485001a1c1c34895a3111620b445780f30d62233200ac09b001a20b43a78243043a0862008c00d06fe004400e800d0026005403f8259105a3cd4417812f039612143708299058e45fc11a818703b6025c014407f802a072c3988013001a0adc3708707105a184c97f8e290e121f4444587fd07621f845b792470d060904124848707660b741f2827d10d9005611581cb0026095c242800d06fe0b2439887071cee244477a925c8023004c0068011013607fc7d482188023003400981cb002a0adc03f8257002203cc0c48f8c8023004c00682b703960dfc2c6823b0022021444a87d505ba025c0dc40858396004c03f8257090a003415b873306fe126c923806f0d1e1ec453d8f89066246341f4918680ff003415b800903960dfc3f183fd0fba0ec44458a7b0d1e491c09940158012072c006810304b209bc03f87e3090a1f743eb801511164b14119867f0756163411d86c30abe15942c8818701b501e603c822a80fb071406f4075862e073201bc1a104ad00a605984a8801b003401b807d04b2095c0b380290e0a1b040e591750162090c3ec891b0ffa13a403a402980fa0964014839f04920e9c0b380e304ad00a603e82570dc209640b382d112360e7c014824905ca067c92296e5076201bc15982430692265c9478db720f901f61cf807d018602f405883a70e1a004c0e58085013a39dc05881cb04ca14cc073409d8e061b84744827511964af41a9924510b21b1c1a09034810b1c0c07680df028a1b8492e85331a82494a03ec33707a601f404e810304560994076827b01e60214135806b019a026c0d0821b0c85033603581cb14f6265c299868f0b22033435793e30025033692e8f73213e196492985130a0e1f0a04ec07d07a61b8404e827501be051411c806b2dca3dcc10c82b30396265c83e85330b22061c32c409d81fa01ac37088af0e9e087203ec33700fa37bc6f6809d13aa0b1c19b8def1bda22bc3a789eb043a08e204ec10313d603ca03ec3d300520cdc09f892100de01f408180f3010a36e404e407d8dc201f407e809d047101f6329807d03ee08cc06681cb14f61c1434780a2819b07fc145881280fb194c370809d033e1c1436081cb06a601f411b4037801a07c411481e3032e09d401b806f0ca603340cfc6530dc2067caaa40cd8e0a1b040e58353000201f614b87dc806f065c11482ab006e08a40f181970dc20aac38487e122ea1b1445782750fa20b8444588cb10b2004c2f5807d0942144433f80010d1e07d40e5407d855608a40f1819704ea01f421180cc83735a34732832e819b08a40f1819704ea1b844f588af0e12089ca5f80cd03521f44402812f0c8e09840ae82e107ca184404b82110e360792066c2290dc222bc3a795bf0d5101f6155801304521b8446588af248a20c43a78de5094d00360098703001a07c411486e1115e1d3c10e8196801b2a14006807d0dc2004c38180cd0396232c457886f0e9e06e400181b7060a14440ce8f2d1e8906e61d2912f056614640c383d3001a01f4370870303961c243f088cb10de211417d87db037233cc3628e510d1e39b4251849f0e5a392c0ce40cd80fa1b8400680130e0603340ee8485036e0bea0eec3a50a32077489740cd801a03320fac7310e4a0a6496341e9a1aa065a09dc0f702fd0326138945480f7083ca2a401f83d210fc3458aef1d0a08040649279003e) (q (ReplayFast.packedGroup 6 0x64c00140ab804e4eea052c0271d31028e6e180028143375c001409f9776000a04ec027109d02666fc8002812f3cdc001408b804e06ba044c02701b1021e01388fe810b009c56b4083ae06000a040c0272ccd01fe9b1800280fb5774001407b804e592a03cd409000501d690f800280e343b4001406d9efa000a034c02726a9019e6da800280b7009c1d740598e5e000a027c027067901260138336808f009c58b404184aa016409e82b8807f369c001403d808e28f2014c37b0005009609e9704802f009c00b4011804e004474c91a0802300a4012803f0022118c8f0803d032218340f0403d807a468201fc029000e019c01291ef21922a8c14491d725360b4c8f080530812058c0b78dbf02ea013c83a900b1ef643e414681130092380c1228126805300940148003018e58f433786332192014a014c003018e58f4a9680e908c619cc3068052804b000c013805b041200948d08e9908c6478401e81d503c200a4003403d804e0cdc1698dbf00da3dea014c003004e016c10491a11d32118c8f08069029247d427683370d124d5c8a09667063e54f41408ea31da24d5454b82a5231e05dc7bd803d21f20eb401792ab062a069c24e886d217d0096001805b0412384c70b8029004a03e46e28b508053000c02d820900e21a248f78555007e01045ae83350052478421180c0807f009c0388e17007e2bec58d8b45049614bc523818102462ce2038c027066e468201fc03f0005016e001914123de155402d81d71c26385c0388591267901c60018e131c2e1cbc95887250c8e1a3caac4051864a23540288e852dfe1c6c4818fc880b7016c8d0406fa562000a02dc05b1ef6009c00181e72775016e00182d3228247bc0368ed100b60ab40ea91f3000e1bdc33986330c62064421f80990d1604ac00f405b80b61274451406da3de058c0b7817520ea05b4805406b80061cbc75a81f30e4a1c9c22d807a80cb181409e4047804e000c052931900820ce40234063a632000a013c00306f2009a02ac35b20110026004832c807744f489d83471d4d00de30280b8804f009c01b82890b7600ec03287071be62dac13a827f161100de0318002804f000c02a8003004e0ce4958864700d6385c01b406b8006009c19c92b10c8e4c6428b8e07006d019600180272562191c19c803780761b8401b40278006009c031c3a90e6e01941e483fe804f000c98c85bb000200ec14a80412562009c0318f3300d6295c5e68bcb0bc6577c3eb8081176d01ae00192b1052a4c642dd80010076009c0318f33068601040358ac716be09d44238d6280d7000c98c85bb000200ec14a804100064c647d48b5d14861a442f1813701c9018e01d8bc91afe3ea45ad4027800600ec1a186472632009c78993c315c10186001921f201e4444296807480b710fc39e91d6808736fc9c6403f866a3cdc8f0403b80064c641be92b10c8e026cad58591025100deaac8661267900ae7318023201100860118ea6803b390c0014009801204b2009d275282a014a008c0030cde37e4116965c801b03dc194400b800e02ec756884f03c1002676783470335000e0048003044a39dc01b800d005608a4005806d0d1e0994079801101360a1c07b801d0d0e004c0108af9187d00ae0318043004100260018037001a05fc73b858f06b9000e01b8009000600ac0f183a9037a327a015c037150a01ac00486e129720182004c06b00120b4c07f8003039e1b8401b901f248900260098703001200fc370803701ea22bc42287d10056068c13a901f05b100ae4ea827525ae0512004c2d3000600fc3708199044d000e3708707068600ac38487e106aa00fc01b8009000500ae01f87070dc22314962805b0b2200dc006803b0276061438487e1119621141bf83dd0532365c2b080af04f203140c5818d25ae4abcac1933d25da04e420587a7058200ac136823880c300fc10a82d725ae055a01dc03f007600fc37087070e121f841a1837f00563ecc07f405bab5600da01fc6e1006e003439986ef02a2008400985e1007e022c10f403f806e0034377806d0e6605440f1801300420af49e1403780261c0c01f822504ca5bb403e80130e0600dc01f80f3044a39dc132852f010e1644b6b87fd2dca0f9404d81b30cb2072a01fce7700261c0c38487e1001a00fc2ee86c30d8a1784010868700b60d4c134929880b70034009803f0bc2008434385e300de17a42f386c5006e39dc381807d0e121f84b6b87fd015a02bc030813100f20d4c09a82c104d259a432380a3297e49741f2821305a900fe01b80130e0600fc057806100b60c14020405b806e00fc0578e7700261c0c38487ed03960a6402d81cf016a2f7202dce770e62004c38183d316de016c05b4061806e02bc73b80130e0601f4b6b87fd001a275479a81cf01fe13a40388040807f004c381803f0d8e14bc3ed8037026e031200ac061002900fe01b807f026e39dc009870300fa2314062803f035202040378e77002604dc13996d7113a21ac3fe800d05b60f7c11983b10552020a01fc1371cee004c381803711962114b6b889d10d60f4c01f8083846e0ce41288111047100fe1e980130e061cc45b79555007e427a03fc0130e06230203ec0370542029400b80130e065bb203cc21707c900fe19f8111007d016e0889554806f003403681b100b608a413080370302) (ReplayFast.packedGroup 6 0x9e037946f00e1006e0038e852dfe10fc2118059016e009c07b801b00ea01e418b81cd07a601c436a81b5034e1a7484e81bf00ae05449c9814d170a00b40308038805b01bc3238b7e803702dc0038e8500b2006c0168fd5034d00b600d8007087e3a1401380f7016e00b400980a0805b001c21f80b70012006c03e80eb014e01640a88e85004e03dc671841109722b7c08a81c70189006e003843f1d0a009c186801a804f02dc19780ad2d11006e00380b71d0a10fc03780f70622006c05d80130c5a2ba40d3401b8622001c21f80f7016e3a1403781f92cfa19cc009c059000e10fc0a8800900fe453c001804901d6244cabe80a70e36043c0b7823c8013001c00d802d088a002404780930122001c03780632b0e1a1c30680b50b1e57ac01b814d01123edc4714009805a006c220800780c6001c0478095019e0374739852900222fe419c89c8800f01bc02c808307b60f640048097016218ac319845b013200c420c817d1b2a2a8c0078007025e004c0fd810502f5004e0418009012e01bc31980b1083218ac0be802707b60f6422d80590062365404c8aa3001e4a34031801301f6021a013c3d301d9004e04183db07b201bc00480970c6602c422d805900621064315817d1b2a0264551800f000e04bc75a8071251a018c95d817b24ee1344023400f80c636fc08080ab10964aec008817b0536029cb82400780b201fc004809700de02c40418099154618cc00384190c5605f475a928d001e01240748ff5029a05bc02892bb22522eb415f400f80b2002404b806f0162116c04183d301322a8c6ca8eb500e21064315817d251a018c03583d90762003c0fd801d020a05ec00884d1250201dc15d83ad01de0422007c3d907a606ea004c08307b6018c01f80530076003c06b800906ca0282004c009007e014c00781010216035c01d8063003a148404183d300de03dc05080130082009c26b404180b201fc0e0831906360c4402d81db0282056406f401381ee0f641e9946706060c6c0b84009807e014c00781010011003e01d803f00a6020c0318d9500260112004c083007e00ec004806f0176181c03180530a42009c1ec952d1a1e0f4c0209303001d01061ec952d1a1e01fc970804d02b20102004c3d92a5a343c02983d307b6018c03f815f015e08c40708008809b0f4c02c817b02fa0ccc07b811509ae016c18e81da801f01bc3038063003a148473d8f6d014657ac0a1800f015e3cf201dc063007e014c00e852103a2020c1ec83d300fe016404c803b02b2057c02682892606028ca34805505fe3edc04583b100de191ca0e40558d16016418484c702290136041803f00c6014c00e803b06d6016404c8b9703a20f4c0378647257638bca5f403b80b2026403180530a420f4c1d8805500be00ec012804d010900960378c0d00c6148405180af01da05ec012830280bf016404c828915421a2c08a80ed098e57aa02ac06f181a016404c806300a614842788edb02f604f402a8289014624ba02ac05300c63a1c01d805180b202645cb83d3076203b4181814d010a2e1492e403f81060f4c1d8807f00c6016400c816302de05d40088dbf010200fc04c8b9701e6015402880ed060605345c280c3017a039202ac3d300c603b4043403f80fe058c04183d307b6018c05d81731b7e020406c807100aa4c5408d803e80ab018c02c80cb0c2e3e24078403f81b201c46df807f00c60064008816f00aa05d40b1803f00be0dc42108319048e010c07340d980fe058c0b980bb01060f6406c83710696038c06b86a081c736fc1e98063262a038a06cd4e30d41020e03f806f00ce3ad406c80f500a6058c04181fd023a027a07ac06300b2088464b40d980fe01bc0338eb500c618c41b9816300a6007403780671d6a467c8ce83471d7102760378c0d02e5015602a9006808b13dc038402f805e051c3c981168047001c15380d9013a0044011804501b64a6c9f98aa32275036e02990c92279027606c809d0a4214a495d81011546432411180da81b3029495d90c9233a01141a3801109e6467a004c05324ee148453c858f039a0cbc004408786060362040c081010e0c8404140f380fe2a8c02f40f18d0e0362076ce5906e20e441b940e987f227f41b981f902a5030e83790071eea51fc87a40bf8046467a059c0bf0022030c05980231daa1954b678e4c816747947bb85af2d9d0196059806481cf2d8c06840e586b644f2071c6170196519434394fb01b10386195952d13f901060b98179008227f206fc8f102c9012e02580f7087d01ce08f832280330064039807081b7467c1a3919c81b3148400880b3029a019619c8ba480174a04230800b01b6019409e80530c06027406c40db925e5aec95d809d00a503667568277257502ee339806e808f0a6c29080108003018c00080470e0e02e2027c0bb009d005e03180591112403c44e852f002e2d3419c8fae81a700cc0178333061e0c6c26a40d186722a52062c049021d030e32380c300460312066c0d701a60354092944880bb4aec14d4037a50200dc49340278d0e19ca00bcb4d002e3f9c51f400b804e002a001c05d0005031e01382e8818b0bbc00140c39d36000a060c027040502feb1e8002803f007c00140bd804e0bca05dc1e7000502e6a0d8002816f081c00140b5804e553a058c1f3000502be0138dda815b))) (q (ReplayFast.packedGroup 5 0x12405f80491d71001603780070006016400480990002027c955829f2a7a18340318011098a0074181814d192e0dac0028591100205ec097800b01363a0c5b9400b800e01bc004800300b20264000809f255654f400884c50c1a018c00e8303029a0a7c64b83d3170a191c37094be800b01c427b80a080030164001809900de001c302802f001218240318001166e01c4002801d0156002c69c843d087604340698034801700240318005003a0044037800300b2000459b8069015601240039461009e02647e38ae90c0a00bc304860d25560a6c19380cd01a2069c0058620800b2ba4037800700061834004806300fe001400c81631b7e00441b880ed029a34e47fb8064800b2ba4031800700de0024001805901321814017860d08464aec5788e2f008e34e421e843b006a47147c480a3002d0006574800700de000c30680590132191c002800d01ae13dca2f801125762bc419c8000801b0164001809900de0014003860d0012018c05086a10e460354110836d28be004469c805c800b02940a440038012001c031805900fe2e5cb7f801b004e000c0ac800f002602ec8a7802115d200140fd801d0156076c7db8011001a01b4508808b00560c9c00a80231d923a2c0c78eb6802b01bc3238e2f017100360048063000a00740088007087e01ec02c80bb229e02ac024802703f65bfc001802115d2003c03f8159093a0d9c08c929b00560c9c178801f0e4602ca002c0072dfe000c0108ae90026003c02c92bb000a0d9c0a58057064e38bc181814d15c6005456e4005800e5bfc001802100b2082c00480270176453c075800f00363a1421f806300fe01b49a1815f019200346718005021d0086037828f06d6019a009c0590006082c00d80071d0a5bfc21f800900c6058452886d506ce0034064806c801f000c0b1807e8007001cb7f806f0006019c14783728007009c0048d9507a60f6c1d880590176453c00390c900363a14b7f8b9700de01fc9f9801300e24274147800f13fa012c3828021082200b40018ff728c2010c046814d018d000e00380bb2dfe01bc038828f13fa008420890c900360024031807300060074012402d804e006c031807f02ea3b6c0394021804e006c0038063124e18d456f80731db605ea009c007004e4fcc03183d307b60ec404e90c901765bfc5cb843f00b21c8ca2a815501ee072420981b50636004c56f8057018205ec193801f24ee05340088b85017a008406d4027800e3a1403c80271422140c18b80bb005a02740aa8413066500b600380bb01ae517c05290c9004e0c5c382807f00f2006c7428b970846057c1b581eb257656a400bc0170079) (q (ReplayFast.packedGroup 2 0x1c00180990c0a18240178001013e00cc08e92ab000a00646df8333001d0016003806f0012000c02c80990002027c955829f023a0d2c0198605005e182448b833301ee0014282800b0146003c0b581a70019003e07b84d501a601d4050400d81ee12ec054832d062e03aa005c00500b2000c04c800725c6) (ReplayFast.packedGroup 0 0x5201bc031805900fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38224 : (runProg 6 (evenMask 217) (s38224,get4 s38224 0) p38224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h44 h46 h54 h56 h64 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38224 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R (R Z7124 u24 24) u44 44),(R u1 Z4 1)⟩,⟨(R u71 Z739 71),Z4622,Z7769,(R u71 Z739 71)⟩,⟨Z1656,(R (R Z5356 u90 90) u100 100),Z1656,Z1656⟩,⟨(R Z2586 u54 54),Z6418,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u76 Z178 76),Z3784,(R Z7268 u44 44),(R u76 Z178 76)⟩,⟨Z887,Z4983,Z887,Z887⟩,⟨Z1871,Z5560,Z1871,Z1871⟩,⟨(R Z2741 u54 54),Z6759,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z364 71),Z4095,Z7456,(R u71 Z364 71)⟩,⟨Z1121,(R (R Z5103 u84 84) u100 100),Z1121,Z1121⟩,⟨(R u71 Z2022 71),(R Z5682 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3121 u123 123),Z6886,(R Z3121 u123 123),(R Z3121 u123 123)⟩⟩,⟨⟨(R u76 Z596 76),Z4403,(R (R Z7633 u24 24) u28 28),(R u76 Z596 76)⟩,⟨Z1461,Z5228,Z1461,Z1461⟩,⟨(R Z2346 u125 125),Z5841,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3424,(R Z6999 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3661,Z7153,(R u65 Z23 65)⟩,⟨(R Z780 u12 12),Z4685,(R Z7828 u44 44),(R Z780 u12 12)⟩,⟨Z1706,(R (R Z5380 u90 90) u106 106),Z1706,Z1706⟩,⟨Z2623,Z6611,Z2623,Z2623⟩⟩,⟨⟨Z269,Z3829,Z7300,Z269⟩,⟨(R u91 Z958 91),Z5005,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1928,(R Z5592 u100 100),Z1928,Z1928⟩,⟨(R (R Z2874 u117 117) u120 120),Z6793,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4158 u84 84),(R Z7485 u44 44),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R (R Z5127 u84 84) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5713 u106 106) u117 117),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u127 Z3247 127),Z6910,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z635,(R (R Z4476 u100 100) u106 106),(R (R Z7692 u24 24) u28 28),Z635⟩,⟨(R Z1499 u125 125),(R (R Z5254 u100 100) u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2431,Z6002,Z2431,Z2431⟩,⟨Z3458,Z7030,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,Z7179,(R u1 Z40 1)⟩,⟨Z804,(R Z4913 u84 84),Z804,Z804⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5406 u90 90),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z2663 u123 123),Z6714,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z306 7),Z3866,(R Z7359 u28 28),(R u7 Z306 7)⟩,⟨Z1049,Z5031,Z1049,Z1049⟩,⟨Z1961,(R Z5623 u107 107),Z1961,Z1961⟩,⟨(R u57 Z2944 57),(R Z6833 u24 24),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4235,(R Z7526 u28 28),(R u76 Z477 76)⟩,⟨Z1235,(R (R Z5150 u84 84) u106 106),Z1235,Z1235⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5761 u106 106),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3321,Z6939,Z3321,Z3321⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4506 u100 100),(R Z7718 u24 24),(R (R Z678 u30 30) u46 46)⟩,⟨Z1582,Z5286,Z1582,Z1582⟩,⟨Z2487,Z6094,Z2487,Z2487⟩,⟨Z3517,Z7065,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3753,(R (R Z7238 u24 24) u28 28),Z88⟩,⟨(R u65 Z853 65),(R Z4944 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5530 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2681,(R Z6737 u24 24),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z328 71),Z4055,(R Z7423 u24 24),(R u71 Z328 71)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5066 u84 84),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5661 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6861,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4291 u90 90),(R Z7590 u28 28),(R u76 Z580 76)⟩,⟨(R u91 Z1373 91),(R Z5176 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2318 u46 46),(R Z5797 u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩,⟨⟨Z702,(R Z4566 u106 106),(R Z7749 u28 28),Z702⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5334 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6271,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z7093,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z7130 u28 28),(R u1 Z9 1)⟩,⟨(R u71 Z746 71),Z4631,(R Z7787 u44 44),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R (R Z5361 u90 90) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,(R Z6502 u24 24),Z2598,Z2598⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3795,Z7275,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4987 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,Z5567,Z1893,Z1893⟩,⟨(R u126 Z2816 126),Z6764,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4114,Z7467,(R u71 Z368 71)⟩,⟨Z1126,(R Z5109 u84 84),Z1126,Z1126⟩,⟨(R u56 Z2036 56),(R Z5688 u100 100),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z6890 u24 24),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z609,Z4416,(R (R Z7639 u24 24) u44 44),Z609⟩,⟨(R Z1472 u30 30),(R Z5235 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2384 126),(R Z5858 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,Z7009,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z7157,(R u65 Z28 65)⟩,⟨Z788,Z4703,(R Z7843 u44 44),Z788⟩,⟨Z1717,(R (R Z5385 u90 90) u107 107),Z1717,Z1717⟩,⟨Z2640,(R Z6638 u44 44),Z2640,Z2640⟩⟩,⟨⟨Z289,Z3833,(R Z7322 u28 28),Z289⟩,⟨Z974,(R (R Z5012 u106 106) u107 107),Z974,Z974⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5599 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),Z6801,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4171 u84 84),(R Z7502 u28 28),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R (R Z5131 u84 84) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2081 u100 100) u120 120),Z5725,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z6919,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z647,(R Z4483 u100 100),(R (R Z7696 u24 24) u28 28),Z647⟩,⟨(R u126 Z1541 126),Z5266,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2443 127),Z6022,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3472,Z7046,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,Z7186,(R u1 Z44 1)⟩,⟨(R u1 Z817 1),(R (R Z4917 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z5513,Z1765,Z1765⟩,⟨(R u56 Z2667 56),Z6719,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z315 7),Z3875,Z7377,(R u7 Z315 7)⟩,⟨Z1070,Z5040,Z1070,Z1070⟩,⟨Z1966,Z5630,Z1966,Z1966⟩,⟨(R u57 Z2948 57),(R Z6839 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4259 u90 90),(R Z7548 u44 44),(R Z515 u12 12)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5155 u84 84) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2204,(R Z5768 u106 106),Z2204,Z2204⟩,⟨Z3326,(R Z6948 u24 24),Z3326,Z3326⟩⟩,⟨⟨Z683,Z4528,(R (R Z7727 u24 24) u44 44),Z683⟩,⟨(R u127 (R u91 Z1586 91) 127),Z5292,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨Z2495,Z6138,Z2495,Z2495⟩,⟨Z3524,(R Z7072 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3758,(R (R Z7244 u24 24) u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,(R Z4950 u90 90),Z864,Z864⟩,⟨Z1821,Z5540,Z1821,Z1821⟩,⟨(R u56 Z2685 56),Z6741,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4071,(R Z7436 u24 24),(R u71 Z332 71)⟩,⟨Z1106,(R (R Z5074 u84 84) u90 90),Z1106,Z1106⟩,⟨(R u7 Z1993 7),(R (R Z5666 u100 100) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z6866,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4300 u90 90) u117 117),(R Z7594 u28 28),(R u76 Z584 76)⟩,⟨(R u91 Z1381 91),(R (R Z5188 u84 84) u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2322,(R Z5805 u107 107),Z2322,Z2322⟩,⟨Z3378,(R Z6985 u24 24),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),(R Z4581 u106 106),(R Z7753 u28 28),(R u7 Z707 7)⟩,⟨Z1637,(R (R Z5342 u90 90) u106 106),Z1637,Z1637⟩,⟨(R u57 Z2525 57),Z6322,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3594,Z7102,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,Z7143,(R u1 Z15 1)⟩,⟨Z758,Z4651,Z7803,Z758⟩,⟨(R u65 Z1692 65),(R (R Z5369 u90 90) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,(R Z6542 u28 28),Z2607,Z2607⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3806,(R Z7283 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4993 u100 100) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1902,Z5575,Z1902,Z1902⟩,⟨(R u56 Z2826 56),(R Z6782 u24 24),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z387,(R (R Z4127 u84 84) u90 90),Z7472,Z387⟩,⟨(R u7 Z1141 7),(R (R Z5117 u84 84) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2044 56),(R (R Z5694 u100 100) u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3203 126),Z6894,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z621,Z4451,(R (R Z7648 u28 28) u44 44),Z621⟩,⟨Z1484,Z5241,Z1484,Z1484⟩,⟨Z2401,Z5958,Z2401,Z2401⟩,⟨Z3446,Z7017,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R Z7163 u44 44),(R u65 Z32 65)⟩,⟨(R u76 Z795 76),(R Z4716 u117 117),(R Z7851 u44 44),(R u76 Z795 76)⟩,⟨Z1726,(R Z5392 u90 90),Z1726,Z1726⟩,⟨Z2646,Z6666,Z2646,Z2646⟩⟩,⟨⟨Z293,Z3854,Z7337,Z293⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5019 u106 106),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z1952,(R Z5611 u106 106),Z1952,Z1952⟩,⟨(R u57 Z2936 57),Z6813,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z446,(R Z4184 u84 84),(R Z7516 u24 24),Z446⟩,⟨Z1210,(R (R Z5136 u84 84) u100 100),Z1210,Z1210⟩,⟨(R u57 Z2089 57),Z5741,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6925,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z652,(R Z4487 u100 100),(R Z7706 u24 24),Z652⟩,⟨Z1553,(R (R Z5273 u106 106) u117 117),Z1553,Z1553⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6038,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3500,Z7054,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,Z7200,(R u65 Z65 65)⟩,⟨(R u1 Z825 1),(R Z4925 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,(R Z5521 u100 100),Z1787,Z1787⟩,⟨(R u56 Z2672 56),Z6724,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z319 71),Z3879,Z7404,(R u71 Z319 71)⟩,⟨(R Z1075 u117 117),Z5049,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1972,(R Z5648 u117 117),Z1972,Z1972⟩,⟨(R u121 Z2961 121),(R Z6843 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4271 u90 90),(R Z7568 u28 28),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u121 Z1280 121),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2212 u44 44),(R (R Z5775 u106 106) u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3337,Z6963,Z3337,Z3337⟩⟩,⟨⟨Z689,(R Z4539 u117 117),(R Z7739 u28 28),Z689⟩,⟨(R u91 Z1591 91),Z5301,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2501,Z6162,Z2501,Z2501⟩,⟨Z3531,(R Z7078 u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R Z7250 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z869,Z4972,Z869,Z869⟩,⟨Z1828,(R Z5545 u106 106),Z1828,Z1828⟩,⟨(R (R Z2714 u84 84) u120 120),Z6746,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4078,(R Z7442 u24 24),(R u7 Z336 7)⟩,⟨Z1110,(R (R (R Z5078 u84 84) u90 90) u106 106),Z1110,Z1110⟩,⟨(R u71 Z2007 71),(R (R Z5672 u100 100) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6874 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4308 u90 90),Z7609,(R u76 Z588 76)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5197 u90 90),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2330,Z5818,Z2330,Z2330⟩,⟨Z3385,(R Z6990 u24 24),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),(R Z4591 u107 107),(R Z7760 u28 28),(R u7 Z716 7)⟩,⟨Z1643,(R Z5346 u90 90),Z1643,Z1643⟩,⟨(R u121 Z2547 121),(R Z6362 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3608,Z7111,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7149,(R u65 Z19 65)⟩,⟨Z773,Z4666,(R Z7813 u44 44),Z773⟩,⟨(R u65 Z1700 65),(R (R Z5375 u90 90) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2612,(R Z6562 u28 28),Z2612,Z2612⟩⟩,⟨⟨Z262,Z3824,Z7293,Z262⟩,⟨Z940,(R Z4997 u100 100),Z940,Z940⟩,⟨(R Z1922 u117 117),(R (R Z5588 u100 100) u106 106),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2838,Z6788,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z396 1),(R Z4147 u84 84),Z7480,(R u1 Z396 1)⟩,⟨(R u7 Z1148 7),(R Z5121 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2050 56),(R (R Z5703 u100 100) u117 117),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u126 Z3207 126),Z6898,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z628,(R Z4472 u100 100),(R Z7674 u44 44),Z628⟩,⟨(R Z1495 u125 125),(R Z5250 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2426 u63 63),Z5978,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3452,Z7026,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3692,(R Z7167 u44 44),(R u1 Z36 1)⟩,⟨Z799,(R (R Z4909 u84 84) u100 100),Z799,Z799⟩,⟨Z1735,(R Z5398 u90 90),Z1735,Z1735⟩,⟨Z2655,(R Z6694 u44 44),Z2655,Z2655⟩⟩,⟨⟨Z297,Z3861,(R (R Z7349 u24 24) u44 44),Z297⟩,⟨Z1038,(R (R Z5025 u107 107) u117 117),Z1038,Z1038⟩,⟨Z1956,(R Z5617 u107 107),Z1956,Z1956⟩,⟨(R u57 Z2940 57),(R (R Z6829 u24 24) u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z460,(R Z4215 u106 106),(R Z7522 u28 28),Z460⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5143 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2102 57),(R (R Z5755 u106 106) u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3306 126),Z6933,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z663,(R Z4495 u100 100),(R Z7712 u24 24),Z663⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5280 u107 107),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2481,(R Z6057 u24 24),Z2481,Z2481⟩,⟨Z3506,Z7059,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,Z7213,(R u65 Z69 65)⟩,⟨(R u65 Z845 65),Z4931,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R Z5525 u100 100),Z1791,Z1791⟩,⟨(R u56 Z2677 56),Z6731,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3935 u106 106),(R Z7413 u28 28),(R u71 Z324 71)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z5061 u84 84) u100 100),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z1976,(R Z5656 u100 100),Z1976,Z1976⟩,⟨Z2965,(R Z6847 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4279 u90 90) u107 107),(R (R Z7584 u24 24) u44 44),(R u76 Z576 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5170 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,(R Z5789 u107 107),Z2295,Z2295⟩,⟨Z3353,Z6968,Z3353,Z3353⟩⟩,⟨⟨Z695,(R Z4559 u106 106),(R (R Z7744 u28 28) u44 44),Z695⟩,⟨(R u127 (R u91 Z1597 91) 127),(R (R Z5328 u90 90) u100 100),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨Z2505,Z6246,Z2505,Z2505⟩,⟨Z3564,(R Z7084 u24 24),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3778,(R Z7255 u28 28),(R Z163 u12 12)⟩,⟨Z878,(R Z4979 u100 100),Z878,Z878⟩,⟨Z1837,(R Z5552 u107 107),Z1837,Z1837⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6754 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4088 u107 107),(R Z7448 u28 28),(R u7 Z343 7)⟩,⟨Z1115,(R (R Z5082 u84 84) u90 90),Z1115,Z1115⟩,⟨(R u71 Z2016 71),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3117,(R Z6879 u44 44),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z592 76),(R Z4383 u106 106),Z7616,(R u76 Z592 76)⟩,⟨(R u91 Z1427 91),(R Z5206 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2339,Z5826,Z2339,Z2339⟩,⟨Z3412,(R Z6995 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z723 7),(R Z4604 u107 107),(R (R Z7764 u28 28) u44 44),(R u7 Z723 7)⟩,⟨Z1652,(R (R Z5352 u90 90) u100 100),Z1652,Z1652⟩,⟨(R Z2581 u54 54),(R Z6387 u44 44),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3613,(R Z7120 u24 24),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,(R Z7126 u24 24),(R u1 Z5 1)⟩,⟨(R u71 Z740 71),Z4623,Z7773,(R u71 Z740 71)⟩,⟨Z1657,(R (R Z5357 u90 90) u100 100),Z1657,Z1657⟩,⟨Z2587,Z6422,Z2587,Z2587⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3787,Z7270,(R (R Z190 u84 84) u100 100)⟩,⟨Z897,Z4984,Z897,Z897⟩,⟨Z1874,(R Z5562 u117 117),Z1874,Z1874⟩,⟨(R Z2743 u54 54),(R Z6760 u44 44),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z365 71),Z4103,Z7461,(R u71 Z365 71)⟩,⟨Z1123,(R Z5104 u84 84),Z1123,Z1123⟩,⟨(R u71 Z2023 71),(R (R Z5683 u100 100) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6887,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4407 u117 117),(R Z7634 u24 24),(R u76 Z597 76)⟩,⟨(R Z1469 u30 30),Z5229,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2347 u125 125),Z5845,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,(R Z7000 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,(R Z7154 u44 44),(R u65 Z25 65)⟩,⟨(R Z783 u12 12),Z4687,Z7834,(R Z783 u12 12)⟩,⟨Z1712,(R (R Z5382 u90 90) u107 107),Z1712,Z1712⟩,⟨Z2625,(R Z6614 u44 44),Z2625,Z2625⟩⟩,⟨⟨Z270,Z3830,Z7302,Z270⟩,⟨(R u91 Z961 91),Z5006,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1931,(R Z5593 u100 100),Z1931,Z1931⟩,⟨(R u56 Z2884 56),Z6794,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4162 u84 84),(R Z7490 u24 24),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u100 100),(R Z5715 u106 106),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u127 Z3257 127),Z6912,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z637,(R (R Z4478 u100 100) u107 107),(R (R (R Z7693 u24 24) u28 28) u44 44),Z637⟩,⟨(R u126 Z1530 126),(R Z5256 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2435 127),Z6006,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3469,(R Z7032 u44 44),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,Z7181,(R u1 Z41 1)⟩,⟨Z808,(R Z4914 u84 84),Z808,Z808⟩,⟨(R Z1761 u100 100),(R Z5410 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2664 u123 123),Z6715,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u7 Z309 7),Z3868,(R Z7360 u28 28),(R u7 Z309 7)⟩,⟨Z1051,(R Z5032 u117 117),Z1051,Z1051⟩,⟨Z1962,Z5625,Z1962,Z1962⟩,⟨(R u57 Z2945 57),(R Z6834 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4239 u117 117),(R Z7529 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨(R u57 Z1242 57),(R (R Z5151 u84 84) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5762 u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3322,Z6941,Z3322,Z3322⟩⟩,⟨⟨Z679,(R Z4508 u100 100),(R Z7721 u24 24),Z679⟩,⟨(R u127 Z1583 127),Z5287,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2488,Z6095,Z2488,Z2488⟩,⟨Z3519,Z7066,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3754,(R Z7240 u24 24),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),(R Z4946 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5535,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2682,(R Z6738 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z329 71),Z4056,Z7427,(R u71 Z329 71)⟩,⟨Z1103,(R Z5067 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6863,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4295 u90 90),(R Z7591 u28 28),(R u76 Z581 76)⟩,⟨(R u91 Z1375 91),(R Z5178 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2319 u46 46),(R (R Z5798 u107 107) u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3373,(R (R Z6982 u24 24) u28 28),Z3373,Z3373⟩⟩,⟨⟨Z703,(R Z4567 u106 106),(R (R Z7750 u28 28) u44 44),Z703⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R Z5336 u90 90) u117 117),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6278 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,(R Z7096 u24 24),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R Z7132 u28 28),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),(R Z4635 u117 117),(R Z7792 u44 44),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R (R Z5363 u90 90) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2599,(R Z6526 u24 24),Z2599,Z2599⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3801,Z7276,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z913 u84 84),Z4989,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,(R Z5568 u117 117),Z1894,Z1894⟩,⟨(R u126 Z2818 126),(R Z6769 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4115,Z7469,(R u71 Z369 71)⟩,⟨Z1127,(R (R Z5111 u84 84) u117 117),Z1127,Z1127⟩,⟨(R u56 Z2038 56),(R (R Z5689 u100 100) u117 117),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3200 126),(R Z6891 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z615,(R Z4422 u100 100),(R Z7641 u24 24),Z615⟩,⟨Z1475,(R Z5237 u106 106),Z1475,Z1475⟩,⟨(R u126 Z2388 126),(R Z5864 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,Z7011,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,Z7158,(R u65 Z29 65)⟩,⟨(R u76 Z790 76),Z4704,(R Z7844 u44 44),(R u76 Z790 76)⟩,⟨Z1718,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1718,Z1718⟩,⟨Z2642,(R Z6639 u44 44),Z2642,Z2642⟩⟩,⟨⟨Z290,Z3835,Z7325,Z290⟩,⟨Z980,(R Z5013 u106 106),Z980,Z980⟩,⟨(R (R Z1949 u46 46) u54 54),Z5606,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),Z6806,(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4172 u84 84),(R (R Z7512 u24 24) u28 28),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R (R Z5132 u84 84) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2082 u100 100) u120 120),Z5726,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6920,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z649,(R Z4484 u100 100),(R Z7698 u24 24),Z649⟩,⟨(R u126 Z1542 126),(R (R Z5268 u106 106) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2449 u107 107),Z6029,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3475,Z7048,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R Z7191 u24 24),(R u65 Z62 65)⟩,⟨(R u1 Z819 1),(R Z4919 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1767,Z5514,Z1767,Z1767⟩,⟨Z2669,(R Z6720 u24 24),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z316 7),Z3876,Z7378,(R u7 Z316 7)⟩,⟨(R Z1072 u117 117),Z5042,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1968,Z5636,Z1968,Z1968⟩,⟨(R u121 Z2951 121),(R Z6840 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4263 u90 90),Z7555,(R (R Z518 u12 12) u27 27)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5157 u84 84) u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2207,(R Z5769 u106 106),Z2207,Z2207⟩,⟨Z3328,Z6954,Z3328,Z3328⟩⟩,⟨⟨Z684,Z4530,(R (R Z7728 u24 24) u44 44),Z684⟩,⟨(R u127 Z1588 127),Z5293,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2497,Z6142,Z2497,Z2497⟩,⟨Z3527,Z7073,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3759,(R Z7245 u24 24),(R u71 (R u65 Z115 65) 71)⟩,⟨Z865,(R Z4967 u100 100),Z865,Z865⟩,⟨Z1822,(R (R Z5542 u106 106) u107 107),Z1822,Z1822⟩,⟨Z2686,Z6742,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z333 71),(R Z4074 u100 100),(R Z7437 u24 24),(R u71 Z333 71)⟩,⟨Z1107,(R (R Z5075 u84 84) u90 90),Z1107,Z1107⟩,⟨(R u7 Z1995 7),(R (R Z5667 u100 100) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z6867,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4305 u90 90),(R Z7595 u28 28),(R u76 Z585 76)⟩,⟨(R u91 Z1384 91),(R Z5194 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2323,(R (R Z5807 u107 107) u117 117),Z2323,Z2323⟩,⟨Z3380,(R Z6987 u24 24),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z710 7),(R Z4582 u106 106),(R Z7754 u28 28),(R u7 Z710 7)⟩,⟨Z1640,(R (R Z5343 u90 90) u107 107),Z1640,Z1640⟩,⟨(R u121 Z2535 121),Z6342,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,Z7104,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,Z7145,(R u1 Z16 1)⟩,⟨Z761,Z4654,(R Z7808 u44 44),Z761⟩,⟨(R u65 Z1694 65),(R Z5371 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,(R Z6549 u28 28),Z2608,Z2608⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3808,Z7285,(R u71 (R u65 Z232 65) 71)⟩,⟨Z917,(R Z4994 u100 100),Z917,Z917⟩,⟨Z1919,Z5579,Z1919,Z1919⟩,⟨(R u56 Z2828 56),(R Z6783 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4142 u84 84) u100 100),Z7473,(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R (R Z5118 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2046 56),(R Z5696 u100 100),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 Z3204 126),Z6895,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z623,(R Z4455 u117 117),(R Z7650 u28 28),Z623⟩,⟨Z1485,Z5245,Z1485,Z1485⟩,⟨Z2402,Z5961,Z2402,Z2402⟩,⟨Z3447,(R Z7018 u44 44),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,Z7164,(R u65 Z33 65)⟩,⟨(R u76 Z796 76),(R Z4904 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1729,(R (R Z5393 u90 90) u117 117),Z1729,Z1729⟩,⟨Z2649,(R Z6675 u44 44),Z2649,Z2649⟩⟩,⟨⟨Z294,Z3858,(R Z7339 u44 44),Z294⟩,⟨Z1023,(R Z5021 u107 107),Z1023,Z1023⟩,⟨Z1953,(R Z5612 u106 106),Z1953,Z1953⟩,⟨(R u57 Z2937 57),Z6816,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z450,(R Z4191 u90 90),(R Z7517 u24 24),Z450⟩,⟨Z1222,(R (R Z5138 u84 84) u106 106),Z1222,Z1222⟩,⟨(R u57 Z2095 57),Z5745,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6926,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z653,(R Z4490 u100 100),(R Z7707 u24 24),Z653⟩,⟨Z1555,(R Z5275 u106 106),Z1555,Z1555⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6042,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3501,Z7055,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R Z7204 u24 24),(R u65 Z66 65)⟩,⟨(R u1 Z827 1),(R Z4927 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,(R (R Z5522 u100 100) u106 106),Z1788,Z1788⟩,⟨(R u56 Z2673 56),Z6725,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 Z320 71),Z3881,Z7406,(R u71 Z320 71)⟩,⟨Z1076,(R Z5052 u117 117),Z1076,Z1076⟩,⟨Z1973,(R (R Z5653 u100 100) u106 106),Z1973,Z1973⟩,⟨(R u121 Z2962 121),(R (R Z6844 u28 28) u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4274 u90 90) u106 106),(R (R Z7578 u24 24) u28 28),(R u91 Z531 91)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5163 u84 84) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2213 u44 44),(R Z5777 u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3341,Z6964,Z3341,Z3341⟩⟩,⟨⟨Z690,Z4545,(R Z7741 u28 28),Z690⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z5303 u117 117),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2502,Z6202,Z2502,Z2502⟩,⟨Z3533,Z7079,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R Z7251 u28 28),Z141⟩,⟨Z873,Z4973,Z873,Z873⟩,⟨Z1830,(R Z5546 u106 106),Z1830,Z1830⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6748,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4082 u106 106),(R Z7443 u24 24),(R u7 Z338 7)⟩,⟨Z1112,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1112,Z1112⟩,⟨(R u71 Z2010 71),(R (R Z5673 u100 100) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6875,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z4371,Z7610,(R u76 Z589 76)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5198 u90 90) u106 106),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2332,(R Z5819 u117 117),Z2332,Z2332⟩,⟨Z3386,(R Z6991 u24 24),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R Z4594 u107 107),(R Z7761 u28 28),(R u7 Z719 7)⟩,⟨Z1646,(R Z5347 u90 90),Z1646,Z1646⟩,⟨(R u121 Z2548 121),(R Z6363 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7113,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,Z7150,(R u65 Z20 65)⟩,⟨Z774,Z4667,Z7818,Z774⟩,⟨(R u65 Z1701 65),(R (R Z5376 u90 90) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6574,Z2613,Z2613⟩⟩,⟨⟨Z265,Z3826,Z7294,Z265⟩,⟨(R Z941 u27 27),(R (R Z4998 u100 100) u117 117),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1923 u117 117),(R (R Z5589 u100 100) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2851 u63 63),(R Z6789 u44 44),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4150 u84 84) u106 106),Z7481,(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R Z5122 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,(R (R Z5708 u106 106) u107 107),Z2052,Z2052⟩,⟨(R u126 Z3208 126),Z6899,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z629,(R (R Z4473 u100 100) u106 106),(R (R Z7688 u24 24) u28 28),Z629⟩,⟨(R Z1496 u125 125),(R Z5251 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2427 u63 63),(R Z5986 u24 24),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3454,(R Z7027 u44 44),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,(R Z7168 u44 44),(R u1 Z37 1)⟩,⟨Z800,(R Z4910 u84 84),Z800,Z800⟩,⟨Z1744,(R (R Z5399 u90 90) u117 117),Z1744,Z1744⟩,⟨Z2658,(R Z6695 u44 44),Z2658,Z2658⟩⟩,⟨⟨Z298,Z3862,(R Z7354 u28 28),Z298⟩,⟨Z1041,(R Z5027 u107 107),Z1041,Z1041⟩,⟨Z1957,(R Z5618 u107 107),Z1957,Z1957⟩,⟨(R u57 Z2941 57),(R Z6830 u24 24),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4223,(R Z7523 u28 28),(R Z461 u12 12)⟩,⟨(R Z1232 u120 120),(R (R Z5144 u84 84) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2126 121),(R (R Z5756 u106 106) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z6935 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4496 u100 100),(R Z7713 u24 24),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R Z5281 u107 107) u117 117),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2482,(R Z6059 u24 24),Z2482,Z2482⟩,⟨Z3509,Z7061,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R Z7217 u28 28),(R u65 Z70 65)⟩,⟨(R u65 Z847 65),(R Z4933 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1803,(R Z5526 u100 100),Z1803,Z1803⟩,⟨(R u56 Z2678 56),Z6732,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3939 u107 107),Z7415,(R u71 Z325 71)⟩,⟨(R (R Z1099 u24 24) u54 54),(R Z5062 u84 84),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z1977,(R Z5657 u100 100),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6856,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4283 u90 90),(R Z7586 u24 24),(R u76 Z577 76)⟩,⟨(R u91 Z1368 91),(R Z5172 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2306,(R Z5790 u107 107),Z2306,Z2306⟩,⟨Z3355,Z6969,Z3355,Z3355⟩⟩,⟨⟨Z699,(R Z4561 u106 106),(R Z7745 u28 28),Z699⟩,⟨(R u127 (R u91 Z1598 91) 127),(R (R Z5331 u90 90) u107 107),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2506,(R Z6254 u28 28),Z2506,Z2506⟩,⟨Z3566,Z7088,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z164,Z3780,Z7262,Z164⟩,⟨Z879,Z4980,Z879,Z879⟩,⟨(R Z1839 u44 44),(R Z5553 u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2732,Z6756,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z361 71),Z4091,(R Z7450 u28 28),(R u71 Z361 71)⟩,⟨Z1116,(R (R Z5083 u84 84) u90 90),Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R (R Z5678 u100 100) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3118 u123 123),Z6881,(R Z3118 u123 123),(R Z3118 u123 123)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4387 u107 107),(R Z7623 u44 44),(R u76 Z593 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5225 u106 106),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R Z2342 u125 125),Z5830,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3413,(R Z6996 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4607 u107 107) u117 117),(R (R Z7765 u28 28) u44 44),(R u7 Z725 7)⟩,⟨Z1653,(R (R (R Z5353 u90 90) u100 100) u106 106),Z1653,Z1653⟩,⟨(R Z2582 u54 54),(R Z6409 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3614,(R Z7121 u24 24),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R Z7127 u24 24),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),Z4624,Z7777,(R u71 Z742 71)⟩,⟨Z1658,(R (R Z5358 u90 90) u100 100),Z1658,Z1658⟩,⟨Z2589,(R (R Z6493 u24 24) u28 28),Z2589,Z2589⟩⟩,⟨⟨Z194,Z3789,Z7273,Z194⟩,⟨Z909,Z4985,Z909,Z909⟩,⟨Z1879,Z5564,Z1879,Z1879⟩,⟨(R Z2744 u54 54),Z6761,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4107 u117 117),Z7463,(R u71 Z366 71)⟩,⟨Z1124,(R (R Z5105 u84 84) u106 106),Z1124,Z1124⟩,⟨Z2030,(R Z5685 u100 100),Z2030,Z2030⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6888,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4408 u117 117),(R Z7636 u24 24),(R u76 Z598 76)⟩,⟨(R Z1470 u30 30),(R Z5231 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2377 126),(R Z5848 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,Z7004,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,Z7155,(R u65 Z26 65)⟩,⟨(R u76 Z785 76),Z4688,Z7835,(R u76 Z785 76)⟩,⟨Z1713,(R (R Z5383 u90 90) u107 107),Z1713,Z1713⟩,⟨Z2632,Z6622,Z2632,Z2632⟩⟩,⟨⟨Z287,Z3831,(R Z7303 u44 44),Z287⟩,⟨(R Z966 u84 84),(R Z5008 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1937,(R (R Z5594 u100 100) u117 117),Z1937,Z1937⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6795 u24 24),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4163 u84 84),(R Z7491 u28 28),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5720 u107 107),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z6915,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z644,(R (R Z4480 u100 100) u107 107),(R (R Z7694 u24 24) u28 28),Z644⟩,⟨(R u126 Z1535 126),Z5261,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2437 127),(R Z6014 u44 44),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3470,(R Z7042 u24 24),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,Z7183,(R u1 Z42 1)⟩,⟨Z811,(R Z4915 u84 84),Z811,Z811⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5413 u90 90) u117 117),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2665 u123 123),Z6716,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z312 7),Z3873,Z7367,(R u7 Z312 7)⟩,⟨Z1054,Z5034,Z1054,Z1054⟩,⟨Z1963,Z5626,Z1963,Z1963⟩,⟨(R u57 Z2946 57),(R (R Z6835 u24 24) u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,Z4245,(R Z7530 u28 28),Z493⟩,⟨(R u57 Z1244 57),(R (R Z5152 u84 84) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2161 u46 46),(R (R Z5764 u106 106) u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3323,(R Z6942 u44 44),Z3323,Z3323⟩⟩,⟨⟨Z680,(R Z4514 u106 106),(R (R Z7723 u24 24) u44 44),Z680⟩,⟨(R u91 Z1584 91),(R Z5288 u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2489,Z6114,Z2489,Z2489⟩,⟨Z3521,Z7068,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R Z7241 u24 24),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R Z4947 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),Z5536,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2683 56),Z6739,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4059 u90 90),(R (R Z7434 u24 24) u28 28),(R u71 Z330 71)⟩,⟨Z1104,(R (R Z5069 u84 84) u117 117),Z1104,Z1104⟩,⟨(R u7 Z1990 7),(R (R Z5664 u100 100) u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6864,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4298 u90 90) u117 117),(R Z7592 u28 28),(R u76 Z582 76)⟩,⟨(R u91 Z1378 91),(R Z5181 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2320 u46 46),(R Z5802 u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3375,(R Z6983 u24 24),Z3375,Z3375⟩⟩,⟨⟨Z704,(R Z4571 u106 106),(R Z7751 u28 28),Z704⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5338 u90 90),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),(R Z6305 u24 24),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3591,(R Z7097 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,(R Z7135 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z4643,(R Z7799 u44 44),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R (R Z5364 u90 90) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,(R Z6527 u24 24),Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3803,Z7278,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4991 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1897,Z5570,Z1897,Z1897⟩,⟨(R (R Z2821 u117 117) u120 120),Z6772,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4116,(R Z7470 u44 44),(R u71 Z370 71)⟩,⟨Z1128,(R Z5113 u84 84),Z1128,Z1128⟩,⟨Z2041,(R Z5691 u100 100),Z2041,Z2041⟩,⟨(R u126 Z3201 126),Z6892,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z618,(R Z4431 u106 106),(R Z7646 u28 28),Z618⟩,⟨Z1476,(R Z5238 u107 107),Z1476,Z1476⟩,⟨(R u126 Z2390 126),Z5931,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,Z7015,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3674,Z7160,(R u65 Z30 65)⟩,⟨(R u76 Z791 76),(R Z4714 u117 117),(R Z7845 u44 44),(R u76 Z791 76)⟩,⟨Z1723,(R (R Z5388 u90 90) u107 107),Z1723,Z1723⟩,⟨Z2643,Z6646,Z2643,Z2643⟩⟩,⟨⟨Z291,Z3837,(R Z7333 u28 28),Z291⟩,⟨Z986,(R Z5014 u106 106),Z986,Z986⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5609 u106 106),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z6807 u24 24),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4176 u84 84) u117 117),(R Z7514 u24 24),Z436⟩,⟨(R u71 Z1174 71),(R (R Z5133 u84 84) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z5730,Z2083,Z2083⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z6922 u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z650,(R Z4485 u100 100),(R (R Z7701 u24 24) u44 44),Z650⟩,⟨(R u126 Z1546 126),(R Z5269 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,Z6030,Z2454,Z2454⟩,⟨Z3489,Z7050,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,Z7195,(R u65 Z63 65)⟩,⟨(R u1 Z821 1),(R Z4921 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1768,(R Z5517 u117 117),Z1768,Z1768⟩,⟨Z2670,(R Z6721 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z317 7),Z3877,(R Z7379 u44 44),(R u7 Z317 7)⟩,⟨(R Z1073 u117 117),(R Z5043 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1969,Z5641,Z1969,Z1969⟩,⟨(R u121 Z2952 121),(R Z6841 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4266 u90 90) u100 100),(R Z7557 u44 44),(R Z519 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5158 u84 84) u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2209,(R (R Z5770 u106 106) u117 117),Z2209,Z2209⟩,⟨Z3333,Z6957,Z3333,Z3333⟩⟩,⟨⟨Z686,Z4531,(R (R Z7729 u24 24) u44 44),Z686⟩,⟨(R u127 Z1589 127),(R Z5294 u117 117),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2498,Z6146,Z2498,Z2498⟩,⟨Z3528,Z7075,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3760,(R Z7247 u24 24),(R u71 (R u65 Z125 65) 71)⟩,⟨Z866,(R Z4969 u106 106),Z866,Z866⟩,⟨Z1824,(R Z5543 u106 106),Z1824,Z1824⟩,⟨Z2690,Z6743,Z2690,Z2690⟩⟩,⟨⟨Z334,(R Z4075 u100 100),(R Z7439 u24 24),Z334⟩,⟨Z1108,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R (R (R Z5668 u100 100) u106 106) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z6869,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z586 76),(R Z4306 u90 90),(R Z7596 u28 28),(R u76 Z586 76)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5195 u90 90),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2325,(R Z5809 u107 107),Z2325,Z2325⟩,⟨Z3382,(R (R Z6988 u24 24) u44 44),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),(R Z4583 u106 106),(R Z7757 u28 28),(R u7 Z713 7)⟩,⟨Z1641,(R Z5344 u90 90),Z1641,Z1641⟩,⟨(R u121 Z2541 121),(R Z6357 u24 24),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,Z7105,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,Z7147,(R u1 Z17 1)⟩,⟨Z768,Z4655,Z7810,Z768⟩,⟨(R u65 Z1695 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2610,(R Z6550 u28 28),Z2610,Z2610⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3809,(R Z7288 u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨Z918,(R Z4995 u100 100),Z918,Z918⟩,⟨(R Z1920 u117 117),(R Z5582 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2829 56),Z6785,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4144 u84 84) u100 100),Z7474,(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R Z5119 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2047 56),(R (R Z5698 u100 100) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3205 126),Z6896,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z625,Z4463,Z7668,Z625⟩,⟨Z1487,(R (R Z5248 u100 100) u106 106),Z1487,Z1487⟩,⟨Z2406,Z5962,Z2406,Z2406⟩,⟨Z3449,Z7020,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,Z7165,(R u65 Z34 65)⟩,⟨(R u76 Z797 76),(R (R Z4905 u84 84) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1731,(R Z5395 u90 90),Z1731,Z1731⟩,⟨Z2651,Z6682,Z2651,Z2651⟩⟩,⟨⟨Z295,Z3859,(R (R Z7343 u24 24) u28 28),Z295⟩,⟨Z1024,(R Z5023 u107 107),Z1024,Z1024⟩,⟨Z1954,(R (R Z5613 u106 106) u117 117),Z1954,Z1954⟩,⟨(R u57 Z2938 57),(R Z6818 u24 24),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z457,(R Z4206 u100 100),(R (R Z7518 u24 24) u44 44),Z457⟩,⟨(R Z1229 u84 84),(R Z5141 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2099 57),(R Z5748 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3302 126),(R Z6928 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z654,(R Z4492 u100 100),(R (R Z7708 u24 24) u44 44),Z654⟩,⟨Z1556,(R Z5277 u107 107),Z1556,Z1556⟩,⟨(R (R Z2478 u46 46) u64 64),Z6049,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3503,Z7056,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R Z7205 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z840 65),(R Z4928 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,(R (R Z5523 u100 100) u107 107),Z1789,Z1789⟩,⟨Z2675,Z6726,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z321 71),Z3899,Z7409,(R u71 Z321 71)⟩,⟨Z1082,(R Z5059 u84 84),Z1082,Z1082⟩,⟨Z1974,(R (R Z5654 u100 100) u107 107),Z1974,Z1974⟩,⟨(R u121 Z2963 121),(R Z6845 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4275 u90 90) u106 106),(R Z7581 u24 24),(R u76 Z573 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5165 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u76 Z2287 76),(R Z5781 u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3351,Z6965,Z3351,Z3351⟩⟩,⟨⟨Z692,(R (R Z4554 u106 106) u107 107),(R Z7742 u28 28),Z692⟩,⟨(R u127 Z1594 127),Z5305,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2503,Z6206,Z2503,Z2503⟩,⟨Z3534,Z7080,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z160,Z3775,(R Z7252 u28 28),Z160⟩,⟨Z875,(R Z4975 u117 117),Z875,Z875⟩,⟨Z1831,(R (R Z5547 u106 106) u117 117),Z1831,Z1831⟩,⟨(R (R Z2716 u84 84) u100 100),Z6749,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4083 u106 106),(R Z7445 u28 28),(R u7 Z339 7)⟩,⟨Z1113,(R (R Z5080 u84 84) u90 90),Z1113,Z1113⟩,⟨(R u71 Z2012 71),(R (R Z5674 u100 100) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6876,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4374 u100 100),Z7613,(R u76 Z590 76)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5199 u90 90) u107 107),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2334,Z5821,Z2334,Z2334⟩,⟨Z3388,(R Z6993 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R Z4595 u107 107),(R Z7762 u28 28),(R u7 Z720 7)⟩,⟨Z1649,(R (R Z5348 u90 90) u117 117),Z1649,Z1649⟩,⟨Z2560,Z6374,Z2560,Z2560⟩,⟨Z3610,(R (R Z7118 u24 24) u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,Z7151,(R u65 Z21 65)⟩,⟨Z778,Z4675,(R Z7823 u44 44),Z778⟩,⟨(R u65 Z1703 65),(R (R Z5377 u90 90) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z6602,Z2619,Z2619⟩⟩,⟨⟨Z267,Z3827,(R Z7297 u28 28),Z267⟩,⟨(R Z943 u27 27),(R Z5000 u100 100),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1924,(R Z5590 u100 100),Z1924,Z1924⟩,⟨(R u127 Z2868 127),Z6790,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4151 u84 84) u106 106),Z7482,(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R (R Z5123 u84 84) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R Z5710 u106 106),Z2058,Z2058⟩,⟨(R u126 Z3209 126),Z6900,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z631,(R (R Z4474 u100 100) u106 106),(R (R Z7689 u24 24) u28 28),Z631⟩,⟨(R Z1497 u125 125),(R Z5252 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2429,(R Z5990 u28 28),Z2429,Z2429⟩,⟨Z3455,Z7028,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,Z7170,(R u1 Z38 1)⟩,⟨(R u76 Z802 76),(R (R Z4911 u84 84) u106 106),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1757,(R Z5401 u90 90),Z1757,Z1757⟩,⟨(R Z2660 u123 123),Z6702,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 Z304 7),Z3863,(R Z7355 u28 28),(R u7 Z304 7)⟩,⟨Z1044,Z5029,Z1044,Z1044⟩,⟨Z1959,(R Z5619 u107 107),Z1959,Z1959⟩,⟨(R u57 Z2942 57),(R Z6831 u24 24),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4227,(R Z7524 u28 28),(R Z462 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5146 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,(R Z6936 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4498 u100 100) u117 117),(R (R Z7714 u24 24) u44 44),(R (R Z676 u30 30) u46 46)⟩,⟨(R u91 Z1580 91),(R Z5283 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2485,Z6074,Z2485,Z2485⟩,⟨Z3510,Z7063,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,Z7222,(R u65 Z71 65)⟩,⟨(R u65 Z849 65),Z4935,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5527 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u56 Z2679 56),Z6733,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u71 Z326 71),Z3955,Z7416,(R u71 Z326 71)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z5063 u84 84) u106 106),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z5658 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6858,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4284 u90 90),(R Z7588 u28 28),(R u76 Z578 76)⟩,⟨(R u91 Z1369 91),(R Z5173 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2310,(R Z5791 u107 107),Z2310,Z2310⟩,⟨Z3357,(R Z6971 u24 24),Z3357,Z3357⟩⟩,⟨⟨Z700,(R Z4562 u106 106),(R Z7746 u28 28),Z700⟩,⟨Z1606,(R Z5332 u90 90),Z1606,Z1606⟩,⟨Z2507,Z6266,Z2507,Z2507⟩,⟨Z3568,Z7090,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3782,Z7265,(R Z165 u12 12)⟩,⟨Z881,(R Z4981 u106 106),Z881,Z881⟩,⟨(R Z1843 u44 44),(R Z5554 u107 107),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2735,Z6757,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),Z4092,(R Z7451 u28 28),(R u71 Z362 71)⟩,⟨Z1118,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R Z5680 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3119 u123 123),Z6884,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u76 Z594 76),Z4391,Z7625,(R u76 Z594 76)⟩,⟨(R u76 Z1439 76),(R Z5226 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2344 u125 125),(R Z5833 u117 117),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3415,(R (R Z6997 u28 28) u44 44),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z733 71),(R Z4614 u107 107),(R Z7766 u28 28),(R u71 Z733 71)⟩,⟨Z1654,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1654,Z1654⟩,⟨Z2584,(R Z6410 u28 28),Z2584,Z2584⟩,⟨Z3615,(R Z7122 u24 24),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R Z7129 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),Z4627,Z7780,(R u71 Z745 71)⟩,⟨Z1659,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1659,Z1659⟩,⟨Z2590,(R (R Z6495 u24 24) u28 28),Z2590,Z2590⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3791,(R Z7274 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z4986,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,Z5566,Z1885,Z1885⟩,⟨(R u126 Z2815 126),Z6762,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4113,Z7466,(R u71 Z367 71)⟩,⟨Z1125,(R Z5108 u84 84),Z1125,Z1125⟩,⟨(R u56 Z2033 56),(R Z5687 u100 100),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6889,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z599,Z4415,(R Z7637 u24 24),Z599⟩,⟨(R Z1471 u30 30),Z5233,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2382 126),Z5855,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z7006,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3666,Z7156,(R u65 Z27 65)⟩,⟨Z787,(R Z4695 u117 117),(R Z7838 u44 44),Z787⟩,⟨Z1714,(R (R Z5384 u90 90) u107 107),Z1714,Z1714⟩,⟨Z2634,Z6634,Z2634,Z2634⟩⟩,⟨⟨Z288,Z3832,Z7313,Z288⟩,⟨Z973,Z5010,Z973,Z973⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5596 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R Z6796 u28 28),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4170 u84 84),Z7496,(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R (R Z5130 u84 84) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u120 120),(R Z5723 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z6918,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z646,(R Z4482 u100 100),(R (R Z7695 u24 24) u28 28),Z646⟩,⟨(R u126 Z1536 126),(R Z5264 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2441 127),(R Z6015 u44 44),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3471,Z7045,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,Z7185,(R u1 Z43 1)⟩,⟨(R u1 Z814 1),(R Z4916 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z5512 u107 107),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2666,Z6718,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z314 7),Z3874,Z7370,(R u7 Z314 7)⟩,⟨Z1060,(R Z5038 u117 117),Z1060,Z1060⟩,⟨Z1965,(R Z5628 u117 117),Z1965,Z1965⟩,⟨(R u57 Z2947 57),(R Z6837 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4247,Z7547,(R (R Z514 u12 12) u27 27)⟩,⟨(R u57 Z1245 57),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5766 u106 106),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3324,Z6946,Z3324,Z3324⟩⟩,⟨⟨Z681,Z4523,(R Z7725 u24 24),Z681⟩,⟨(R u91 Z1585 91),Z5290,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2491,Z6122,Z2491,Z2491⟩,⟨Z3522,Z7069,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,(R Z7243 u24 24),(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,(R (R Z4948 u90 90) u117 117),Z859,Z859⟩,⟨Z1819,(R Z5538 u117 117),Z1819,Z1819⟩,⟨(R u56 Z2684 56),Z6740,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4067,(R Z7435 u24 24),(R u71 Z331 71)⟩,⟨Z1105,(R Z5071 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R (R Z5665 u100 100) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6865 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4299 u90 90) u117 117),(R (R Z7593 u28 28) u44 44),(R u76 Z583 76)⟩,⟨(R u91 Z1379 91),(R Z5185 u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2321,(R (R Z5803 u107 107) u117 117),Z2321,Z2321⟩,⟨Z3376,(R Z6984 u24 24),Z3376,Z3376⟩⟩,⟨⟨Z705,(R (R Z4575 u106 106) u117 117),(R Z7752 u28 28),Z705⟩,⟨Z1634,(R (R Z5340 u90 90) u100 100),Z1634,Z1634⟩,⟨(R u57 Z2524 57),Z6318,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3593,Z7100,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,Z7138,(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z4644,Z7802,(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R Z5367 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,(R Z6538 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3805,Z7281,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z915 u90 90),(R (R Z4992 u100 100) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1899,(R Z5573 u117 117),Z1899,Z1899⟩,⟨Z2825,Z6773,Z2825,Z2825⟩⟩,⟨⟨Z386,(R Z4123 u84 84),Z7471,Z386⟩,⟨Z1129,(R (R Z5115 u84 84) u100 100),Z1129,Z1129⟩,⟨(R u56 Z2042 56),(R Z5693 u100 100),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3202 126),Z6893,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z620,(R Z4435 u107 107),(R Z7647 u28 28),Z620⟩,⟨Z1481,Z5239,Z1481,Z1481⟩,⟨(R u126 Z2394 126),Z5954,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,Z7016,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,Z7161,(R u65 Z31 65)⟩,⟨Z794,(R Z4715 u117 117),(R Z7849 u44 44),Z794⟩,⟨Z1724,(R Z5391 u90 90),Z1724,Z1724⟩,⟨Z2645,(R Z6659 u44 44),Z2645,Z2645⟩⟩,⟨⟨Z292,Z3840,Z7336,Z292⟩,⟨(R (R Z992 u24 24) u28 28),(R (R Z5017 u106 106) u117 117),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1951,(R Z5610 u106 106),Z1951,Z1951⟩,⟨(R u57 Z2935 57),(R Z6808 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z440,(R Z4182 u84 84),(R Z7515 u24 24),Z440⟩,⟨(R u71 Z1175 71),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z5736,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6923,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z651,(R Z4486 u100 100),(R Z7705 u24 24),Z651⟩,⟨(R Z1547 u90 90),(R Z5270 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2463,Z6031,Z2463,Z2463⟩,⟨Z3498,Z7051,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,Z7197,(R u65 Z64 65)⟩,⟨(R u1 Z823 1),Z4924,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z5519,Z1773,Z1773⟩,⟨(R u56 Z2671 56),Z6723,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z318 71),Z3878,(R Z7400 u24 24),(R u71 Z318 71)⟩,⟨(R Z1074 u117 117),Z5045,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1971,Z5645,Z1971,Z1971⟩,⟨(R u121 Z2953 121),(R Z6842 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z4267 u90 90) u100 100),Z7559,(R u91 (R u76 Z522 76) 91)⟩,⟨(R u121 Z1279 121),(R (R Z5160 u84 84) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u44 44),(R Z5772 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3335,(R Z6961 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z687,Z4535,(R Z7736 u28 28),Z687⟩,⟨(R u91 Z1590 91),Z5296,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2500,(R Z6155 u44 44),Z2500,Z2500⟩,⟨Z3530,Z7077,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,(R Z7249 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z868,(R Z4970 u107 107),Z868,Z868⟩,⟨Z1825,(R Z5544 u106 106),Z1825,Z1825⟩,⟨Z2694,(R Z6744 u44 44),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z335 7),(R Z4076 u100 100),(R (R Z7440 u24 24) u44 44),(R u7 Z335 7)⟩,⟨Z1109,(R (R Z5077 u84 84) u90 90),Z1109,Z1109⟩,⟨(R u7 Z1997 7),(R (R Z5670 u100 100) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6871,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4307 u90 90),Z7605,(R u76 Z587 76)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5196 u90 90) u100 100),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2328,(R (R Z5812 u107 107) u117 117),Z2328,Z2328⟩,⟨Z3384,(R Z6989 u24 24),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),(R Z4590 u107 107),(R (R Z7759 u28 28) u44 44),(R u7 Z714 7)⟩,⟨Z1642,(R Z5345 u90 90),Z1642,Z1642⟩,⟨(R u121 Z2542 121),(R Z6359 u24 24),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3606,(R Z7107 u24 24),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7148 u44 44),(R u1 Z18 1)⟩,⟨Z772,(R Z4659 u117 117),(R Z7812 u44 44),Z772⟩,⟨(R u65 Z1698 65),(R (R Z5374 u90 90) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R Z6551 u28 28),Z2611,Z2611⟩⟩,⟨⟨Z247,Z3823,Z7290,Z247⟩,⟨(R Z938 u27 27),(R Z4996 u100 100),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1921 u117 117),(R Z5587 u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2832 56),Z6786,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4146 u84 84),(R Z7479 u44 44),(R u1 Z395 1)⟩,⟨(R u7 Z1146 7),(R Z5120 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2049 56),(R Z5700 u100 100),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3206 126),(R Z6897 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z626,(R Z4470 u100 100),(R Z7669 u44 44),Z626⟩,⟨Z1490,(R (R Z5249 u100 100) u107 107),Z1490,Z1490⟩,⟨(R Z2425 u63 63),Z5963,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3451,Z7021,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z7166,Z35⟩,⟨Z798,(R Z4907 u84 84),Z798,Z798⟩,⟨Z1734,(R Z5397 u90 90),Z1734,Z1734⟩,⟨Z2652,(R Z6691 u44 44),Z2652,Z2652⟩⟩,⟨⟨Z296,Z3860,(R Z7346 u24 24),Z296⟩,⟨Z1032,(R Z5024 u107 107),Z1032,Z1032⟩,⟨Z1955,(R Z5615 u106 106),Z1955,Z1955⟩,⟨(R u57 Z2939 57),(R Z6819 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z459,Z4211,(R Z7520 u24 24),Z459⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5142 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2100 57),(R (R Z5754 u106 106) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3303 126),Z6932,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z657,(R Z4494 u100 100),(R Z7709 u24 24),Z657⟩,⟨(R Z1574 u27 27),(R Z5278 u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6051,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3505,(R Z7058 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,Z7210,(R u65 Z68 65)⟩,⟨(R u65 Z843 65),Z4930,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,(R Z5524 u100 100),Z1790,Z1790⟩,⟨Z2676,Z6728,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z322 71),Z3931,(R Z7412 u24 24),(R u71 Z322 71)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5060 u84 84),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1975,(R Z5655 u100 100),Z1975,Z1975⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z6846 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4276 u90 90) u106 106),(R Z7583 u24 24),(R u76 Z575 76)⟩,⟨(R Z1312 u28 28),(R (R Z5168 u84 84) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R Z5784 u106 106) u117 117),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3352,Z6966,Z3352,Z3352⟩⟩,⟨⟨Z693,(R (R Z4555 u106 106) u107 107),(R Z7743 u28 28),Z693⟩,⟨(R u127 Z1595 127),(R Z5308 u117 117),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2504,Z6234,Z2504,Z2504⟩,⟨Z3563,Z7081,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3776,(R Z7254 u28 28),(R Z162 u12 12)⟩,⟨Z877,Z4977,Z877,Z877⟩,⟨Z1834,(R Z5549 u106 106),Z1834,Z1834⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6753 u24 24),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4086 u107 107),(R Z7446 u28 28),(R u7 Z341 7)⟩,⟨Z1114,(R (R Z5081 u84 84) u90 90),Z1114,Z1114⟩,⟨(R u71 Z2013 71),(R (R Z5675 u100 100) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3114,(R Z6878 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z591 76),(R Z4375 u100 100),(R Z7614 u44 44),(R u76 Z591 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5201 u90 90),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2336,(R Z5824 u117 117),Z2336,Z2336⟩,⟨Z3390,(R Z6994 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),(R Z4603 u107 107),(R (R Z7763 u28 28) u44 44),(R u7 Z722 7)⟩,⟨Z1650,(R Z5350 u90 90),Z1650,Z1650⟩,⟨Z2576,(R Z6386 u44 44),Z2576,Z2576⟩,⟨Z3611,(R Z7119 u24 24),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,Z7152,(R u65 Z22 65)⟩,⟨(R Z779 u12 12),(R Z4679 u117 117),(R Z7827 u44 44),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6610,Z2620,Z2620⟩⟩,⟨⟨Z268,Z3828,Z7298,Z268⟩,⟨(R u91 Z954 91),(R Z5003 u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1925,(R Z5591 u100 100),Z1925,Z1925⟩,⟨(R u127 Z2869 127),Z6791,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4154 u84 84) u107 107),(R Z7484 u44 44),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R Z5125 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,(R Z5711 u106 106),Z2071,Z2071⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z6906 u24 24),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z632,(R (R Z4475 u100 100) u106 106),(R (R Z7690 u24 24) u28 28),Z632⟩,⟨(R Z1498 u125 125),(R Z5253 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2430 127),Z5998,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3456,Z7029,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R Z7178 u28 28),(R u1 Z39 1)⟩,⟨(R u76 Z803 76),(R (R Z4912 u84 84) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5404 u90 90) u117 117),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2661 u123 123),Z6713,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 Z305 7),Z3864,(R Z7357 u28 28),(R u7 Z305 7)⟩,⟨Z1046,Z5030,Z1046,Z1046⟩,⟨Z1960,(R (R Z5621 u107 107) u117 117),Z1960,Z1960⟩,⟨(R u57 Z2943 57),(R Z6832 u24 24),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4231,(R Z7525 u28 28),(R u76 Z467 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5149 u84 84) u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5759 u106 106) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3319,Z6937,Z3319,Z3319⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4499 u100 100) u117 117),(R Z7716 u24 24),(R (R Z677 u30 30) u46 46)⟩,⟨Z1581,Z5285,Z1581,Z1581⟩,⟨Z2486,Z6075,Z2486,Z2486⟩,⟨Z3512,(R Z7064 u44 44),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z87,Z3752,(R Z7227 u24 24),Z87⟩,⟨(R u65 Z851 65),(R (R Z4940 u90 90) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u100 100),(R (R Z5528 u100 100) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2680,Z6735,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z327 71),(R Z4051 u84 84),Z7418,(R u71 Z327 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5064 u84 84) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R (R Z5659 u100 100) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6859 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4288 u90 90),(R Z7589 u28 28),(R u76 Z579 76)⟩,⟨(R u91 Z1372 91),(R (R Z5174 u84 84) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2316 u46 46),(R Z5794 u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3359,(R Z6972 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z701,(R Z4564 u106 106),(R Z7748 u28 28),Z701⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5333 u90 90),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6269,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,Z7092,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3783,Z7267,(R Z166 u12 12)⟩,⟨Z882,(R Z4982 u107 107),Z882,Z882⟩,⟨(R Z1844 u44 44),Z5559,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2740 u54 54),Z6758,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z363 71),Z4094,Z7454,(R u71 Z363 71)⟩,⟨Z1119,(R (R Z5086 u84 84) u90 90),Z1119,Z1119⟩,⟨(R u71 Z2021 71),(R Z5681 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3120 u123 123),Z6885,(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨(R u76 Z595 76),Z4399,Z7630,(R u76 Z595 76)⟩,⟨Z1447,Z5227,Z1447,Z1447⟩,⟨(R Z2345 u125 125),(R Z5839 u117 117),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3422,(R Z6998 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),(R Z4615 u107 107),(R Z7768 u28 28),(R u71 Z736 71)⟩,⟨Z1655,(R (R Z5355 u90 90) u100 100),Z1655,Z1655⟩,⟨(R Z2585 u54 54),(R Z6411 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3616,(R Z7123 u24 24),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38224 ok38224)
