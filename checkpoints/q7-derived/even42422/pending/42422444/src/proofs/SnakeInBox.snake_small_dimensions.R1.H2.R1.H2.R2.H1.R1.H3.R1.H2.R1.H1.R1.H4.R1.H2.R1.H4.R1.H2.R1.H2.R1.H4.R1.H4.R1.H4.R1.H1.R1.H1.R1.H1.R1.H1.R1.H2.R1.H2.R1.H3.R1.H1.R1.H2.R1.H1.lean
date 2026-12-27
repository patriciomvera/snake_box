import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s29166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567328809004) (lf 57349) (lf 57349)) (node (lf 1026915284114751620) (lf 100062672109620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 1130511268005314572) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958118) (lf 792724803814735892) (lf 1958118) (lf 1958118))) (node (node (lf 106507) (lf 126450683002891) (lf 106507) (lf 106507)) (node (lf 105564995944592) (lf 100062672355382) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912858317001) (lf 138000521805862) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941693) (lf 792724804888477732) (lf 1941693) (lf 1941693))) (node (node (lf 12013756563) (lf 7527172387765978988572) (lf 12013756563) (lf 12013756563)) (node (lf 96111964126363120197550110) (lf 12885606464) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1126020317460381850) (lf 1130522266879852612) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309867) (lf 999907980739330118) (lf 3309867) (lf 3309867))) (node (node (lf 10537312397) (lf 123151745450024) (lf 10537312397) (lf 10537312397)) (node (lf 1026932878649892996) (lf 15435874388) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041038983332) (lf 101166882029576) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342697))) (node (node (node (lf 1597575) (lf 1138740) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 1117004865827602484) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 1130514567077117972) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 8191237155624174780436) (lf 2007219) (lf 2007219))) (node (node (lf 112710479093893) (lf 1117018061242564708) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 125356540198966) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 1130511270018580522) (lf 6107619411) (lf 6107619411)) (node (lf 3416479) (lf 1044936279626416164) (lf 3416479) (lf 3416479))) (node (node (lf 84023517546408279781031942) (lf 1116978477548601372) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2621505) (lf 112163608428616) (lf 2621505) (lf 2621505)) (node (lf 12913153249393756520526) (lf 1130534361910591562) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3309887) (lf 999907981276201030) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 1117018059967332392) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 1035947768177016922) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 7305766411889671651336) (lf 135805726941383) (lf 135805726941383)) (lf 3375481))) (node (node (node (lf 2483200005) (lf 102263910383674) (lf 2483200005) (lf 2483200005)) (node (lf 102266125508746) (lf 1035953265466703924) (lf 102266125508746) (lf 102266125508746)) (node (lf 1062963875027697804) (lf 1130514567211335702) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147479) (lf 101166882144278) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302673) (lf 918820090991149084) (lf 1302673) (lf 1302673)) (node (lf 9076626847213796245654) (lf 112162668904506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 138002266718282) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 999900283486847014) (lf 3162383) (lf 3162383))) (node (node (lf 14564139157) (lf 105557411659816) (lf 14564139157) (lf 14564139157)) (node (lf 5033746499) (lf 13422641224) (lf 5033746499) (lf 5033746499)) (node (lf 15101321433) (lf 7231790284410349322248) (lf 15101321433) (lf 15101321433)) (node (lf 3293511) (lf 7969885257028256448574) (lf 3293511) (lf 3293511))) (node (node (lf 1843345) (lf 102266124582956) (lf 1843345) (lf 1843345)) (node (lf 57729259970569) (lf 16643981418) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500754985) (lf 8560262102494514708488) (lf 66527500754985) (lf 66527500754985)) (lf 85771235524636))) (node (node (node (lf 581639) (lf 9060401236) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 105565330604086) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 1130522264061280282) (lf 14966989007) (lf 14966989007)) (node (lf 141303956185273) (lf 792723704705744922) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187977) (lf 1026906483658752028) (lf 1187977) (lf 1187977)) (node (lf 9224227824150620029082) (lf 900825484228100160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904298930377) (lf 138002669437008) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195163) (lf 107764488994884) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603027) (lf 105558753935400) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042086981) (lf 126457528238156) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 7305604282303086018568) (lf 15369789603) (lf 15369789603)) (node (lf 3293529) (lf 8560289158177139441734) (lf 3293529) (lf 3293529))) (node (node (lf 15235113123) (lf 94565114216492) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 1130512367248523272) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 972874285931233292) (lf 128108541542600) (lf 128108541542600)) (lf 9060384808)))) (node (node (node (node (lf 286739) (lf 1116987274916986924) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 105558753935412) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 1130525561656688652) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040902862) (lf 101166882127892) (lf 16040902862) (lf 16040902862))) (node (node (lf 1155211) (lf 1035947770391609434) (lf 1155211) (lf 1155211)) (node (lf 3959857203) (lf 1008906378532274230) (lf 3959857203) (lf 3959857203)) (node (lf 114912724066449) (lf 1130511269750145062) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248821441) (lf 101166882258980) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801187861) (lf 9150485866255372320796) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691405495) (lf 1008911876761583680) (lf 106115691405495) (lf 106115691405495)) (node (lf 745549) (lf 1130514570432561222) (lf 745549) (lf 745549)) (node (lf 3522861) (lf 1044953872617767000) (lf 3522861) (lf 3522861))) (node (node (lf 2080595991) (lf 688168) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 14630469718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 936845488643768328) (lf 57731273252903) (lf 57731273252903)) (lf 3285391))) (node (node (node (lf 1335443) (lf 918834388870463542) (lf 1335443) (lf 1335443)) (node (lf 1333122667058085896) (lf 123151745450036) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 5167947789) (lf 1130534358286712852) (lf 5167947789) (lf 5167947789)) (node (lf 2023603) (lf 7674755343157132083220) (lf 2023603) (lf 2023603))) (node (node (lf 7526974222789667537028) (lf 1117019160754192486) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503578662) (lf 7379562422871689527354) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 46734814781461) (lf 1130522265135022122) (lf 46734814781461) (lf 46734814781461)) (node (lf 3383707) (lf 7453250308979743342630) (lf 3383707) (lf 3383707))) (node (node (lf 10134659209) (lf 8265123215508996046876) (lf 10134659209) (lf 10134659209)) (node (lf 17248559295) (lf 13422461000) (lf 17248559295) (lf 17248559295)) (node (lf 12913148743045081579550) (lf 1130534362313244752) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440961) (lf 1044946176573243466) (lf 3440961) (lf 3440961))) (node (node (lf 1302685) (lf 868392) (lf 1302685) (lf 1302685)) (node (lf 40136939708425) (lf 9150612004428334268512) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 7674728314962298044424) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473785))) (node (node (node (lf 11074084997) (lf 1116998270033264704) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 868404) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1130525562327777302) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 1044931880640380950) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 1035913683047612444) (lf 1302663) (lf 1302663)) (node (lf 136902151184567) (lf 8412697184591615311930) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882133) (lf 138003206242392) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 7453340380972290916390) (lf 3293455) (lf 3293455))) (node (node (lf 14564139145) (lf 125351036878888) (lf 14564139145) (lf 14564139145)) (node (lf 14161584323) (lf 1035940071327039564) (lf 14161584323) (lf 14161584323)) (node (lf 15101272273) (lf 5682272789415183171592) (lf 15101272273) (lf 15101272273)) (node (lf 3244363) (lf 7674737355146901635140) (lf 3244363) (lf 3244363))) (node (node (lf 1335331) (lf 8412580083304722071596) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 1130488177992351752) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738601) (lf 6272568601973985820684) (lf 66527500738601) (lf 66527500738601)) (lf 1035913685262712860))) (node (node (node (lf 1630343) (lf 9060565076) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486540) (lf 9150485880549023481910) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 134701986906148) (lf 16040714443) (lf 16040714443)) (node (lf 9445854497302812229816) (lf 7305658335394219212826) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1712273) (lf 7084369465202851627036) (lf 1712273) (lf 1712273)) (node (lf 12953559227) (lf 918839882737614912) (lf 12953559227) (lf 12953559227)) (node (lf 136354476007624) (lf 138004682702958) (lf 136354476007624) (lf 136354476007624)) (node (lf 3309861) (lf 118759605272664) (lf 3309861) (lf 3309861))) (node (node (lf 8043618172539944263818) (lf 1116998268757737512) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926681115943860034904068) (lf 125351037157460) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139018789) (lf 828752500516749320) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277151) (lf 8560262142076933308496) (lf 3277151) (lf 3277151))) (node (node (lf 29140078338083) (lf 11543429164) (lf 29140078338083) (lf 29140078338083)) (node (lf 128107668971721) (lf 1130525561388253192) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030076604459) (lf 909828289194442764) (lf 61030076604459) (lf 61030076604459)) (lf 125353386082344)))) (node (node (node (node (lf 1106053) (lf 9060384820) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1116998268757737524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 1130496974890811412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 1044931880506163220) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 14630871130) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 8486484158687564480566) (lf 12282388643) (lf 12282388643)) (node (lf 8265082710607389065360) (lf 1130522264866586662) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195139) (lf 909823892758544420) (lf 3195139) (lf 3195139))) (node (node (lf 10537312403) (lf 8265060165114212745244) (lf 10537312403) (lf 10537312403)) (node (lf 864796144299327646) (lf 1035933474525855808) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 794653) (lf 1130525565549002822) (lf 794653) (lf 794653)) (node (lf 3473717) (lf 1044939579503476798) (lf 3473717) (lf 3473717))) (node (node (lf 6375596055) (lf 704552) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 15033172054) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643271) (lf 891813890416492552) (lf 128108608643271) (lf 128108608643271)) (lf 3441009))) (node (node (node (lf 1089541) (lf 1116992772475125814) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 688180) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871749) (lf 1130496975025029142) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859795) (lf 6125012669280108625942) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 136348770959466) (lf 253969) (lf 253969)) (node (lf 105015777091735) (lf 8486367067296275890234) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704818709) (lf 16443179184) (lf 5704818709) (lf 5704818709)) (node (lf 3260681) (lf 972874287676063782) (lf 3260681) (lf 3260681))) (node (node (lf 1515671) (lf 125354795368476) (lf 1515671) (lf 1515671)) (node (lf 12953526449) (lf 981894677043822664) (lf 12953526449) (lf 12953526449)) (node (lf 123160269373598) (lf 1130534362850115672) (lf 123160269373598) (lf 123160269373598)) (node (lf 3178821) (lf 1071971072872398928) (lf 3178821) (lf 3178821))) (node (node (lf 1843359) (lf 94563771777068) (lf 1843359) (lf 1843359)) (node (lf 57730333745223) (lf 136354475212896) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870067985174806694) (lf 7674737322161552801800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 109960223178824) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 8043618185729653817398) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 1130496975293464602) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 7305766419586253045782) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 7527046286976412385308) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 1008908578226700346) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 138004279984232) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227925) (lf 855780697632653354) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 100061195714600) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 981896874993303628) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 7305586267904576503816) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 8560226106682844512324) (lf 3244369) (lf 3244369))) (node (node (lf 11208532131) (lf 109962706092076) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 134701986676744) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047028777) (lf 6272640659568023879692) (lf 7047028777) (lf 7047028777)) (lf 94567328481320))) (node (node (node (lf 9740205138888510980100) (lf 1106004) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 8043699250522946633782) (lf 4228243499) (lf 4228243499)) (node (lf 8781650092566125297862) (lf 1130511269615927332) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056379) (lf 891809493577941018) (lf 2056379) (lf 2056379))) (node (node (lf 1812111379) (lf 100066027552796) (lf 1812111379) (lf 1812111379)) (node (lf 12953559197) (lf 981890277923520576) (lf 12953559197) (lf 12953559197)) (node (lf 6107521051) (lf 1130517868430622782) (lf 6107521051) (lf 6107521051)) (node (lf 3309863) (lf 891817191635730494) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 1026930672914726952) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 119853881704532) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603338648727093284) (lf 828753600028393480) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391845)) (node (node (lf 29140078338053) (lf 8486529189186280128556) (lf 29140078338053) (lf 29140078338053)) (node (lf 8560226109437932765320) (lf 1130485979237498892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676941) (lf 1071957875780075532) (lf 15906676941) (lf 15906676941)) (lf 9329000488)))) (node (node (node (node (lf 1597573) (lf 126452897726516) (lf 1597573) (lf 1597573)) (node (lf 126455045701766) (lf 981894675969933364) (lf 126455045701766) (lf 126455045701766)) (node (lf 981897982089117834) (lf 1130507970007253012) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023669) (lf 7674701299961603538964) (lf 2023669) (lf 2023669))) (node (node (lf 81000834017446539126980612) (lf 1117015862219309152) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837769598262853778) (lf 1008906379203444790) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008921229187940496) (lf 134701986955306) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3285391) (lf 882806693040783396) (lf 3285391) (lf 3285391))) (node (node (lf 10256632915856606773254) (lf 85767679016988) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015844192414) (lf 918844280784126024) (lf 105015844192414) (lf 105015844192414)) (node (lf 1826911) (lf 1130517869235929162) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 972885284000301124) (lf 3359035) (lf 3359035))) (node (node (lf 1564831) (lf 1035951066443415592) (lf 1564831) (lf 1564831)) (node (lf 8486430125394151096454) (lf 868438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288199) (lf 999900281473581064) (lf 135805324288199) (lf 135805324288199)) (lf 3359091))) (node (node (node (lf 4630585349) (lf 918836587893719098) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 1026943867054456884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323533) (lf 1130507970141470742) (lf 130306155323533) (lf 130306155323533)) (node (lf 2040053) (lf 792723704437309462) (lf 2040053) (lf 2040053))) (node (node (lf 647215) (lf 16644137080) (lf 647215) (lf 647215)) (node (lf 105015642742935) (lf 8043681238323460374586) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775720983) (lf 134703329181764) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 891813892429758502) (lf 3195149) (lf 3195149))) (node (node (lf 1220745) (lf 864785690750451752) (lf 1220745) (lf 1220745)) (node (lf 9445602264933595545776) (lf 123158724870216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 828739306377019400) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 1071984267011932264) (lf 3162439) (lf 3162439))) (node (node (lf 1843357) (lf 819749695819005996) (lf 1843357) (lf 1843357)) (node (lf 57729796874309) (lf 15301689444) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498665) (lf 8781541966586139164680) (lf 57731273498665) (lf 57731273498665)) (lf 112159246352395))) (node (node (node (lf 1105927) (lf 981896878281670732) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 102266795671606) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1130511268944838682) (lf 7449731143) (lf 7449731143)) (node (lf 206716307046488) (lf 8560199059796312801302) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 9731940489) (lf 774704904928591900) (lf 9731940489) (lf 9731940489)) (node (lf 1414162721943142426) (lf 126456320278586) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691792317210438565960) (lf 134703329247300) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3277079) (lf 1044931881982558250) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 1116992771199516712) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 119860458373196) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 8191029983444245594120) (lf 7181492323) (lf 7181492323)) (node (lf 3359063) (lf 7969930297422576746566) (lf 3359063) (lf 3359063))) (node (node (lf 11476983971) (lf 112161729380396) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906183) (lf 1130507969201946632) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608659657) (lf 7453250294686092181516) (lf 128108608659657) (lf 128108608659657)) (lf 102263909990440))) (node (node (node (lf 13490004101) (lf 123154631229526) (lf 13490004101) (lf 13490004101)) (node (lf 7449600047) (lf 981884780365381686) (lf 7449600047) (lf 7449600047)) (node (lf 6510223437) (lf 1130525563267301412) (lf 6510223437) (lf 6510223437)) (node (lf 2105581) (lf 8191210137324945391642) (lf 2105581) (lf 2105581))) (node (node (lf 12013707411) (lf 864776895999770652) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244527) (lf 105560230494272) (lf 35738356244527) (lf 35738356244527)) (node (lf 120410684874907) (lf 1130534361105285182) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522857) (lf 936856486444400708) (lf 3522857) (lf 3522857))) (node (node (lf 10537361557) (lf 112155823800360) (lf 10537361557) (lf 10537361557)) (node (lf 918844288368394372) (lf 1117015860944044116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229124) (lf 8781397851398063046664) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359079)) (node (node (lf 125905692565667) (lf 11543593004) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 1130496974353940492) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 7674521155976508391444) (lf 1957999) (lf 1957999)) (lf 1138728))))) (node (node (node (node (node (lf 155653) (lf 94567328825388) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 12214255668) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 1130512367516958732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902862) (lf 828753600833699860) (lf 16040902862) (lf 16040902862))) (node (node (lf 221195) (lf 136348502523990) (lf 221195) (lf 221195)) (node (lf 12886352016) (lf 1116992771199762486) (lf 12886352016) (lf 12886352016)) (node (lf 123709085573325) (lf 134702523793446) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058959936815292) (lf 828753601907441700) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 14161240211) (lf 900805693018800156) (lf 14161240211) (lf 14161240211)) (node (lf 11732417495893935505438) (lf 119859653066816) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9224371956382669815962) (lf 1130525565414785092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391789) (lf 1044943977013116998) (lf 3391789) (lf 3391789))) (node (node (lf 12684861581) (lf 125351037141032) (lf 12684861581) (lf 12684861581)) (node (lf 1630279) (lf 868436) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 855780695350951944) (lf 1892455) (lf 1892455)) (lf 3391851))) (node (node (node (lf 1204363) (lf 837769595577647158) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 13690830900) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 1103503964429336596) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 7674737328758622568468) (lf 2056439) (lf 2056439))) (node (node (lf 112711552835717) (lf 15301927012) (lf 112711552835717) (lf 112711552835717)) (node (lf 30239992635415) (lf 1035927976967716918) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569923) (lf 1130512369530224682) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 792727004045983782) (lf 3449251) (lf 3449251))) (node (node (lf 12282159251) (lf 10469670940) (lf 12282159251) (lf 12282159251)) (node (lf 106115691389105) (lf 109956934828104) (lf 106115691389105) (lf 106115691389105)) (node (lf 105784551419033653416149022) (lf 1130522267685158992) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 1044943977549987910) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 15301640232) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 126458467762266) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 7674701293364533772296) (lf 135805726941351) (lf 135805726941351)) (lf 3408249))) (node (node (node (lf 4630683653) (lf 1116994971498381370) (lf 4630683653) (lf 4630683653)) (node (lf 837764100167843978) (lf 1117018059967332404) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062962225558880396) (lf 1130517865746268182) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147447) (lf 891809493309505558) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 85767544438812) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 12482936890) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 134704134488144) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 1044936279760633894) (lf 3211535) (lf 3211535))) (node (node (lf 1515657) (lf 109955995041832) (lf 1515657) (lf 1515657)) (node (lf 6644359235) (lf 136352864600136) (lf 6644359235) (lf 6644359235)) (node (lf 15101321425) (lf 7305577260705321746440) (lf 15101321425) (lf 15101321425)) (node (lf 3342663) (lf 8191246185913173721150) (lf 3342663) (lf 3342663))) (node (node (lf 1843393) (lf 7527136367765052981292) (lf 1843393) (lf 1843393)) (node (lf 57730333810761) (lf 1130480481410842632) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032805) (lf 8781650052977196253192) (lf 8121032805) (lf 8121032805)) (lf 819740903416971292))) (node (node (node (lf 1122439) (lf 9328836692) (lf 1122439) (lf 1122439)) (node (lf 6936768500368374268044) (lf 900819986669961270) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 1130525562596212762) (lf 16040730831) (lf 16040730831)) (node (lf 136904835801273) (lf 6272640667264605274138) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879456905) (lf 85769020932124) (lf 11879456905) (lf 11879456905)) (node (lf 9224227824150619963546) (lf 8265042170506912530496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272265) (lf 138003206307928) (lf 15101272265) (lf 15101272265)) (node (lf 3244315) (lf 108864000622662) (lf 3244315) (lf 3244315))) (node (node (lf 120409073885339) (lf 1008911876090232872) (lf 120409073885339) (lf 120409073885339)) (node (lf 97926090784102505085681668) (lf 1117004865827848268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 8781343808202534502408) (lf 15504007363) (lf 15504007363)) (node (lf 3342681) (lf 8560226109981379395658) (lf 3342681) (lf 3342681))) (node (node (lf 8338730055520019054755) (lf 1116987273641623596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668906181) (lf 1130514566271811592) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129425608) (lf 1044931879969292300) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9328820264)))) (node (node (node (node (lf 548883) (lf 11543863340) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 1008911876090232884) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 1130534357749841932) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449944145) (lf 891809493175287828) (lf 7449944145) (lf 7449944145))) (node (node (lf 1269899) (lf 119856096428122) (lf 1269899) (lf 1269899)) (node (lf 3557187619) (lf 1116992771199778870) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556881) (lf 1130512369261789222) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303889002688) (lf 855780697230000164) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10182836931262867980292) (lf 109961632350236) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115691405471) (lf 123158187999296) (lf 106115691405471) (lf 106115691405471)) (node (lf 745501) (lf 1130517868967493702) (lf 745501) (lf 745501)) (node (lf 3375413) (lf 1071984266475061352) (lf 3375413) (lf 3375413))) (node (node (lf 4228112411) (lf 123151745466408) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 1026943867054456918) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 972874285662797832) (lf 61029808136231) (lf 61029808136231)) (lf 3309935))) (node (node (node (lf 1597587) (lf 981884783653765174) (lf 1597587) (lf 1597587)) (node (lf 1333122667058069512) (lf 125351037141044) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 114912724082885) (lf 1130488178931875862) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056419) (lf 7969930269934786052116) (lf 2056419) (lf 2056419))) (node (node (lf 7527046280383705464964) (lf 15436144742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512780695877238806) (lf 7527136375461634375738) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973385285) (lf 1130525563669954602) (lf 5973385285) (lf 5973385285)) (node (lf 3178761) (lf 8191120071929467584550) (lf 3178761) (lf 3178761))) (node (node (lf 12416376981) (lf 119857237147676) (lf 12416376981) (lf 12416376981)) (node (lf 106115557171377) (lf 1008916274136924232) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195727) (lf 1103503968992739416) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473729) (lf 972891881070067792) (lf 3473729) (lf 3473729))) (node (node (lf 12953313437) (lf 16643981352) (lf 12953313437) (lf 12953313437)) (node (lf 48933703852103) (lf 125359358771296) (lf 48933703852103) (lf 48933703852103)) (node (lf 8781695141208057757862) (lf 7969876220142187741192) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 12886007872) (lf 13221568645) (lf 13221568645)) (node (lf 164929764409380) (lf 7527109351664846848054) (lf 164929764409380) (lf 164929764409380)) (node (lf 5436465223) (lf 1130534358420930582) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 891813891356016662) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 1116978477548240924) (lf 1695879) (lf 1695879)) (node (lf 16711622839) (lf 8486484160886587736122) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348809) (lf 134705074012254) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326223) (lf 8191210143922015158310) (lf 3326223) (lf 3326223))) (node (node (lf 972878684649324680) (lf 136347495333928) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15235326147) (lf 112157300260940) (lf 15235326147) (lf 15235326147)) (node (lf 17248821465) (lf 792716006916276232) (lf 17248821465) (lf 17248821465)) (node (lf 3293515) (lf 7969885260326791331908) (lf 3293515) (lf 3293515))) (node (node (lf 2617548835) (lf 9150449846254446313516) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 1130493675550572552) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731139051561) (lf 8559964867118130970636) (lf 57731139051561) (lf 57731139051561)) (lf 1116978478823964700))) (node (node (node (lf 1122313) (lf 9329000532) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 109963377180726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 138000521789476) (lf 14966972615) (lf 14966972615)) (node (lf 9187586568371679461560) (lf 7453232287984164061210) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14027202705) (lf 7379517370382741323804) (lf 14027202705) (lf 14027202705)) (node (lf 12685107373) (lf 8265060184905422045248) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1130511271360757822) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 122058140155998) (lf 3162407) (lf 3162407))) (node (node (lf 8043618171440365453450) (lf 12885426216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112713432342723) (lf 136347495612500) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603338648727339076) (lf 7305649318299359805448) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3318163) (lf 8560289168072744091736) (lf 3318163) (lf 3318163))) (node (node (lf 29140078370853) (lf 119858310889516) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035209) (lf 1103509461182251016) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630363545429098570) (lf 936849886958714892) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 125353654517800)))) (node (node (node (node (lf 1138821) (lf 9060401204) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 12885426228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 134701986775060) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 891813891221798932) (lf 974899) (lf 974899))) (node (node (lf 42334217805837) (lf 1026943869671735392) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 119858981978166) (lf 12282388627) (lf 12282388627)) (node (lf 941365585509941392) (lf 1130525563401519142) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227907) (lf 936845490522816548) (lf 3227907) (lf 3227907))) (node (node (lf 10537312389) (lf 8486421093999130017820) (lf 10537312389) (lf 10537312389)) (node (lf 105565935583414) (lf 126456722931776) (lf 105565935583414) (lf 105565935583414)) (node (lf 696397) (lf 1103509465343000646) (lf 696397) (lf 696397)) (node (lf 3522869) (lf 891820490707484740) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 119853881704488) (lf 6375858207) (lf 6375858207)) (node (lf 127007083520195) (lf 1117018059967332438) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608643239) (lf 909828288926007304) (lf 128108608643239) (lf 128108608643239)) (lf 3457393))) (node (node (node (lf 872488965) (lf 12214919222) (lf 872488965) (lf 872488965)) (node (lf 58827831861283) (lf 125351037157428) (lf 58827831861283) (lf 58827831861283)) (node (lf 112713566560397) (lf 134701986791446) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 7010456384819777716246) (lf 1859763) (lf 1859763))) (node (node (lf 385041) (lf 1106026) (lf 385041) (lf 385041)) (node (lf 101717107859607) (lf 864793390150582330) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544182333624451366932) (lf 16845832368) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293449) (lf 1044931881714122790) (lf 3293449) (lf 3293449))) (node (node (lf 1777815) (lf 126454307012636) (lf 1777815) (lf 1777815)) (node (lf 141300197695665) (lf 9150566955237920948296) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926708908190) (lf 1130534363252768862) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195205) (lf 1044953873154637912) (lf 3195205) (lf 3195205))) (node (node (lf 15101075615) (lf 1008900880973856812) (lf 15101075615) (lf 15101075615)) (node (lf 48933166964745) (lf 1035953265735155812) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 7969885227341442498568) (lf 1908841) (lf 1908841)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 1117002667811340360) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 8264979114614571089974) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 138000521707546) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264484952) (lf 7969849206241004863510) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1140957193) (lf 774704903452196892) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 123157785346106) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 134706147754094) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 891809494651682858) (lf 3162391) (lf 3162391))) (node (node (lf 50031738740763) (lf 1008906378532012072) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 13690912844) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 7453160220494521352200) (lf 6913040483) (lf 6913040483)) (node (lf 3342673) (lf 8191327254005001420868) (lf 3342673) (lf 3342673))) (node (node (lf 11476967587) (lf 918828887621337132) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013063) (lf 138000521560072) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500509225) (lf 828753600296828940) (lf 66527500509225) (lf 66527500509225)) (lf 9060122664))) (node (node (node (lf 79791760605864921497911300) (lf 688139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 8265060179407863906358) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 1130512369127571492) (lf 1712209) (lf 1712209)) (node (lf 2105595) (lf 891813891624452122) (lf 2105595) (lf 2105595))) (node (node (lf 1812127763) (lf 837755298369716252) (lf 1812127763) (lf 1812127763)) (node (lf 12684992669) (lf 1008911876090396736) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 1130522266477199422) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408169) (lf 972881984928546878) (lf 3408169) (lf 3408169))) (node (node (lf 1946378261) (lf 1035937872303685672) (lf 1946378261) (lf 1946378261)) (node (lf 125907571875973) (lf 1117012562409111636) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 7010510420318724866056) (lf 125909316706469) (lf 125909316706469)) (lf 3424613)) (node (node (lf 55528894341157) (lf 9150611975841031946284) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560262138234951729288) (lf 1130488178260787212) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676909) (lf 8560262104693537964044) (lf 15906676909) (lf 15906676909)) (lf 136348502523944)))) (node (node (node (node (lf 1138823) (lf 9329000500) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 1008916274136809524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 1103489670777962516) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 7305793440084505690132) (lf 2056437) (lf 2056437))) (node (node (lf 81000834017453136398098442) (lf 15033491552) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 169328347856932) (lf 9150593966940080570422) (lf 169328347856932) (lf 169328347856932)) (node (lf 1728595) (lf 138000521838634) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 891813892295540772) (lf 3293443) (lf 3293443))) (node (node (lf 10256777031044682629126) (lf 981870486714220572) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581121) (lf 8043699260418551283784) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 1130522267282505802) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391803) (lf 1044942878038360132) (lf 3391803) (lf 3391803))) (node (node (lf 1826975) (lf 1117015860944044072) (lf 1826975) (lf 1826975)) (node (lf 1035937878814244998) (lf 16643981398) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608413863) (lf 1044936277747367944) (lf 128108608413863) (lf 128108608413863)) (lf 3391859))) (node (node (node (lf 1409392645) (lf 102263910203450) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 123152416636980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 1130511268676403222) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007269) (lf 792724803948953622) (lf 2007269) (lf 2007269))) (node (node (lf 81605370723245044590002182) (lf 774704900767809564) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7010591510958326464662) (lf 8486403096093294919738) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 134703463399494) (lf 65426915254343) (lf 65426915254343)) (node (lf 3244301) (lf 909828290939273254) (lf 3244301) (lf 3244301))) (node (node (lf 1515669) (lf 1008900880973791272) (lf 1515669) (lf 1515669)) (node (lf 1597507) (lf 9150611991234194735176) (lf 1597507) (lf 1597507)) (node (lf 6510338129) (lf 7305541231908302716936) (lf 6510338129) (lf 6510338129)) (node (lf 3211591) (lf 7305793463174249873470) (lf 3211591) (lf 3211591))) (node (node (lf 12953297041) (lf 8264961094718503436332) (lf 12953297041) (lf 12953297041)) (node (lf 44535120437257) (lf 136354743648356) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032807) (lf 8191264170624869285896) (lf 8121032807) (lf 8121032807)) (lf 85770966990876))) (node (node (node (lf 73735) (lf 1035940073810214988) (lf 73735) (lf 73735)) (node (lf 130304007577765) (lf 7379562420672666271798) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 1130512368456482842) (lf 7449862223) (lf 7449862223)) (node (lf 141303956299993) (lf 7969930271034297679894) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1187981) (lf 9150359765465805717532) (lf 1187981) (lf 1187981)) (node (lf 105016045559963) (lf 1116994970223198266) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691900403601495457864) (lf 134703463465030) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293463) (lf 936849888971980842) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897477251082) (lf 12214255656) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412161093) (lf 9150593979034708475980) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024035) (lf 6051225685288554807304) (lf 6913024035) (lf 6913024035)) (node (lf 3178841) (lf 8560226107782356140102) (lf 3178841) (lf 3178841))) (node (node (lf 12013854883) (lf 94563772039212) (lf 12013854883) (lf 12013854883)) (node (lf 128106595147913) (lf 1103489669972656136) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 101166882062348) (lf 136904835915977) (lf 136904835915977)) (lf 105562444922920))) (node (node (node (lf 13490069641) (lf 125353386082390) (lf 13490069641) (lf 13490069641)) (node (lf 105564995944592) (lf 1008906378532257846) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223433) (lf 1130534359360454692) (lf 6510223433) (lf 6510223433)) (node (lf 2105533) (lf 8560181047596826542106) (lf 2105533) (lf 2105533))) (node (node (lf 14161191059) (lf 8043645193033766928412) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244511) (lf 12885590080) (lf 35738356244511) (lf 35738356244511)) (node (lf 1126021967331868874) (lf 1103490773510832196) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162411) (lf 972885283463430212) (lf 3162411) (lf 3162411))) (node (node (lf 10537361549) (lf 1008918473160097832) (lf 10537361549) (lf 10537361549)) (node (lf 8412634141899923931268) (lf 15033172052) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 7010528434717234380808) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408231)) (node (node (lf 125905692565637) (lf 136350985551916) (lf 125905692565637) (lf 125905692565637)) (node (lf 50032947060803) (lf 134701986709516) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449960551) (lf 8559982885914686996500) (lf 7449960551) (lf 7449960551)) (lf 94567328546860))))) (node (node (node (node (node (lf 286725) (lf 1008900883859898412) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 1116994970222805044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385855918090) (lf 1130514566540247052) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1958094) (lf 7674593213570546450452) (lf 1958094) (lf 1958094))) (node (node (lf 352267) (lf 1106006) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 12214501430) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 138001058676774) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018081) (lf 792727003911766052) (lf 17249018081) (lf 17249018081))) (node (node (lf 7748434236364146507923) (lf 900805693153017884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732417495893667069982) (lf 8412724209487914467392) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 794715) (lf 1103509465208782916) (lf 794715) (lf 794715)) (node (lf 3440941) (lf 972891880533196880) (lf 3440941) (lf 3440941))) (node (node (lf 846763051944411276) (lf 126450682986536) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687899719) (lf 16643981396) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 882802293115224072) (lf 61029942616135) (lf 61029942616135)) (lf 3441003))) (node (node (node (lf 1335435) (lf 864791188308672523) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 5772050484) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436448837) (lf 1130525562193559572) (lf 5436448837) (lf 5436448837)) (node (lf 2023651) (lf 7969885233938512265236) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 15301959780) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 126456051843126) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 1130514568553513002) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 828755801064947750) (lf 3482023) (lf 3482023))) (node (node (lf 819742003734659206) (lf 981870486714236956) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575609) (lf 1008916274136907848) (lf 12953575609) (lf 12953575609)) (node (lf 12913153249393756454942) (lf 1130525566220091472) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375425) (lf 1071965575314260038) (lf 3375425) (lf 3375425))) (node (node (lf 14966579351) (lf 1117019159478976552) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 14630600794) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143297191) (lf 7969849198544423469064) (lf 131407143297191) (lf 131407143297191)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 12483387450) (lf 9463472261) (lf 9463472261)) (node (lf 102266058326154) (lf 15301640244) (lf 102266058326154) (lf 102266058326154)) (node (lf 1062963875027648652) (lf 1103500666028621846) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7986798679) (lf 972874286602321942) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302667) (lf 981870486713860124) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 102261695627322) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 138002669371472) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 1071957877524906022) (lf 3244303) (lf 3244303))) (node (node (lf 1777801) (lf 5771788328) (lf 1777801) (lf 1777801)) (node (lf 13356277955) (lf 981896874993287244) (lf 13356277955) (lf 13356277955)) (node (lf 17248821471) (lf 7674512142180183867400) (lf 17248821471) (lf 17248821471)) (node (lf 3162443) (lf 7969930293024530235454) (lf 3162443) (lf 3162443))) (node (node (lf 15101075601) (lf 864785692092792876) (lf 15101075601) (lf 15101075601)) (node (lf 48933703852041) (lf 1103463281693196296) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258185) (lf 792714907673067532) (lf 7047258185) (lf 7047258185)) (lf 85771235786780))) (node (node (node (lf 1237127) (lf 123154631229524) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 900819986804178998) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 1130531060154433562) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812360920) (lf 828753601236353050) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14026940553) (lf 1116978477548339228) (lf 14026940553) (lf 14026940553)) (node (lf 9224218816401005428890) (lf 9150485886046581620800) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711950553) (lf 138003608961118) (lf 16711950553) (lf 16711950553)) (node (lf 3293467) (lf 111063023878218) (lf 3293467) (lf 3293467))) (node (node (lf 6862900449933387776138) (lf 1026926274868150312) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97926681079912863791333380) (lf 119852807929940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 6272631650169745866760) (lf 15504007331) (lf 15504007331)) (node (lf 3162463) (lf 8560262138778398425162) (lf 3162463) (lf 3162463))) (node (node (lf 1351717) (lf 11543412780) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 1130517864806744072) (lf 119310502109321) (lf 119310502109321)) (node (lf 136355080093896) (lf 882806691430170636) (lf 136355080093896) (lf 136355080093896)) (lf 9060401192)))) (node (node (node (node (lf 548899) (lf 102263909990452) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 1026926274868150324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410282221763) (lf 1130485979774369812) (lf 120410282221763) (lf 120410282221763)) (node (lf 24696963176) (lf 936845489449074708) (lf 24696963176) (lf 24696963176))) (node (node (lf 1400971) (lf 1117012563684425818) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 12214517814) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 1130514568285077542) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162371) (lf 882802294994272292) (lf 3162371) (lf 3162371))) (node (node (lf 10182981046450943836164) (lf 918820091528314908) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691372703) (lf 8486529200181396406336) (lf 106115691372703) (lf 106115691372703)) (node (lf 794709) (lf 1103500669249847366) (lf 794709) (lf 794709)) (node (lf 3391797) (lf 891817192172601406) (lf 3391797) (lf 3391797))) (node (node (lf 6375596059) (lf 125351037157416) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821732469624815622) (lf 1035951066443415638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 1044931879700856840) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375473))) (node (node (node (lf 1597603) (lf 1008906381418037302) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 7114227764) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 1130493676490096662) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056403) (lf 8560226080294565445652) (lf 2056403) (lf 2056403))) (node (node (lf 7527046286980976582794) (lf 15435874315) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101717107957927) (lf 864793388674187322) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385237) (lf 1130531061228175402) (lf 5973385237) (lf 5973385237)) (node (lf 3211529) (lf 101166882275366) (lf 3211529) (lf 3211529))) (node (node (lf 14563860629) (lf 123155772080156) (lf 14563860629) (lf 14563860629)) (node (lf 12953559225) (lf 1117002666804428872) (lf 12953559225) (lf 12953559225)) (node (lf 123160269373646) (lf 1130525566756962392) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522881) (lf 999913478834339920) (lf 3522881) (lf 3522881))) (node (node (lf 15100797085) (lf 864785690750517292) (lf 15100797085) (lf 15100797085)) (node (lf 57729796874311) (lf 126458870415456) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076843046387410583718) (lf 8560172030501967134728) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 12886040640) (lf 10000375941) (lf 10000375941)) (node (lf 1351104630041640972) (lf 837769591886659638) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376005711) (lf 1130493676758532122) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 936849887629803542) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695903) (lf 10469310492) (lf 1695903) (lf 1695903)) (node (lf 16711688377) (lf 981886980462428218) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769431) (lf 138003608895582) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 8560262118987189125158) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 426024) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 1117004865827668044) (lf 13624729795) (lf 13624729795)) (node (lf 17248821457) (lf 828744803935240200) (lf 17248821457) (lf 17248821457)) (node (lf 3178833) (lf 8560181070686570725444) (lf 3178833) (lf 3178833))) (node (node (lf 2885984291) (lf 105564659515436) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125765) (lf 1130494775062216712) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121032777) (lf 6125012663782550487052) (lf 8121032777) (lf 8121032777)) (lf 10469212171))) (node (node (node (lf 40134926016521) (lf 136348502523988) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709976289488437388) (lf 918834385179476022) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 138001058660388) (lf 16040714439) (lf 16040714439)) (node (lf 9445854496202495295672) (lf 8191102050933888303130) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1204243) (lf 819740899725983772) (lf 1204243) (lf 1204243)) (node (lf 12685107357) (lf 8486421113790339317824) (lf 12685107357) (lf 12685107357)) (node (lf 6376087627) (lf 1130512370872401982) (lf 6376087627) (lf 6376087627)) (node (lf 3211559) (lf 127555698294888) (lf 3211559) (lf 3211559))) (node (node (lf 8043618172539877081226) (lf 109956800512040) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907571876035) (lf 704596) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603338648727339044) (lf 6272640657369000624136) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342687)) (node (node (lf 55528357437477) (lf 8412724198492798189612) (lf 55528357437477) (lf 55528357437477)) (node (lf 8560262142083443769540) (lf 1130531058946473992) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1630363545429098538) (lf 972878683977744396) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 126452897726504)))) (node (node (node (node (lf 1204357) (lf 125351036878859) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 918844280247222324) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982156300426) (lf 138000521658388) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811059) (lf 936849887495585812) (lf 811059) (lf 811059))) (node (node (lf 80999653353768227677749252) (lf 1035951068926492768) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 8412724203990356328502) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322190992) (lf 1130531060959739942) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3252619) (lf 972874287541846052) (lf 3252619) (lf 3252619))) (node (node (lf 85771907383428) (lf 9150503880653881835548) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565935583390) (lf 12885770304) (lf 105565935583390) (lf 105565935583390)) (node (lf 696349) (lf 1130531063107223622) (lf 696349) (lf 696349)) (node (lf 3359031) (lf 909834889216999492) (lf 3359031) (lf 3359031))) (node (node (lf 1302683) (lf 14630469672) (lf 1302683) (lf 1302683)) (node (lf 127007486189767) (lf 15301640278) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777095) (lf 936849886690279432) (lf 131407277777095) (lf 131407277777095)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 12214255627) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 704564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323589) (lf 138000521674774) (lf 130306155323589) (lf 130306155323589)) (node (lf 1728691) (lf 8191048005539336503318) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 1138794) (lf 647185) (lf 647185)) (node (lf 105015642841255) (lf 105565599039546) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106587207) (lf 134702926528574) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326217) (lf 855785095410728998) (lf 3326217) (lf 3326217))) (node (node (lf 12416376969) (lf 10469851164) (lf 12416376969) (lf 12416376969)) (node (lf 17248559289) (lf 119860189937736) (lf 17248559289) (lf 17248559289)) (node (lf 123160269275294) (lf 1130534363923857512) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227973) (lf 1071975470918910040) (lf 3227973) (lf 3227973))) (node (node (lf 1286289) (lf 1116987273641361452) (lf 1286289) (lf 1286289)) (node (lf 57729259986953) (lf 9150621013826612281444) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274597) (lf 8191246156226359771144) (lf 7047274597) (lf 7047274597)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 1117002668079775816) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 8486340043499488362550) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 138001058578458) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161192) (lf 8191210135125922136086) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5435957261) (lf 8043555121041219354652) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814629418) (lf 125356808634426) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865737) (lf 138004682637422) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 909823893161197610) (lf 3211543) (lf 3211543))) (node (node (lf 50031738707987) (lf 1026920777309929512) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 8265123241897275113548) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 7674521149379438624776) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 8560262135479863541828) (lf 3391829) (lf 3391829))) (node (node (lf 12013838499) (lf 8043699245025388494892) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035271) (lf 134702523547656) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 792727002301153292) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 9328558120))) (node (node (node (lf 9740205152082650513412) (lf 1138772) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228243495) (lf 8486421108292781178934) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 1130514568150859812) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056429) (lf 936849887898239002) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 1026926274868314176) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 1130525565012131902) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424553) (lf 1044939578966605886) (lf 3424553) (lf 3424553))) (node (node (lf 1946378253) (lf 1117002666804314152) (lf 1946378253) (lf 1946378253)) (node (lf 125907840311429) (lf 14630469716) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474179749) (lf 7305658325498614562824) (lf 128108474179749) (lf 128108474179749)) (lf 3457381)) (node (node (lf 88253503491431971867082756) (lf 125355869110316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560262142083443769480) (lf 1130493675819008012) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906480301) (lf 792716007721582612) (lf 15906480301) (lf 15906480301)) (lf 136348770959400)))) (node (node (node (node (lf 1204359) (lf 136348502523956) (lf 1204359) (lf 1204359)) (node (lf 126456052375686) (lf 1117002666804314164) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535388921925) (lf 1103490770289606676) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 7674728321559367811092) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017453136196747268) (lf 125353654567012) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 169328347856916) (lf 123157516910646) (lf 169328347856916) (lf 169328347856916)) (node (lf 5839167571) (lf 138001058709546) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 936849888569327652) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044238822162438) (lf 1008892084881096732) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 21475369022) (lf 8265060189303468556360) (lf 21475369022) (lf 21475369022)) (node (lf 53332690034719) (lf 1130525565817438282) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244351) (lf 936857586492899398) (lf 3244351) (lf 3244351))) (node (node (lf 10671579287) (lf 15033172008) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177416278150) (lf 123159932829786) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143526599) (lf 1071957875511640072) (lf 131407143526599) (lf 131407143526599)) (lf 3424627))) (node (node (node (lf 2483134469) (lf 981886982677020730) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 1117015860944044084) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027697860) (lf 1103490770423824406) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023543) (lf 828753600967917590) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 85765396955164) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 109963645616186) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 138001998282822) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 936849888703545382) (lf 3260685) (lf 3260685))) (node (node (lf 1777813) (lf 1116987273641295912) (lf 1777813) (lf 1777813)) (node (lf 4765294659) (lf 125357748158536) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 792714907404632072) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227975) (lf 7969876249829001691198) (lf 3227975) (lf 3227975))) (node (node (lf 15100780689) (lf 8486322023603420708908) (lf 15100780689) (lf 15100780689)) (node (lf 57730333745221) (lf 15435907174) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274569) (lf 7969930263337716285448) (lf 7047274569) (lf 7047274569)) (lf 85771235426332))) (node (node (node (lf 188423) (lf 1117004866834595916) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 864791189650931766) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 1130514567479771162) (lf 14027448523) (lf 14027448523)) (node (lf 136905775456441) (lf 8560226081394077073430) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 12483117114) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987498056) (lf 138002266783818) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326231) (lf 1044936280029069354) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897410068490) (lf 981886979388424232) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 123158993305676) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 6272586614173472079880) (lf 15504023779) (lf 15504023779)) (node (lf 3211609) (lf 8560262136579375169606) (lf 3211609) (lf 3211609))) (node (node (lf 15235080355) (lf 981879282807242796) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013061) (lf 1130511267736879112) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835899593) (lf 855780695619387404) (lf 136904835899593) (lf 136904835899593)) (lf 112159246352424))) (node (node (node (lf 900799099506311300) (lf 125353654517846) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12886352044) (lf 1026920777310175286) (lf 12886352044) (lf 12886352044)) (node (lf 5436416017) (lf 1130496976098770982) (lf 5436416017) (lf 5436416017)) (node (lf 2007277) (lf 8560262112390119358490) (lf 2007277) (lf 2007277))) (node (node (lf 10403111059) (lf 8486367050803601473564) (lf 10403111059) (lf 10403111059)) (node (lf 34638576148527) (lf 1008911876090413120) (lf 34638576148527) (lf 34638576148527)) (node (lf 1126021967331868826) (lf 1130512371275055172) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195179) (lf 936857585956028486) (lf 3195179) (lf 3195179))) (node (node (lf 12684861595) (lf 1117004865827602472) (lf 12684861595) (lf 12684861595)) (node (lf 1026930679425286276) (lf 1117018059967332436) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003056068993060733092) (lf 7305676339897124077576) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457383)) (node (node (lf 94569074278532) (lf 100061195714612) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 138000521592844) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833839) (lf 792723704303091732) (lf 61030076833839) (lf 61030076833839)) (lf 819749699509993516))))) (node (node (node (node (node (lf 548869) (lf 1026915282369413164) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 12482723892) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385788735498) (lf 1130517865075179532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040902862) (lf 7674611227969055965204) (lf 16040902862) (lf 16040902862))) (node (node (lf 614411) (lf 1026940571136852058) (lf 614411) (lf 614411)) (node (lf 3691421747) (lf 981884780365398070) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 1130507971215212582) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018049) (lf 7010528450110397169700) (lf 17249018049) (lf 17249018049))) (node (node (lf 1220629) (lf 8043681221830785957916) (lf 1220629) (lf 1220629)) (node (lf 11732412989545260630046) (lf 8486511185782886891584) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 745557) (lf 1130534361507938372) (lf 745557) (lf 745557)) (node (lf 3457325) (lf 999917876343980120) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 136347495596072) (lf 1302559) (lf 1302559)) (node (lf 56630687883331) (lf 119853881704534) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616103) (lf 891809492369981448) (lf 61029942616103) (lf 61029942616103)) (lf 3539307))) (node (node (node (lf 1597579) (lf 900819990092513334) (lf 1597579) (lf 1597579)) (node (lf 1333122667058085924) (lf 119852807913524) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 44535388872717) (lf 1130531059751780372) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 8560181044298291658772) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 126453166194790) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65425170161687) (lf 12214681654) (lf 65425170161687) (lf 65425170161687)) (node (lf 119860928987282) (lf 1130517867088445482) (lf 119860928987282) (lf 119860928987282)) (node (lf 3514795) (lf 7010528451209908797478) (lf 3514795) (lf 3514795))) (node (node (lf 1237141) (lf 10469687324) (lf 1237141) (lf 1237141)) (node (lf 12953575601) (lf 1117002666804412488) (lf 12953575601) (lf 12953575601)) (node (lf 12913153249393488019486) (lf 1130531063778312272) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3408193) (lf 936859785516154954) (lf 3408193) (lf 3408193))) (node (node (lf 14966841503) (lf 15435874344) (lf 14966841503) (lf 14966841503)) (node (lf 57729259987013) (lf 136354072559706) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394310) (lf 7305793433487435923464) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 981890281211904064) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 15435874356) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1103503964563554326) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 999895884366594070) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 1026906483658653724) (lf 1695883) (lf 1695883)) (node (lf 12953526455) (lf 12482953274) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 134704671359064) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260687) (lf 7305766428382346068006) (lf 3260687) (lf 3260687))) (node (node (lf 1777849) (lf 123151745187880) (lf 1777849) (lf 1777849)) (node (lf 13624713411) (lf 1008918473160163404) (lf 13624713411) (lf 13624713411)) (node (lf 141302345441489) (lf 7969660047360073564168) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195211) (lf 8191327250706466537534) (lf 3195211) (lf 3195211))) (node (node (lf 1008911880251736208) (lf 8265006130714777223212) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 57729796874249) (lf 1130485978969063432) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258153) (lf 828743704692031500) (lf 7047258153) (lf 7047258153)) (lf 85770967367708))) (node (node (node (lf 1368199) (lf 126452897726548) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 8265042165009354391606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 1130534358689366042) (lf 14966972619) (lf 14966972619)) (node (lf 9445854497302812360888) (lf 7010510430214329516058) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1450129) (lf 10469408796) (lf 1450129) (lf 1450129)) (node (lf 9224227823600260169882) (lf 109964048269376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711885001) (lf 138004280049768) (lf 16711885001) (lf 16711885001)) (node (lf 3195173) (lf 114361558761552) (lf 3195173) (lf 3195173))) (node (node (lf 8043492070650799079562) (lf 1035933474257109032) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681115941660810297348) (lf 123151745466452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 792723703497785352) (lf 1876069) (lf 1876069)) (node (lf 3211615) (lf 8191327260602071187536) (lf 3211615) (lf 3211615))) (node (node (lf 29139809902627) (lf 1026915279752052780) (lf 29139809902627) (lf 29139809902627)) (node (lf 128106595131529) (lf 1130522262853320712) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355080077512) (lf 891813890684928012) (lf 136355080077512) (lf 136355080077512)) (lf 9328836648)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159514787892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1035933474257109044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416439491) (lf 1130494775867523092) (lf 120410416439491) (lf 120410416439491)) (node (lf 24696914000) (lf 972874286468104212) (lf 24696914000) (lf 24696914000))) (node (node (lf 1663115) (lf 14630838362) (lf 1663115) (lf 1663115)) (node (lf 12550856883) (lf 8265123229802647207990) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322191048) (lf 1130517866820010022) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3187075) (lf 891809494249029668) (lf 3187075) (lf 3187075))) (node (node (lf 10182981059645083369476) (lf 8043699236229295472668) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015911309471) (lf 125357211287616) (lf 105015911309471) (lf 105015911309471)) (node (lf 794701) (lf 1103503967784779846) (lf 794701) (lf 794701)) (node (lf 3424565) (lf 936853188446388286) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 136347495612456) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 1117015860944044118) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214755541699262988326) (lf 882806691161735176) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408241))) (node (node (node (lf 7158066364012550996100) (lf 100064887128118) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 136347495596084) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 1130494776001740822) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056371) (lf 8781587009179482718228) (lf 2056371) (lf 2056371))) (node (node (lf 7527046286980775231620) (lf 15436177510) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091751) (lf 8265006138411358617658) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 1130534359763107882) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 891809494383247398) (lf 3227913) (lf 3227913))) (node (node (lf 1237129) (lf 9150611967044938924060) (lf 1237129) (lf 1237129)) (node (lf 12953559217) (lf 13422477384) (lf 12953559217) (lf 12953559217)) (node (lf 1008928926708908190) (lf 1130531064315183192) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3547567) (lf 1044949475108126800) (lf 3547567) (lf 3547567))) (node (node (lf 1581215) (lf 94563637559340) (lf 1581215) (lf 1581215)) (node (lf 44535120453641) (lf 15033253984) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 7453376393276635529224) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 109960223162440) (lf 11074117765) (lf 11074117765)) (node (lf 164929764360204) (lf 837769592020877366) (lf 164929764360204) (lf 164929764360204)) (node (lf 7449747535) (lf 1130494776270176282) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 1044936278686892054) (lf 16577781943) (lf 16577781943))) (node (node (lf 927828394321723526) (lf 774704901304713244) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 136352328261814) (lf 119859250413626) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882121) (lf 134705745100904) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195157) (lf 101166882308138) (lf 3195157) (lf 3195157))) (node (node (lf 50029725442067) (lf 900819985864507432) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161600707) (lf 13690896460) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564909264) (lf 7231799291609604079624) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211601) (lf 7969930296323065118788) (lf 3211601) (lf 3211601))) (node (node (lf 2886000675) (lf 9150485875051465343020) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147973) (lf 1130496974085505032) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032745) (lf 792723703766220812) (lf 8121032745) (lf 8121032745)) (lf 10470121500))) (node (node (node (lf 9740061023700435124228) (lf 136348770959444) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 918834385313693750) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 1130507971080994852) (lf 16040845519) (lf 16040845519)) (node (lf 2056411) (lf 101166882177050) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 8264961085922410414108) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 105558888316992) (lf 12953559213) (lf 12953559213)) (node (lf 6376087579) (lf 1130514569895690302) (lf 6376087579) (lf 6376087579)) (node (lf 3227943) (lf 130854233178222) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 109956934729768) (lf 1286173) (lf 1286173)) (node (lf 125907840311491) (lf 1008926169741606996) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134550210374361710628) (lf 792724803009429512) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3375461)) (node (node (lf 55528894308389) (lf 123156845821996) (lf 55528894308389) (lf 55528894308389)) (node (lf 7969930299079227113608) (lf 1130534357481406472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1630361895557480490) (lf 1044936278015803404) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126453166161960)))) (node (node (node (node (lf 1335429) (lf 125353654517812) (lf 1335429) (lf 1335429)) (node (lf 100066766635142) (lf 109956800512052) (lf 100066766635142) (lf 100066766635142)) (node (lf 981896882577490058) (lf 138001058529300) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1666396739890462770) (lf 1044936278552674324) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81000833945388945089052676) (lf 123154631311456) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 8486511180285328752694) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322158224) (lf 1130534359494672422) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260675) (lf 1044931881579905060) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 112160655638556) (lf 1237015) (lf 1237015)) (node (lf 105565935550622) (lf 136352327729216) (lf 105565935550622) (lf 105565935550622)) (node (lf 630813) (lf 1130534361642156102) (lf 630813) (lf 630813)) (node (lf 3408183) (lf 936856486981271620) (lf 3408183) (lf 3408183))) (node (node (lf 1302679) (lf 1026943867054456872) (lf 1302679) (lf 1302679)) (node (lf 927851487757353094) (lf 15435874390) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407277777063) (lf 972878683709308936) (lf 131407277777063) (lf 131407277777063)) (lf 3539313))) (node (node (node (lf 2483101701) (lf 12214951990) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1117012562409111604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 138001058545686) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056518695862450) (lf 6272631657866327261206) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647199) (lf 16644104312) (lf 647199) (lf 647199)) (node (lf 100617327796375) (lf 7527172404258653405242) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232775721031) (lf 138001461411902) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 882806693175001126) (lf 3178765) (lf 3178765))) (node (node (lf 14563860617) (lf 136349911810076) (lf 14563860617) (lf 14563860617)) (node (lf 17248559281) (lf 9150593976835685220424) (lf 17248559281) (lf 17248559281)) (node (lf 122610177917086) (lf 5534653800828964536328) (lf 122610177917086) (lf 122610177917086)) (node (lf 3342661) (lf 1071978769453793374) (lf 3342661) (lf 3342661))) (node (node (lf 1581213) (lf 11543150636) (lf 1581213) (lf 1581213)) (node (lf 48933703852101) (lf 126459138850916) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 8560181037701221892104) (lf 66527500755045) (lf 66527500755045)) (lf 100064618266635))) (node (node (node (lf 13221798021) (lf 13422878792) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059277) (lf 837769593363054646) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989319) (lf 1130507970409906202) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161176) (lf 7969876227838769135638) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5435957257) (lf 8412490002516081475612) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814629402) (lf 1035930175990972474) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769417) (lf 138001461477438) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 972874287944499242) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 1035927976698888232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8338874188302428700867) (lf 9150566957436944203852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806307) (lf 7969669054559328321544) (lf 6778806307) (lf 6778806307)) (node (lf 3490133) (lf 8560199086184591867974) (lf 3490133) (lf 3490133))) (node (node (lf 15235063971) (lf 9150503889449974857772) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614601) (lf 138001058430984) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835916005) (lf 7010528436916257636364) (lf 136904835916005) (lf 136904835916005)) (lf 100064886702120))) (node (node (node (lf 9740205152083120300038) (lf 119856096297046) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449468967) (lf 112162400469046) (lf 7449468967) (lf 7449468967)) (node (lf 5436448841) (lf 1130517866685792292) (lf 5436448841) (lf 5436448841)) (node (lf 2056381) (lf 1044936278955327514) (lf 2056381) (lf 2056381))) (node (node (lf 10403094675) (lf 7527136358968959959068) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 1035933474257272896) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245001371) (lf 1130531062570352702) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457321) (lf 891820490170613828) (lf 3457321) (lf 3457321))) (node (node (lf 1946329101) (lf 13422362664) (lf 1946329101) (lf 1946329101)) (node (lf 1026932878649893058) (lf 1026943867054456916) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 130307497435301) (lf 7453232278088559411208) (lf 130307497435301) (lf 130307497435301)) (lf 3539301)) (node (node (lf 88255274378863047984037892) (lf 126455380754476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443753096) (lf 1130494775330652172) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307430383788) (lf 7231799298206673846292) (lf 130307430383788) (lf 130307430383788)) (lf 1105960)))) (node (node (node (node (lf 1335431) (lf 136348770959412) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 13422362676) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448843) (lf 1130512368053829652) (lf 5436448843) (lf 5436448843)) (node (lf 2007251) (lf 7969876226739257507860) (lf 2007251) (lf 2007251))) (node (node (lf 112711552868493) (lf 1117018060974129252) (lf 112711552868493) (lf 112711552868493)) (node (lf 169328347742228) (lf 8486529194683838267446) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107603027) (lf 1130507971483648042) (lf 6107603027) (lf 6107603027)) (node (lf 3350935) (lf 972878685588357156) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044239291965446) (lf 1035913683047972892) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 21475369022) (lf 9150503904843137646664) (lf 21475369022) (lf 21475369022)) (node (lf 52232909938767) (lf 1130531063375659082) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277119) (lf 972886383511928902) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 1035953265466703912) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177349128326) (lf 125358956118106) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 7231979435594699227144) (lf 131407143526567) (lf 131407143526567)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 1026922978950807610) (lf 4630618117) (lf 4630618117)) (node (lf 94569476931722) (lf 15033172020) (lf 94569476931722) (lf 94569476931722)) (node (lf 936861435992506508) (lf 1130512368188047382) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147495) (lf 7010510428015306260502) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 900805692213231644) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925142) (lf 8043699252721969889338) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 134703731834954) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 972878685722574886) (lf 3326221) (lf 3326221))) (node (node (lf 14563844233) (lf 11543085096) (lf 14563844233) (lf 14563844233)) (node (lf 5033730115) (lf 126457259802696) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 828743704423596040) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260743) (lf 7674737351848366751806) (lf 3260743) (lf 3260743))) (node (node (lf 15101075613) (lf 100067101294636) (lf 15101075613) (lf 15101075613)) (node (lf 48933166948361) (lf 136354877866086) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274537) (lf 8560226073697495678984) (lf 7047274537) (lf 7047274537)) (lf 774704907143184412))) (node (node (node (lf 319495) (lf 1117004867103031372) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 8265006136212335362102) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 1130517866014703642) (lf 14027448519) (lf 14027448519)) (node (lf 141303956185305) (lf 8560262110191096102934) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14026940557) (lf 900805692213329948) (lf 14026940557) (lf 14026940557)) (node (lf 9224227824150620029098) (lf 7527172407557188288576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691900407449987481672) (lf 134704134553680) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3162395) (lf 104465954111550) (lf 3162395) (lf 3162395))) (node (node (lf 102814874558611) (lf 12482723880) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042054213) (lf 125358016593996) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 828747002958528520) (lf 15369789635) (lf 15369789635)) (node (lf 3277145) (lf 8781623065464292442182) (lf 3277145) (lf 3277145))) (node (node (lf 12013887651) (lf 1026915279752036396) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035269) (lf 1103490769484300296) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093924) (lf 891809492638416908) (lf 136355080093924) (lf 136355080093924)) (lf 112159514787880))) (node (node (node (lf 1138699) (lf 126452897726550) (lf 1138699) (lf 1138699)) (node (lf 11879678096) (lf 1035927976699134006) (lf 11879678096) (lf 11879678096)) (node (lf 101553310987325458780586000) (lf 134701986922534) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007229) (lf 6272640672762163413028) (lf 2007229) (lf 2007229))) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (node (lf 34638576148511) (lf 1026926274868330560) (lf 34638576148511) (lf 34638576148511)) (node (lf 1126021967331803290) (lf 1103500669115629636) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244331) (lf 972886382975057990) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 5772050472) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026932878448541828) (lf 15301640276) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 8191120055436793167880) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178857)) (node (node (lf 125355869642914) (lf 1008906378532012084) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979607107) (lf 1130507969470382092) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503516619794991923246) (lf 7674584206371291693076) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 837764098019508268))))))
set_option maxRecDepth 524288 in
private def p29166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37482dc25904f541160ee8c55058e314c7f2c0e70505305e04480dd04b2416a58ac7a50e512b7629c852c8d371c04007876b0d35292612c827e8def1c44153c7950ded077615381dd0e4a41145248c1706623052524c1dd0e4a41140db8935149228060848b82916702ec7f28070854f19bc33882a7011603dc0bc816a854f0774392904502722f240938c2b020e22cc62a82cd154e2b740ee89a9051a0a9c1528a491782313c14e87930e263134397822520f11d5e3028c4a8d4f1a9c3ab41dd95ba0774553471987aa124a0eec28d13521c645e0864303ba292238cc719162a19c41668cd7211e315238cca01051a1c62500ca01214b0a2438c50a3864a3152850c2c7057d1e963d387a4a13f1b2405d509d98ae081c61c47558f661d5284dc289053942661228c9e8e4b0c6c3928adca08b19c43928ab29fd3017c3388fe9041a41146284725954e0bdc58a471985ae0c743928718a12f16a42d6909588da1812849c28905354246677845519f1423e0cf8318983316dc7ba4207833a081a0bfc08b0cde19c4019803517fe306407b817f02d5407606d901ca11b118c30246cf8d9e1ec4356508b98a217a462e4f7f9efe2f22844c46f0c09421e23180cea10b11bc29950838682003a840d07b06310ac633881a305620c6283fc0d920a141f60e881fc9fc703040628fe2a0f7033430246fb8f5e1bea83cc7ad0ca941de3378ca51f76328a83ac1cf0b16084a839c11918611abe3cf86aea0e319bc5f18fbb17c140c62f48c8c8d2b1a54818506f80ba02ec8138120a0db19bc25f8537192541ae2c3858b1a2941a6337808f1f761054601842f1a15419e14d8fcf0ca9419625c8b868e1b1c3414d50638ce218bc31181991fee0b0418c5061991a162c68446b98f621ae282fc66f189e31742c58fbb18b53fbe68590551a491dbe30b8fef0edd41762fd8ba4a0b7013c05350598dda415e3d886fca087017c821505588d640fa829c6c10f5e1ada828c089008a029a811c67115b13fb633b8045008e0612347c0330d3a01cc10786ab001a1a3c39c838a8dd711747f646cb88aa1164684469f8e8602ec34f86ca8d3b1bac378868f0d3a1aac3a09022a09f1b1405d504d81761b04362868f0d2a1aac39e9023a04601ca825c0bb07161b14824c79f0e79411e02f8061191541160e48244a087073c1074fed811219bc7f65041868212fc1c8503f8cde14da81ec029048940ee02f8671041a3fa40e48245193540e6337845508b240de6608fbb197940d62f4834109e6101a103c08b040d40ce7dd8d10a0631b5c08c4f9980923e62817cff7196540b622e80cea057409c05d46998d3202ea814c79f0dad409e36b879f0d891a6634c86c6a04b06240c68c48a047001c1c5502181060214628501f809e07f280ec08903023f8a369c7af0da53f967f286aaa037019c157821698e331c45e583a918e5406633881d90489405e1578312a02b3ff466a46998d321b6408c4ff39fe61baa809c189023140460bd8ff8a01f1764101500d8f5e1baa805c7b10dc1402633b8675200f19c4134826d200b02340e98244a007119c29b50018f5e1ce27ffc7b10d853ff60cc86711ff70c9c18a4ff98ce219bc0b4c08b02d13fde3388199064a0c527fac6d31fe71ebc3554ff18f621b3a7f7c7b50f313fb621784149fd71a7437847838f661e0a7f3c6f101761a7436442078ce219bc7f341ff83fe005c1034fe9839e08327f3c0fd02d93f963d786c09fc701340534fe18cde115c2298fdf9a2e3eec6904fdd81820c627edc0670f27074410b46a58d4a1e4a7ecc6750c56186c024804b0afd1a8e3d286a30f2218327ebc069068a0e6a7eac019005a07f27e9c04b1f0d1eae338866f0d53022c0b646a188d614da0eec2d70e321c6c35486a10e161e8438b829b0caa088415441db83b6077431b46a78d4e1eaa7e8c29d1f9f1e8c7e6c7b30e193f1e7e387a49f97193431c8687059219a27e4cfab005d1c9635487248e2b1c943da87148e1f1c3c7e3c31f0d461ca27afc4cb070a3d7a3cec79d0c2d1d663da87589f8b19c417082e3052a08fa7e1c7a70e1d12660f0823e891f123c06184989f8307540e98fb89f7f3ee47dec08d03a608fa297c46b0a5d3e261a68f889f77023c232834d083119b6342866c85cb19c417582e49f7319c41724fb785de1a0a7dac069072d000600380030002112c1d584bd0712046c7d9c73f1f631e2436c4faf80d211942ccc3990b2316442cc86369f5b031c065802e9f5707540eb86369f5301a423283969f4f023c5f4846708313e9603486650c960e7a7d1c46f019d14be0cd852e9f431a1c3364f9f8c9619aa7cec02b02291d963d787649f3702fc06481c69f33018c1f5807c9f2f18e43364f958a86118424b4add8ce22b727c9c06301c601f27c8c0631f1f0f9c03e4f8d81ce3e2e19882829f13023c23284108a9b15343414f7f97c613cc5f44ac58ce22b12298c08f068e3dfa296c531019a14b27c3c06301ca0f8403e4f8583363e0e2a184610a653e06031845f07ae0e627bfc42b08ba10427bec45f07ae0e5a7bdc5f50c5a187c7bcc2f30d053dde17886829eeb19542b68f738f461dc63d98770891b18d4313819d033e0afa242c485091a033a7b8c6430cad3dbe32b8613053529967b78a6509ae2a227b7c4cd099e299a7b6c20b044d) (ReplayFast.packedGroup 6 0x17a4638513b80660c0489d83b3075e04f4691513b832a0c1486190212236061c02d907b187622ca89cc671186243bc65551378c5e188c3c991359f1a0afa899d11b20f60c140ca80cd0192031433791230832447c1a38c58a263106c23f50a798622fc46168fe3039a429a897c0cd018203143378415015230142798c08a25b0c14861907b1876446c86e81952042061c06080c900aa01345fc90e318012ad61a384188603065418290c32042446c0c3805b20f630ec05d86c70f121da455a9123060243c46524301a0f62ad48918195060a430c810911b030e016c61d80bb0d861ec437e82d3060208d4123912c860341ec55a912305a6065418290c32042446c0c3805b187602ec36387890e3e437406080c90392430c61d82170542439c180512da1ba44ae060827ea253087413d82a106360c02871c05b01761b1c3c4871f0d8a1e7c39e86c30f621bf41d4833d0716160c10c821d03920a8411a90e30601449e00b8218984b31246128c0901e605c40ab51258cde19c45678ac709e612fc6205123860a430c0ca9121a162422c63344078bd2101a878c187032e066c6188cab097e13cc2944c3b84e243c255ad11b20f6065418290c32042061c06680c9018a016c33783f9082a10642158ab5195e328413c911f01752ad6016911b032a0c148619021030e032402d827101762ad488f8c5905a6065c33890ef1875447e362879f0e7a0cec016805b075243ac1c54ab5832a0c1486190212236061c02d827101761b143cf873d0192066c8758ab4a23b0a8410b511ba0f6116422b819b1a65446620c8ca4a22f066c0cc8cf4a22b1abc3a8510b80b6442a86ed0dd222740bc65b510b897e046c7d9838ea1bb0c148618c9b032a314c16980cd0cde19c48858cbd1f76330487a8cd50bd24372888c27105a6002c006815d07fe08ea885c19518a60c148618c9b05a6442a886c02d042d442e3388197033630d48778ccca09b016c8264ab5819a031402d866f1a3a3eec20c8d1106760d1c55a510581e6142c0ab50ed81e613cc0ac85110a49437e7dd8d1ca1bb13c456650d38a2e1012831c4bf20dd1b2e3658d1708a234820d2ccf5034a30e282dc6c1017540ce3758cee9fd33fa413b8279190d3fa664b827519f13f9e8198d1c956b43b468148258d56442a38ec66f194a13cc5d1451f8bd22b32182c19703360c140ca8187018a016c3388c2b185e3124041851f21ba1c746188245005a074c616821f20f6312c13b88250eae034c86f8c34904b033406485830b160e7c61f47579fce083a38ec305019a1d5c1828c2f0336312486e8195185619bc38e8c4109e617a45d2471d8a3e06546158083019a031402d866f1f76106461f833b068e162c61d803907520e2c39d87b10d22003c0788c0d027630da28fc0c50ce207240e7824518610c163178623022e2ad428f906305ea0b1415288250e3a09d40c3805b220a072c182820c8e3b09d40ca8187018a3fa4182c6ef0f3e1c741824825854a09d40ca8187019a016c10f910d106a31546298c4d066242fc82d882521a63142886c21f054a441688282d321aa31b41988a6098db327485f8c6ca0c7418c66b8cb706624432887c5e9193d418e08b90628a3f147c18d811720c644360608283196d442e1cc83a100e51e6e3d9879b0c2d147e18d8ab5022e18bc31182f5058a147c0cd80c105063332883c1cf05a6429e1238234906b066c631451f8e4a0a9487282750636441c0ca8187018a016c3378675106a2a3425c84bf0a36147c6308c5b153a3eec885854918ba02ec1fe86c514ee1e7c22086ef214e3fa2885c195019a030406b8c5f221315241e98496a20f4394882815111e206b454e851b151944163388a58956b045c0ca80cd018a19bc31786230ce2313c831819b058a321c6498ab5220613cc6468fbb0832322c01684bf048a31f41698ac6a20719bc33890e505ee2b3a581c66f160544061988c84956b045c8318c87032a313c338910118fa0b4c0d78ab4a203066c6498195189e0334062866f0ce209140168419191a13cc5818c850662320287fc34506f143f602d821f006e01ba84cc0c50ce207240e79098a1f732bc85f8c7aa14f065410f90a718a543e61388cb6a1ef033422884551a2234cc87ac5a50c1143ce02d8039078201c2878c279195d31c606680c500b601ac3378c751f761064639833b068e12fc6388388a1df12fc56350ed87520e2a875c583043143a618290e786360a0a7f0c45b1fc143963378a92a1c70c6c870c24704f5437e8668bf0a1bb19bc229845718823eec61f50db996e0a9461a505b81a2034c5f9833120b5436681486e2a1af1c945594fff801e02ec7ff8690a1ab19c463590051935434e0e783050e3a1c843cf876b0dde1b2410980bb0b06116c3048fe0a17f074c85f47358f3e1cd2868c1d304d1433e3918742a19b022433882530481432e7e79092a193414c05d50c7809e09540e981fca18b326c1698cb6a02f19c480b50c3811a4062860cb15064142fe338808d04a2090a80dc1d1203542f602d80d3012a01c485dc6af0d7542e61698234a16f146c5d550b5810a08d2386c7b30e1942ce33b86750ce2091413550b18cde2e942838b82a15f099413580dd05051c6e3d9871aa15b03041414a4981ba2922855c7230d7d42a6034845f068a0e5a853cc4d20f3)) (q (ReplayFast.packedGroup 6 0x423456d4d1b8cee19d4338808d0482091406781d320d12b6e032815315a209c48788605010613cc68c80d7031a016c22680bb0d8a1e7c39e86c30f621bf437086c10f5e1aac03280c7018611b468483af158208d405681570007000c0384ac180b6072400681cf071643ac64640ad82de19d41238ac1014e02b4028843c958319d43388441180a024c5604ad189e60634041815520ca2b4483b41558ce23464652844d011a4064122869b0392074c68d415382a6055456d9083220b441467a510d8042033a56dd0f115b5442e83b8ca71862115c1d7910a95b72b6c279910999de3fdc66e4adb89e619bc33882d315b6007c00d80210196091488c42b185623392882cffd1999420e041867105a632ac046901920ca09146498d1d0392074c13a8c79043e00dc841908d1a49420e02d80d708921d5c05d85830d8618243d8846d0d22420c68850f188d2181256dc4f302a6020c33882d315b630340469019048a07240e990651a12346c22f8604a0d3037c13650658ce20234122802d0cde11a420c4d1b80b6342468c8c8d18ea11b406b844d04ea087c30485830ead2b6e1698153211a2b4622b84f30106054433786750d36023c234841508320d1c2228ac581b6033a34dc05b0ce2329468c808d2032035c12283af191a074c13a8c75060b02ec10f8037034b1b14357807282a303340ca815101a6035c0d28bf318be1bac3029122834b054406b80d3019a19bc338819903360694834869b0c0a0c145628cf51a3a34cc169851e958b1a6c3378671159e0c14066815101ae0694302869b01a641a40cc81970cde0b4c61c8cf919de17a4562906519e52b160cc80cd02a2035c0d2830505a633c48788cec860b0334182815101ae069434d819b032e430c064866f194630c46558ca7171212e465483d3166a0e5c1ce83450b3632841e08cac8d37054406980d7019a0694834819b0332065c18290c30ce23094606869b05a62b1468e8ad11a3612e45634ad1834a03340a880d301ae41a45628d1921e23422562c1a503360334182860521ba430c6068199184a0b4c0cb862f0c4619c427985e91a2244146968ac5035e06c45598ad10e4a133415f82cb15b544160a880d70336349406690f181824422877c549092d06960cd8199032e054406b80d3060a430c337867120f606945fc830121a70b4c5674b879a6612fc62543018cde33d461c8cf919e22ffc25f86eb06022e1a5fcc66f186232ac0d5c4bf171106960cd81970332054406b80d3060a430c183869b17f20b4c86981ab09e6069466650d3a066429e60486eb1a4940ce33890ee9fbf302c3758d288357449468e41a5860a430c0a880d301ae066c183819917f20b4c0cb869b01e641ec059819520420d042798d33181217a40d28c79182e06ac83c4bf999ea33c45ff84f320651a6e8718bf10dd6310a183ccab17f2329c27986eb1949069602d8037039a1a6c11d4151860a0654066866f02a2069462d8fbb21ea448a0d2c151032a0c148619021030e033402d8307032e06640cd90a71fbe02ec36186c70f621e2437086fd0e8e1da488d90f521a6056488281a4a1a719bc88d8fbb223e443487880f302ba0b4c67785e921a54436625910d19f1447e83b8c3121da32aa88dcc3f194633b4886c0f305a60572882c15902b603cc1698c38a1ef001c03850f1987231048888406860f05440ca8305218640840c380cd0192031402d866f032e06640cd8c25214e30347ef82d301761b0c36387b10f121b8438f83071f764414871cc4909e6310286ecd3309e631c2183d0c3181a0b4c3378d1109e63424183841905424432853d0a704e209cc67690f519f1429e8618c9f194643d461d503587420e5a7f1c79f0d25300661d8c009fbf033433786051fc2344487b90de98e319bc7ef4c258cde33b467a8fbb09e633ba606d07709e632aa0a8c195060a430c810818700b641ec88d815118ce3144899827301750c062f48cee834b03cc6184151834a054483d8305218619bc0cc9117193e33e41808c39097e33bc2f484f3170d300664f827319f106960a8911b20f6065418290c32042061c02d81170346069464f8cf904e602ec36187b10e8e0c0481a8cee8603065418290c32042446c0c3805b02a241ec67c8c9f04e602ec06680c9018a19bc20c911f068e33aa0a8d11b20f643740ca8305218640840c380c900b60bd461d80bb0d861b1436387b10f3e1e2437086fd0e7a1da41809133032e066c55a81511802055c89c800901e203cc11a8c0d048e44dc80e8c2d04922fc2600c19b032e0c1486180cd018a016c33782d321e2329c6188cab194a0ebc25f841906760e2255ac66f0ce22b3c1698c31195612fc294415182de065418290c32042446c0c3805b20f630ec05d91330336065c18086c70f121c7c362879f0e7a1b0c3d886fd0dc203240a89139156a30047f18c25214e091c11a8c71039a30b2853c0cd018203143378675014e02b400c8051083210f2612c671184a43bc5f84fe3a18630ec3c98c7b85420c1a600c671012205c461290ef18192ad606480c1030e0c140ca90c32042437488d907b1876016c05d9133032e066c89c90e306021b143cf873d0d861ec437e82f5019a03143378675226e44ec89690a7225e31c41238fe318022ad42204c71832a0c148619021046a08e40e68c7b18f2) (ReplayFast.packedGroup 6 0x2e1c18290bf048a12fc61681c917ea30ba855c6c50f3e1cf436087af0d560ebc225805b225d1a6e0c5844b0106016c34d9137017609d464984bf096e1d0e617813319211a6e234818b018e0ebc225808300b619c489c80bb04e209d434d8c7d06824334120838917ee091c3a184212156441289cc05b0d861b143d8879f0dc21cf48988388a26f11a422586c30d8a1ec43cf86e10e7a44c45689024a263062c04a808300160d040ae82d30d3502b605d902702350256056866f02a2025429b512f80e2001c1c451138cde3e1467850038cde3e147fe8cf09fdf19bc68dc08f0831025604a9113015a119c04a84f11ffa33ba55dc2771901025605681510cde025406b8abb1f0a346a7efc2a50bd2295a68dc5191fdd3406230846b1a152aee056809501a6035c8988089225e449c16980d102a201ac337862b0c4619c41c190030a6644cc3028d1b1fbe16c43758415191e10cc2a0858b1a020fbc55d513380ce033a801c0ad08ce400a898c66f1f0a301a68dc66f0c0a3e1468c8d290bd2346a897c66f1f0a3312893c66f1f0a446660390cd194d439e65790cd1815400e04a80d7015a11842788d189a370e0c31586230ce2346c6474d0187660ea468040958cde02b40a890030129408e1dd847e87f7023c3378419068e008420a8675221a44640674095815a05443378095088e14da04ac0ad02a219bc04a83fa958314dc11cc46b08de345a04ac0ad02a219bc29b809504e2020c0c5805b01761b0c3d886fd09e208e403386c50f3e1cf416980ad08c234641d78ac1046a091c660823b818609fa11cc2390bf20e0c04a82d30c56188c2d884f120c2408a11cc0ad047644bc033809504e2020c0c5805b01761b143cf873d0d861ec437e86c10f5e1d3416980ad02a219bc33890e715b62b742c1841b07fa10848938841047214dc12380c308de02ac605423b815a08ec897d0891a4108ee04a82710106062c02d80bb0d861ec437e86c10f5e1d3416980ad21ce05443378add07fa08ec29b81cf08de325a873c1510cde14dc853c46108de34a256ec66f075e2b7423f4095815a0254337815120050256056815109de439c8538279031602b4041815100b619bc05d86c50d8e1e7c3c4873d0e3e02548618ca5225e053e86190e9029e326a874c151207d053e861806704f2030c2308ca715b6160c10e82a121d102568538279031602b40a8866f1f0602540a783fb89e21a84684414f84f2062c66080831902016c05d86c50f3e1cf40a8866f0b162b6c29b846119890256046808300b602ec05681510ce242fc8668241048a091c0e4809520aa342436187b10d221b043d786b70106016c6398c03006e0fea04ac08300b602ec36187b10d221b043d786b7029e00dc5fa8c8d17ee0d0404a4bf580b6162c10f8756829f1b0c3d886910d821ebc35b808300b631d45fa8341006602560a780949f0709e4041818b00b602ec362879f0e7a05443378ca518fa3e0c897c6a119453e0e0a8866f0b162b6c7c18ca6a14f02b42778151214e439e82a86caa14f32bc046901905ea3fa40c5808300b602ec66a8d038d821ebc3558caf011a406464b90fd21f51bc63788d090892423468546f188a2112c8468d188d9309d464044ef8cde0544277469ba11a1a6a277c46f0a6d0ac6152906e815b02b427786f1056231ec67a86c9199931ee681808303160b4c63d4d0381a6035c8534c7b999a19bc7dd8d031a66344422c827300b602ec36087af0d561b143cf873d225e019c36387890e3e05448868d2521ce40942c18c7b0439439e047866f0676106406190e6a25f34cc688845900b6324c2c58307a1ee0e2a158c0ad09de34cc33786f11f76344422c808319560c1c1588cf5031644ba183c3070de144be8978ccc9a0719bc7dd8d1107520ebc68185311a4944be3378fbb1a22023c0a88305221a0ebc692512d992634cc31586230ce2344468dc5b115af162c56b46f189de13c468e46c982a219c468d83148563020c0a8805b0ce2023480c8c93048a0c6413b81c903a60a8463c821f041a1bc43b586c9056202ea1fdd105012a0fec0a7c14f001d44962fd9123875e023c02d866f204a0e3c19d851b2262105a886c08f0cde443288fc34722330374222510d88ba03ac884d10d083133e680a8cf8a1cf430c61d90e706050c1e04781510ce2034406980d7060e091400f80cf08ba33148668c06a20b00cc04c50eb8d8e1e2438f8d2104e606341698303063641a4660508382623372834c0c30505209602d8671011a40641228c8d003e00b40e481d304ee31d405d821f006e1b043ab87af0b062094830432399ba0c8c66040ada1e202b2832c6af0dfd02b684680ad0c092b6e224805b06822b6a812c05b15b70ebc1c540ad815a34746928adb22090ac615890249a370c8c6724adb815a11b468883af0682031c22480d70106016c0c58305195609c405d86c50f3e1cf41c58ad18b061802182c05b0ce240641228c9303a609d41828c78834b034c5fe4155834a02ea056c605015a13cc2349108815b423405641538ce20234122801f1a3502b6878815504e22b6c279818d02a6020c02d90e31a3203cc06b844d01761b0c36287b10f3e1b8437e873d02ae181468c844d018e032c061846d1a120ebc56080ad04690556279818d010619bc0aa8ad1011e11a4010841895b7))) (q (q (ReplayFast.packedGroup 6 0x1b0c3d886e10dfa1d1c3a14ab58316063467a415b8106016c55a80bb02b62e941388cd6974b000c861815b19392ad6234800c82b7030c7c5400d95a21b143cf873d0d861ec43708adb204a44c467740039ffa000c0068cf101d602540a8866f02b6181467c8ab519da01a47dd8add99de033c337808d221e222a55accf9190e2246337862b0c460e0c897415b800600346788c87012a19bc315862308be118c89b8cec801b02540a8866f001a111c29b815a911f19bc7c28d0a82b719bc0ad8fe11a66116422a90df19d5056e2238604801b003400190e9012a19bc315862308c211ac23790a71a0244bc647400d800602540a8866f001a056c64780eb111e209644880ce82b7062c041805b001a18147f480bb02b601a4294c09502a219bc448817581ce033a0adcfe9012a19bc31586230b6233ac85586c30f621bf4370818b012a020c68182d3039e056c0ae823501e2091c6148175203a302a006c18b00060254041805b0cde19c40068fe901761b043d786ab0a5231cc22f8c8f159e0b4c65390bf21fa31da294c18b0106016c05d86c70f121da404a866f0c56188c1c185b1104a324c6478c970a522e8c25b83850b0a324459a83e91929209604a866f2156062c041805b01761b0c3d887470dfa1b8404a8d331a52340c22e90eb05a61d0e888840582b6145c200400d8316000c041805b08d2118c2368d191a4a323c685834104ea02ec362879f0e7a2b44820838b18860ecc0998d2280070034001844721d1000e0018c87001a05443378537012a020c235846f08ce33b467c8cef0b160d0456d8c6d0e760e5e3d887468007000c223844b089e11243028c70800700340a8866f000614da1c3c08d019d0c1604784148007062c00680950106016c235846f08ce3fa405d86c10d861ebc3d8874d0e8e000c6458c8d192e0d046988adc8007020c0c5805b01761b0c3d887470dfa1b043d786b708ce11ac06380950ce2000c1d782391a122ad420284010bd2001c67e40038106062c02d80bb0d861ec43a386fd0dc21b043d786ab08de11ac23380950006342455a83870801000e041818b00b602ec36187b10dc21b043d786ab012a000c041818b00b602ec362879f0e7a340c7c1858b217e413456d821f18e9003623980950106016c3378305001a11d41cb8cf5190e33b40c680691f7633bc3028fe919f202ec36086c30f5e1ec435586e10e8e31b419d9035174911d6337844d08923f9a1cbc00d060a02543028fe919d619bc7dd80830316016c05d80950ce21d0c1cb90d30d8e1e243b486c30f621d1c0c58095010611d21cbc3a100d20cec1cb47438d861ec437086c10f5e1aac0c580950106016c87b874300070b4c001815c8e8719bc7dd86c70f121da436187b10e8e062c04a80831a061d0c2928b350a7a328441284790801328683b8ca908020f3420e8ca099d719bc31586231a2e16c482e8ba2801b0c1404a808300b619bc0638447001a33d4676818d1f7611b46778fe919f202ec36086c30f5e1ec435b874718da001c6758c9f083f17a420f840499d719c4866824117fe091c210809898db101c2008c9f084243345ff4ba58cde3eec67780950106016c33a833b000e002c19f807302b233ac111821f02de33dc63783cf0aea015c60b844106f500362238305012a020c02d866f0ce2062c8838fe901761b0c36387b10f121d1c3b48c731f762e9400690d308eb11cc33786750e86149423a840116b241dc86684408e8734746558401219a1084604400d860a016c04a9107088e020c0c58fe9017631cc36187b10dc21b1c3c487690cde3eec3a18ba507421b143cf86ef01960cec005800d02ba0b4c1cd8583041e084c10f82f718da0cc458147438316111c0418c93191a149429e90ed0e852e96337809521ee341c5d28b35072a17ec5d14d078d861ec43a386e10316111c06180c7012a020c6388d0308020b4c20d841d0842056c6838c0b02de014405450f78d821ebc35590f698e70254337867119162b3c1698ca3217e31cc10f8994a20f062c22380c7010619c4234846d1a12322c13a80bb0d821b0c3d787b10d6e1b8437e8747156a1004003911119fb328c86682411806091c04c4ab584ea030c0638083083610742108cfd180643340288ca3220e02aa1c3c18b0106016c003911100e6328c10f90bf18e50c1604a866f0c56188c1c183050c0a16c41c38c87215633e21c3c3050c0a3fa41d7844b0106054402d866f031602ec362879f0e7a2ad407383871573023c88443878d8a1e7c39e86c30f621d1c31183830c5616c4225809501060e1c8128ab920c2162c2008d31880e10845fbcc7d219a2fda55cc6c50f3e1cf422580950c460e0c31585b1070e409436187b10e8e0ebc041866f0ce234cc6908c971a0612dc200858905a634c420e8d3515720f8c68343878cde0e1c5d150f780b643da55ac38307120e3c19d83411fde4184690430587060254337862b0c460c1467a8c87031a2ad489bccf9225f16c4855c58b17452ad622580950106016c2348cef06822ad4616cad115b52ad639d873d0f621e7c3a386c5080202ec210826f0d372ffc8668c9e860b0ebc225808300b6062c34d8fe901761b0436287af0f3e1aac39e90ab060a049c0388007006a4094614858b181d0c16041818b00b602ec36387890ed2031c04a8671156a) (ReplayFast.packedGroup 6 0x31c234846f08da101c277832301a209d434e474781a6035c88c469d810e111c001805b01761b143cf873d012a317c3708ad1040e410462144ef80060544337867118b60c046514407800605443378671189e0c0463e432380060544337867118ba3294180d03d02d903460c781931892081c631409595a201b602d80870d3e2b6a001c003205e3ff4001c09501a20c8c0688151012a000c06980d70d3a1d1c337910d09de33e467785e91326020c04a8003016a034434e84ef19f2035c0a8879700ce2b7438f80d30e8e443467784070e921e7c39e911306020d0467a805b00da0e2409984b719e51e5e06880950006034c06b869d0e8e19bc2778bff19f2321c3758cef0bd21d0c4c980d10d3a33e404a800301a6035c3a38bff0dd633bc2f4866f00da088c59883d519ed1d0e6438cf90cde18ac31185b119da162c5d047398f2e1cbc396832089df13bc068415b82620b12068c0950006034c06b869d0e8e19bc06881a51936022480c8c8102b632f44ca8003012a19bc03682230e722cd2068c151012a000c06980d7224e1a6c0688067218621643a18bf9195619bc0998b89096e32a2068c00301a62fdc34e90e702a20254068866f15762244675806910492aee04a800301a6035c34e87470c56188c22f85b118e6162c447c66f17451d1e6628cf10a52446234ed08d0d391ce61ea8cd08ddf402c39d469d8006035c0698cc519e24464277c2d3012a107a23ad1031605054e81c8cd4825b40c464b40098836124a001c003205e00240018cc5025a32f422f809502a20c8c0a98c9a825b000c23a809502b6430c0964475800600248468cc480130024225844f089211d42778c708a3f0b4c1528a5087f719bc81b4009800640bc0018009012a32dc66a812d0006023480c8c81045a09e40c580950106016c3378671048a43540e4821f20ba1d5a004c0090006425465e4009800640bc00490c3012a000c09640098006002404a815b8706188c31585b10cde32048558cd48013181400180950012430c817812d8cde19c48628ace801b333425f8c3480130ebc1c18003012a19bc3158623001216c40ad812d0316063467c8cb719023334006858b08ce2e842f48cc0801b016c64090d5001a162c10f869c825b000c004815b0106054402d8671017604b4362879f0dde0fec18c9015054241d464043fb800600240ad812d045a02541c186230c5616c433786711902431466a858b15950c8e2948cb682b73fa455d9014825b000c00480831902435466a81cb17e90026001846f00120634666400988de000c6668003025a00241378c80801305443388009062a11a4191808300b6056c05d412d8ce211a406383af0006326c12281c90006020c02d8c81198243541a08037043e01cc35587af0e721a341c4800f097e12dc0788c35199204b460a400d82a219c418c82a1018e320486a821f207500262348003196e000c041805b0d92003405d4003812a0544337800300ce430c0048447029e2e94302851f19f211543a383fa8a3f3f8404a81510a3e41544474ba5829e111c1c1845107f6443430286ca87f70fec68c414f888e112c227844918e243d41fd8d08801300240a7818b1ffa400c55a414f9ffa053c00480032186019c04a81510e86181456e852910b12b766788cf901d6443456e48598cde329c3a3c0eb10491d0e29285290e3f33c422f8cec8a5319bc33890d2880b1014694845f1a2d1496653845f19451016231846d1a15053e7fe80090006430c04a808302a2016c0a78605180202ec36187b10e8e1d0c38f808300b6000c861814f0c0a3004292414f8012000c861808300b610143708c010176053c678846119e9053e36187b10e8e0024370800321860254041814f0a52118423390a7080e3462370c46f08c63492202c0090006430c04a808302a2016c2028c0101761b0c3d887470dc21d0e64f8cf119f244342038cee8dc3020c02d852581760254337867121a61b1c3c487690d861ec43a380090006430c04a808302a2329c8868525194a0d042878400880b020c23484631a3233c4653834104e20b4c05d86c30f621b843a384048a3f19bc3388d11195634cc7dd82d30a3e347238fc6c30f621d1c00190c302a219bc29b8529812a020c6998cab18f6101c68e40098012000c03385288dfb108442c40099ffa0022203c341080d107e3378671159d08d625f811a82b71b143cf873d18590026004815b03162ad42358cec82b7002400190c302b6300404a808300b619bc05d86c30f621d1c11a8c9f19da33e47dd841f19dd08d600190c302b63004041805b01761b1c3c487690d861ec43708009012a19bc338823521a632ac2358ca2846b430c041866f0ce22b3c29282d30a7a41dc8768ca9026630c2004c00302a200240c581890e8630e2004c0032186056c60080950106016c05d8ba50d861ec43a3800919ea33e42338cef068231b2004c0032186056c600808300b602ec36387890e3e1b143cf873d0d861ec437e86e1174a030c0338095029e0b4c0ae800b0012409411a8583048e44a20a7d0c31956119c36387890e3e1b143cf873d2186340c0a78ca48e871d0c66b4ba58106016c05d86c70f121da404a853b8a7614923a1c0670566085c014812482b7000c86180950106016c237846908da2ad40ad8ced1946342416982710176)) (q (ReplayFast.packedGroup 6 0x429c2338c5f1a3205b42f48029048a329a0d5c623012a18ac1c185b1025a000c0a881ab221a34a462f8c8f1a4a162c1038c43097e2e5a0d5c00301a202547f480c721620544337862f0c4619c40d5820702da0b1401480ed048a0c8c06982390d1e17a48088c048473188c31583830b6214ec20341ab888e031c00190b10ce2319c6278c5d2116021c85f90cd048a31345f981c901a62fd2096c4470196031c04a800302a2016c337867101ae04b411c80d109de430c61d81ab040e05b401480ed01ee086436083f91f7641dc61f80850176085c36282a10d291b068618c3b0006034406b8473088e42c402d84710b361b6404280bb0d821ebc35586e10bd2182c68f46e181ae016c6148d35006a0f1c03846d9995e182c65644ef800604b411c80d1012a3fa436c4239818e42c40a8823920aa119c27785e91a111b6606b8447018e054402d866f0ce206ac103816d005203b4122832307f23eec83b8c8b187e021415286988647111c858805b0646021405d86c50f3e1b5c36c85e9191a1b1c62046d980b6312c3638c968647111c063805b064631f46188087054a02ec81390728357035c22380c7000642c402d866f0ce2316c6338fbb2116317485f90cd0482021c6268bf3048e02ec01b842120a60262096c0cb018e025485881510cde19c40d5820702da00a407b82451876026c10c8583025a119c36c8307875e035c22380c700b601b41918c21010a00d4459412d812a06ac103809b019619bc33880c702a205b40148219042e0a842c1824518760ebc06b84470006016c068812d17f2021405d86c10d8a1ebc3cf86ab0e7a0c1a096c473070611c400180d10ce2031c3378151035605b40148245187603b410380d7088e016c096808501761b0436287af0f3e1d3439e86d722460464624412d8ce2031c3378151035605b401482451876035c223800301a201b4103847301da442c655409b8ce2031c337815102da00a412280ed040e42c43178623058a026c233812d0db3063c6258c41056317a4618412d9876035c22390b100b60ac429d808501761b143cf86d7025a016c2c58c4b0d8f0a9408c42b18706188c31585b101ae111c0368c8d02eb08d4620409b840e18bc31182c5070618ac2d88671018e19bc0a8816d0052091461d80ed00563fe40b780d708e6111c00190b100b60344238841708360ac40ba8bf9010a02ec36087af0d6e107c117809b111e17ec347d01118150ac61c186230c5616c46998c931892162c11a417598760ebc06b90b100b605d429d808501761b0436287af0f3e1d3439e847f224a146c62582b1192d14ee657858b18f905d61c186230c5616c461d80d700b6101c0428174880f31f46188235854a2a920d5c0d7088e000c858805b18ce09e40d590c32042422c23380d118c602ec36086c50d8e1ebc3cf87890e9a1cf43b491250a7506ae0018c6704f20ebc1c180d7088e42c4337862b0c4616c4627858b046a422c23381ab174508d6001805b217e43346268bf3043e1a3a0d5c00318ce313c2c583830c4618ac2d8827901ae11cc223805b01a211c463188ad02eb02ec36086c50f5e1e7c3a6873d2245025600181510cde19c484683ff012a315c678808b02da00740ba8003213a315c0bf805b088e11a4237846d19de33d467683411049025604a8604829f19bc33a808b0112023c5f984410dfa317204ac14f211a000c3378235012a317c37082070356310a11ac00308de034423684470196031c84683ff02a2016c337867109de316c0428271040e05b405d8c3f01da1b143cf86d7023222441528c8a812b000c2378469029e19bc04a8c5d1a3a081c0d58c40812b101c861800308de034422380cb018e42341ff815100b619bc3388095040e05b401480ed0432160c56d806d0e7e09c43c48cab18621b6411a4095880e430c001846f01a2111c84683ff18a209c404a4407800611bc0688469088e031c84683ff02a219bc3388747191a0c8c62e8d1d04ea02142034747800611bc0688447018e054433786710e8e05b40148245132a09c455dc27518f92656846885987fe02523a3c00308de0344223908d07fe313c13a8094829f42341ff800302a219bc338814f18ae33c4045816d003a05d4001909d18ae05fc858805b088e11a4237846d19de33d442c8cec8d3b022c0b6801d02e9053e84683ff029e18121ffc00302a2034c06b8c072022317a0a7c00308de03442368469088e032c063814f04e20214846815100b619bc33880bb0d8a1e7c36b83ff11221d1c62f86e1040e05b434e8c429123000c0a8805b0cde19c462d820702da30fc01480ed223a04623a3c00302a2016c3378671012a317468e820702da310434ec0ed04690ffe0a7808504e2000c23780d1088e016c05d86c30f621a442368469018e42341ff87470d3a34621ffc085000642c40a8805b0cde19c462d8c8b1a1205b40e783ff01da03dc0078035183d1d1e001846f01a211a422380c702a219bc338809518ba34746468407840e05b462080ed054a418a0a7d08d000605443a384072186329c628814f011622444c9c0e7226522460018c51040e30c43378671011605440b680f7182200d4858805b08d211bc2368323195613bc42cc3ff104b0ebc25f807107121e5e80086aa8603000c0a8866f0ce2315c64f808b0601101e30287470006) (ReplayFast.packedGroup 6 0x108406a8099001e3f8c35d44158cea110433790e318862fc42108b58880f000c1838be2880b00a400f862f0c460cee09a82bd02490c1e0018bcd17ca2f2c5e18275007a108406a8153a19202620a8c15118ae42240684151a1122ad20a7c00302a2053c8908153060e0c8c3178623058a19c4169833b191a31041528a5886770b4c1c1862f0c460b143378671067610142038acd056217a41528c96880f0e0c19d866f0a6e0fea202c46b07ff14a41fdc4f321c60a94649433b85a619bc3388a5114ae13cc2f48ac11a650c1e001830706472f640a18cd6860f188c0a7862b0b62054c890862f02a20b1433882d3060e32346208d2120c20a9452a430782a6053c890862f0c4605441628301207e118416983070cde19c419d832314a10cee311862b0b6219c419d8c970bd21c94642833115650cee33882a5187e312c1588ad68647030c06586230c5616c433a867114ae29542f483fd192e345c5258589088210f469a80451f1d0c1e0018671179a2f1c7ef8bee86030b4c20f84f3060234ca0a9c14f224218bc3118151058a19bc64f8ca518fa30c4152815307061a840d2c66f181a2a4a0a9c66f0c56188c65185b10a7613c4548414f8c5e188c0a882c5000619d48468153208a315c62e8bc9189e30ac62f806301c60a94183846d019e02240d2814e860f313c61582a50cde422462d8c63097e13b4543415382a2054c1918069070611b482a908d0c5e188c162866f0cea0c1c07180cf0112110419d8cef184a33c437e8bfe867719bc33882d3104620f4420883921c60ff41528c8c864718bc31182c521120c1c1918f8d19ad0c8e844867105a6107c8718323191a342468e82a5097e293a191c67121c613cc6498d11054a293c25e81451a590c1e3178623058a000c3378671179a2f1c5ec8f7f0a3d054e846862f0c460b14001866f0cea2f3c64f8ca518fa30c403180e3054a054c23680cf011220bc41581a588820ff44144153986219bc8448ca3195612fc2798a8682a305440a99121025e0692180c5e9225906ae1f585e11fb201f20d2c0030cde18ac3118671179a2f645f18bef05a617a45668f7f20aa16c456b8be082a71814001815302ff04bc5e4415388de000c8418153025e2fa20a9c151025e13cc001866f0ce2434c5ec4151800604bc5e7412d8c56188c65185b10a761c7204dc09b04e209bc643409b9576327a04accdd001b13cc6724003801a05443388315000606dc7fc40038ce200340a883150006428a006c095196e02540a9809b21860fe41fd866f011e0544338817f025a3fe40b6802b01ee106420b845d08ce05bc8588ccd186a003460a8c9b198a40cc01a8085075e08bc85e89e9014a2ff20bfc003040e314a04dc09502a60fe41fd809502a605fc337808f02a218bc3118671025a081c0b682c50056106404d845d08ce310c6478d25054a12fc546417f800605442348fef00561eac629415382fe054c8618095060242c20a9c1ab012a000c0a8866f025a081c0a9818f01a21a8461f4153812a06ac1fd817f1fd202540968153010e19bc338808b02a205b407681a5040e016c05d86c50f3e1b5c02d8c350d8e32020d5c17f012a42c40d590c306010ac61588c4a8603330464d85e919a906ae0bf8095000604b40d580d10602026c20341ab812a05fc7f4812d0cde19c4045815102da03b40148207034a0c1c29b817f1fd20254096808b040e0694337867102a205b401480ed060e0e0c365805b067602ec362879f0dae06ac0bf80951fd204b4103866f0ce2022c0a8816d01da06941c186cb06450cee31183830c5616c40438d211882347483084bf11010c8e66090db186a0034043906e860f19c4122832282ff05fc302430180060544337853701a106960a89011034906ae617906d023505fe04a846d197a025433880c70cde0544096816d0052091418080f7000611bc0688463019605fc10c858303550c0687c8c9a83570c1c662417f812a118c6628cc1088e0254364800308de03442318858825b000c6294095800642c40a8805b0cde19c404a812d18ae427467c808b02da05fc01581ab010a09cc2f48cef1f761064676844708ba119c1ff8cf119ea0ebc0c888b283570c04096c09502a219bc33a812d0676430c3478405035611cc04784150832447c899433b825a000c0a8866f0ce20cec34a808f1f76106462d802b02d91a5619d80951fd204b40a8868f000642c40a8805b18b6319c6278c5d0356021c22a90bf219a41546268bf301a2072c10f80d30bf61d5a19dc12d02a219bc29b8623012a18ac1c185b11fd204b4001815100b619bc068869507f2023c20c802b06760d1c3d58c5918ce417c1d48459071622b439e879f0d8a02ec06983ff0dd62fca34ac095025a054434a868f0c4618ac1c185b10006054462f8c67189e06ac075858b011a22ac0674695812a000c0688fe9025a054434780d707061b2c0018c67189e31742c5806c8d1f19bc338869c8357000c890412d825a06ac065809521861014103866f0ce2031c0a8816d005218bc3118525a26a085a202c0032162054462f8c67221a422a0d5c003025a101c06880c7012a42c40a8866f0ce23fa40d5840509de081c0b6802901da091429285e90d1e3eec8868d0a8d1f0c8c1ff845f1a1113be62f845f18b5101e063800321620544337867108c2)))) (q (q (q (ReplayFast.packedGroup 6 0xc0a780bb0356423407380670c5e188c120833b07f608d4022812f02860fb415f841b042e0724141800d828609c40c580bb2186408433781c3036e14b4828824721721c043b586e50e96003488d8341080108d60a180e7218619dc33a840704690ffe0cb80ce87db18ac30d83ff0cea101c2bd81ab211a039c033862f0c4604bc03e82bf028a085c1f6802d06fd101e033862f0c461e4c09782be87f70b4c0d5908d0482000c5f083fb068206ac0018be1211a2f941ff8bed075a0184169827101ce430c810861b0cde18ac33a8671080a09ec83c8247179615ec0e690b90dfe1e7c39e838b0b0618242378f7f12ba16e4564440580060cc45eb43ff8b2e18021fdc003211a2f94073866f0cea19c45e18441084220e455f8f7f033611bc899433b8176000c8618bcf02863272183c1d104050c060e88200848311442248d0a846b09ac13f41ab88da43d20d2c00302862f620bfc063009201f205dc0bb02ea32ca0a8c67105a605420bac00302862f4a0a7cbe302863372096c6770ce6050c19c40c180062f4a05dc0030c5e188c05d80c118ae2f246278835032e05141628c2b18c20a9425c8a8c8183030400183228183030405d80c5000618bc31586230ce204b40a78be3191a34840ba82c518820a940bf8ca5048a00b436285a91a3e3e0434a417f8ce20b4c52c4175a106053e05d819b029d05462f490d6829f18bc311814f058a04b406083830176061c062862b0ce2054411690bf219a09041228247005a05d40bf86c50b523e020bfc0030cde2f345e38f7f054a2a4a0bac383010618ac31183070d8a16a4238415182ea0b4c1ff815082eb31f461882a503490546337867114ae29442f490dc825b41ec05d40c1810602ec06690470c0a1b2c0608cef190e33e467690990682162c0cb8c3901e604b42f48c9f0d3642fc637803d001e1a443d8873b2082445a096c0cd0c0a1d0c279819b19e9030631180bb019a181431585b10c5e054405d819b0c5e188c0a782c5025a02ec06686050c5616c406080c909da06ac29483fb035e11d2096c62301760334302862b0b6218bc0968151991a34848308197058a05d2096c0bb033618bc311814f058a02ec06686050c5616c48238083018a19d43388301025a42fc8668241048a110420a8247039203cc20c841f0d3a13cc350910108e9053e0cb80ba825b04b465540bb800619d4338814f011a43341228017003e054405d8c5d1792313c6338bf301c6033c0bf8383080e1b1434784ef08823194210858716c105fe05d815118ce313c62b862f0c56188c2d88c5b0b1605fc1628235185505fe05d800302fd02ee0a88671029e0234122801f00060cec5ec8cf901c6033c05d83830d8a1c7c3058cf68177053c116833b0d3642fc637803d190e017c0a8909119f233bc0418fe90ce2023412281c919da0d042c58405187203cc0c4800f0d221ec4361873b0176410406a911319e91016001840517b10cee04181510ce2053c0468245003e005c1208247219a42fc116862f0c46062c19d838320aa101c22a80e3080a033c162868f0d8a11c468f8d210d2b182c68c44718cea110420a84710d2a0a94647860b19291a5634a86c78bf62a9a238cc97054a11c2362c0e3003e005c360c3db00f91a3e071839500f911c63378d2921ce43742108a7088ab000c1838be2880f03ac22f80ce880b053c0468671080a0912183c00317de11545e6805f060d0cee0c5808302a219c40a7808d048a007c866866f0c5e18ac31186750b620cec16284710d1e11042038c8d1882348483082a51522142453a44078cea4334220808d217e19c41208247048a007c041818b080e188c31585b1208e072411684190d3a1a840a18c848d4319d422082a518862fc461f84210b162d8234ed0cd045a1a543508bf70d3a323a34ac66f0d2a2a42350c58b1a16300c34ec42114ed1a5655183fd14e910660418c4b1a52439c87d8d1701e61062238c62f0c46020c0c5833b058a054431585b108e232346208d2120c208d2238c671029e0234122801f217e4334120824702a2020c0c5840701c6188c31585b1019e11c40d5833b0c5e0b1400b86770cde14a41fd807d027212140c28b9d0a2224aa294c6230c5616c43378529192e322c6498c9509e6161454845298cde13c45488a8720d62e1c68b44078d96411c0018be3060e1a3c276433b8c46054436590470ce2053c04682450052007c1208247219a42fc31785290d1e0cec203468f81d614ee23080ce8a530544338814f011a091420284ed8c4618ac2d880030cde2f345f78be11efe42aa0a8c671029e023412290cd000618bc3118675211a1104302846f08da05446318c5b18ae31745e48c4f18be2fcc2028421058a30ac15284bf14dd05460a7860508da11bc33a90cd211a1104338808d048a08b4001866f02a22f646778cf10d3633d46768405084213cc61c84bf16a105460418151211a053c04686710482091c12290cd217e411c84486f1080e10142768c8d1882342468c8c051a3a09d415280f30a3f12fc06a906e89db4224311862f058a18140619047010619d4866908d088219c404682450392007c00b8241048e42fc11686770cde18ac20a80f3083e13cc300807d0b5a439409c83e7054a06146078c8917ee323c0b88427121d107e6928d1118f2302420cc341007a) (ReplayFast.packedGroup 6 0xecc77d4a91808a02a2545c5f5088529c60718a6f80963e42532c18f054a046252cc0d5007e109c04c474b87d21d2a52bc0eb04fd168601b80728b3b118429a4351805603e407d81510b3a168431b434f86a20d3c31b4a558a92123a528c283149f0cdc19786829497117c1cc477384be1dca106c1cb21fa3fcc10649e981d60a0a4dec32b0d05265601983bb084e01c44aed0bb012d1c5638a831c911f0c5418b82ed111d0ffe03283fe916703ac24948ad864e3f92455c543038d224612f8682911f0a3c7dc4881834e3e8a42cc33d071120e60d18065210d20d62358150905311ac1ce482588d63ed23dac09502b11ece14482d48f63109c04b47af806601ba3d5c37d0be211023d3c45f1f691e7e387829a8f3b15d43b6400f82363ec400742c381b60b0a3ccc3451f691e56257810c8f27046c86c81588f170d140a847898d5e01ca3c0c34507311df630b870a8ef30cf41c5477588be05423b9c4390155099e23680ce84c7099c34082628edb0d141e7837c8ed7013c06d82610ed3060c05347638aea0df23afc57503fd1d5e1a2837c86970d2c1a486368ea7063438e474d81d212423a5c6630bc90b0e24b81dd09250aee15d86290585054e04081528b3301a42cc474780aa3e72036c45100d91d161a68fae8e87021485c473d81ae408a39bc45320811cce04090bc8e5f18e47d246c180d21b02396c44b20491c9604091048e4719bc7d3407380b601ca037c05b00dd01d602d807480e3016c038407780b601da0abc08302ad083602f820c8133020404c409d8102027211bc085046d0566041815882bb020c0ae438d80c20e321c5c0610715100e0438402871301841c4439180c20e421c7c061071d084602f82108427017c109420f80be083a090c05d0241046e02e811a823b017408e411f80ba047a08cc05d023110060438400812f020404b47218f4e1e7237ac7a70de91c7e3d387728e071ecc38146938f3e1a4a368c79f0da11c763d7905a8d1b1ebc34647138f5e1d12384c72f0e591c1e39787128e031cbc38446f98e5e1be237ec7950ef91bc63ca87748c2f1ed430b46e98f6a1de2373c7230f011b96391876c8dc31c8c3b146df8e461d4a36cc7230e6d1b5e3b5878a8d971dac37446c98f121d7a348c7b10d211b163d887328d2f1ec437346178f32185a007c697001d1a4e349800e8d231a44007468d8d1a003a361c0f30d4301748094499811a1262297c5410a5d19b631c866c8d3b18e47cf469b8c723e8234ac0691ef91a3e0748f948823023c20840af811202ba055c089015515ee31d857a842f019c10b4413811e104a20bc08f082d086e033821a8433019c10c421d80ce0872122c08d048908fe046823e8487023412142e18ce20b82332c6390cc913f633784fc89ff19bc27f45018cde140227dc66f09f50e660348398824b019409240a9811202a2053c089014d15e631d85788b0318ec2c0457d8c7615f22bfc63b0afd01f6031807c8ccf18e4333466b8c7219aa334c6390cd10b9e33882e685c719c417142df8ce20b7a0b3c08b02cd0596045816482d7022c0b545038cde140a1cdc06907350e76034839c8c370fe404d4529800641c2292c34d1f51147e0248f9289df03947cc44ed80062fba23ac00317d111c60018be688ab000c5f2441f80062f8a20cc00317c110560018bdc880f000c5e6440580062f2a1fdc003178d0fb60018bc2873f000c5e4433b80062fb2191c5f10d0508e638882078f2a1c1a0eec4390a9906962fa826482db17d421e415180d20e7a0a7c19b0a6d04b60cd853481a31dac390409b9ffa003204ac7af0dbd003604d8cdd001a026c66b400d801a081c04d81950c5e188c15f80950cde19c4045816d003a034204ac00d029a18bc311820701360afc0ee8673012a19dc19c80c10cde06547fc90110c3619d4096814f0882110c7c2814507c219a40dc8c37199a332425c8a65151503460148216813705d404ac09500ce0034103808b0cde18bc3118671032a05b40148524812b0034045866f0ce206540b68029012a19c41224095801a081c3178623058a000c04d83230cde19c4045819502da03b400a801d00523fe40739011029a0774103861b0c56188c33a8239056201f40db812d01a202547c383eb07ae15e422185a9034a080c0a890b318ea34846029061049226f204ac0950cea11040a88ca51a42310468c8c05010a063c08c844f01aa40aa068c66f0ce2022c0b680ed003a05340ee82070cea42340678441088e11bc23680d1029e32946208d19180a347468480850a3d053e0a78474825b04b461b42b180062f5a11cc331028611d40018675179a2f8c5e38bcf054a0ff42f48a7717de423422041ab81c60a0a0d2c2391945054623a82b107fa29dc1528c7d0bd2325a0a7c3fd14ed04b61528c84817707bc7ba409580ba017c617400d801a000c5e4814318a900360068cd7034a003619d862f0c46053c0068143025e0afc04a80bb19d102563178623057e11d48448094801b053c006812c829f0304006c62f0c46053c19d8235025e050c15f8ce9001a02ee0a88cdc801b08d40a18cdd0176019c861833b046a18bc3118677035619d4120826b008a04bc0738143057e085c0e4821d00fa02240db81af015244cc20d8447072a0032120c0e704fd08d60738405050506ae0a18406829f)) (q (ReplayFast.packedGroup 6 0x33fe6db83a107520ecc67f8f190a9b34b42a64db780d236dc71b83b3075e3caa71bcf1f078a3c7271ace351e960f247a64e35877e0f047ae4e3387520ed41d98f5497df09bc5f74ddd83e60a7c6ebc80f0ae133fe6988cfe9ba309bc8214d2d819602fc6964dc999523c126dbc06900c636446cb83ab1b2934d66db83a51b5934ce1888da09a630084008863b06f934b621a84929a53032c03180211fde107e30d841e9a4b058c14782e09a470084008837d0be20de2690c21f1d39347e3d18fcd10193476010801106f134661d08c9a9a2f185c3d04d119a8e0eac6a24d0b8aba15ea684c5e70bca15742bf45af9f9a0a7a2d5c5af0c4a16aa60dc021002218ec1be8c1a9a0f341c1e483b31e45341e78f83b51e65340e68183c107523c8a681cf13076a3c6a680cf1d07523c5a3b1c02100221d8a653cca5194d32762ba8c9c99fb15d412c820099f317d4052844499ef0d042004cf58e1a1e8a678c1f30ae11ee60318081010e1ee469c84331b2533be03480631b220eb46cd4ced807201c41b28ceb8d8a1ab2674c3af07763c4a55fcabf012d339632682c910e93376143879e99af3f3466ac72706412a8e19e8aa2999b01a40338eae9993087c6c54cc597ba3306407829a997b0bd41624cb79ece27a47834caf8d8a0d8a656c89b0a1a21c2655c6050b5d2d463388b50995302fc1414ca780ce3ab2652c21f1d11328e0348067194315742d64c9f80d23b8a64ec011003e080a64dc0cb017e125a64bc2eb05c1325619e83a50711324e0e58277041d1e2623f87890ea1324639a8748991f11b41cc4c8d8866322e1a384109913076c10b4c87814e3206176868298fb13cc0ae4c7b80ba064484f4c7986aa18da63bc26f042531d606c807c97c30ba45f04c738f461dc42b54c718ce20ba43414c6f8d123eda3bac3f30eea0fda636c5550ad5319e0cc83869037157440d4c658af615e402b8bca8bd717ec2ac85ea98c70bcc2fa80a504d131861b68373005d31663b8878f0c1931566b88eb707523ae2628cea51d7617a476247918e3e1e42627c8a90b7e1fd244bc5cf0ff121d6343866690df390475682a51dbd1eae3d5843e90832264286886e903717642bc480583da15c2401c08f011613fa3ffc26f0e391ff601282168ff7139433447bf836e1f3c28a8874866b0b3462a83350ffe206c3fe8805051a190c40087bf0ff6132440147fb8ff60424416c29d0e0e1eb432b4805837e2014286880090370cc440d48238c7617cc341481b85de205e044808d04d2098c2f98c40901f1bc438847ff859a315441186430ffe1e8c62d87d88fff0cd43ff82cd18aa0bbc044808d0ee2313c0f2880f066209a2407c5f3108230fc41f480d850e0a723efc0890116061219ac2cd18aa0cd441187d90c8620340f58287102e0a6a3e0cfc321250cd662482cd18aa31740db81c306691ef61248ddc866b0cb419a83250662009410b87bd101e1f043ef480f8a2220b23efc247002600940fe8089011a3164407863b0d0617c43ef80931ba237241528dd68f8308bc3f887c103d6206a417c0c7018a023c04587c38a6a13fa3e0c82f0c86225c32b90cb10351ef61238013004a07f410b808d0f861ef43e081eb18a231641698e8a902f1c1c3d68c5a901f203c0f581f30fd5203e3ea81ed102d1f7e3ef81eb101d317e2aa856c98bb031404783190019316e2e7865498b33a1c71b82a51cfd315e2e3856c98ab06dc629c7cb0a2a21ba628c08b1cc1313e044808d0662098a626c013004a07f2625c5c70fe931260628023024930fe2aa8c3e988702f41414abb88a22aea620c013004a080a61fc5c30ad930ee24b8440987300cc03890bb0e49225e43584d3112d30de084880c986b02f413f4c3183b20862617d0f31fea0462616c051015530ae0ef81e10c6d30a60e88218984b2f3c17980a89843017c0e5868c83eb087c0e581f4983f035c7494c15833e0b740b24c1181ce303e0cc80ce981b0cc413e4c0b81ce30260cd80ce980f074c1214c059dc63c340cc832706210c7e18f87270e523f343d28f6e9807170c2b88f730ca9300635287a8956b112c1d78ab5071d2ffe0198bfd8842025a5fcc4f30801055e0c480f302ad1e5602187948d9f0efc25780710d9e04325fbc43909292fd61a28051087602ac2f9837e815b01740564bf38aea080a5f8c057005d2fbe0e6824921692fb6327863697d3030c3024be78afe17c42f980ae97cb067407e8124870311941c0425f84be2f8e06e80aa97c30c2414782de929325244a585c7148525262e785c312912f762a9856c97b31a1c3414bd781be12525e9c2cd0cd10e061a6839886ef0ddc00c8380979f037c0554bcd80a210cc5e5c34706f12f2633286250af52f1e052816303092f0e344854e974b18c42bd857900ae0d241bc4ba382c613f25d0c561005d2e1e3d1865696b315842af802e96a30bac3414b318c823f1c32b4b0385ea0c7a56ec28905b12b5e2aa85ee959f0b748474ac581122b12566c01503f92b2e1a283cd1f692b2602880a895832b240c48ac095932b2471981911cf12b260c7818b032638d2455c0e911552b060c6818b1ca92afe35c873a95770d041da838b156b1e5c039453b833603a429d412180ba12fc39b8fb302412ace31d8202954700e41d4838b0f2e01c2549ca931dfe0efc77b4a938752) (ReplayFast.packedGroup 6 0x51c02c420d8fc21eec08487d282fb129c31b40cb8232032c1d983af195a05f40e18dc882fb0cac65681c30a8614e408c80cb01de05f41064281a1821962106c119075e0ecc65b417d8322115c25f82570dba1b9429340cb8232032c1d5806302fa01647c68d8882fb0cac0658119097a34640dc87c7097a204c08488608197016403180999f1a362a02cc1190656018c008801f01960a046ca83a319de363c6c080590076010469c8cfd1ad10166161841b041a018c06583a1065601946a680ef0502365408c83a31b1e36040be86d50d7233bc0338d7117aa0ac405f80591a461d8c6b481cb0d220d046c98433149e34e406a90e101310b0e03180cb07420a046ca8119074634746c7420d8196018c08c82811b2a0e8c6c783a10f72106c68e417d8196018c08c82811b2a36dc19580651a9a03bc12b8d990a8211ec44d40cb82fa034c08c83af0752018c15883a101963b9c77082c31bb5032e0be80d302320ea41d983a1019602fc1068493092e0cbc21b85491e310cbe2a48dec841b04641d7817d01a637ac66f8063056202fc141827f066e0cbc448417d82320ed41d7806900ce05f41068d011d7a3cbc87e8c9d1d3908360be81190752018c15883a1019602fc033820d19b23adc87e8e991dc209fc4f4825b18de125a106c32b006a05f4037806305620e84106832d193a329a196cd2d1a62032c05f8c9b13d10ca62158492841b01a469f8d0682fb04641da83af065600d41d080cb017e01a4033806500b2007c35686b902fa340c6838ec31c9e3cbc2a480ef0922106c21584371e5237bc1a08099065a091c11f8edc82fb1aac36986ad02320ebc195806700ca08341408db71c9a3af40778a651e1e0ccc0be854104ae3cb20bec32b02320ebc1d08d310d7200d4010801106f2032400e841b086210cc6f5809702de05c47cd8e75065205f2199c32b02320ebc0328e4d01de019c75e86ab006a0e847938087068230843b18e9c85030e8406580bf21de018c195810700ca052a12bc191097e046a106c119075e0ea41d98f191e2e152408c83a9075e346478b41198742032c05f806904ae0834199811919d20a0208cc33304ae01a410683a1019602fc08c8f23078e0a068778f1c82fb31c40b24119866601a4106825700ce3ae41d08011003e344478e80d702321aac87e8bf31d3504661068257065601940348e4b01de0e841998d111e3a035c65685411e420644226854505ea152c66d8063083202fc00886d3012a04641508ee3180a0c9c16882810d0605f417682eb1ce6029c0ab81711bcd151603280691c96019c75c805905763c3413a82a50f6e1a62199c32b00ca083403181070295083612b832b0742032c05f806900ca0084008876b1526051c77f8e43078a0f2477e8f03041a12441bd85430aea3c041998c1a841b01a403184190586377c06980671d5e106c10686ad21fa3274747420d81a601a40328e4300ce3abc01a801d0d72025c04c8c9d02de05c41998e8f1ce209242a28ed3041a30541528ef0984b10ac1bc42c39a62032c05f8011058610dc6124c8783220462549c25700d22a4c0a38c8695271dac03483a11a222a4a140c0bf0042004414085f50be60dea643cc87078a0efc7a44c879e960eec7ac476b866232a2371c3c119f51516034801d04ea09bc7788c151da50cce0348ccd05b7087c747425780d2018c1958d9104ae0b6a196c085039e1a4216dc06900c6350c430806900c612bc6d383a11a4601a40318bdf08320ccc6c342578656018c03480651aa203bc0338d751b222f7c20c83a1019202fc010801d002232b46a38db11c2636cc25c84c7076e36d46d385451c3e1a0416d8da114ca1b547f8832d04ae358469e816509ee0bac643844106f1095e031806900ca354407780671aea299436a8ff1065a415c13a80bf00221b8c69d876b014e095c6b582471afa072c3a146e3807605c4086432d80c601a40328d5101de05bc0c1810d007634ea16dc32d00c601a4064817d1ac20c54340806300d201946a880ef17be106405f801105a20bac6438d3b007605c40ab810d0da21b8a0bec0c9003a05f416d81649c3f01a40318bdf0832348c3414e1380c601a40a38d909a8f32b4031806900ca35442a185491b6a12e46d94d43828e36ca6a0c55d0af126f63d486588a9b148c37286dc866732a419989bc865715340a3832a8d4f1a9c32c4d3f8a92346269ec0c9003a1aa4694c2ed02cd15362a683a10656344606580bf21dd327e69f8e13075e38522a6c32b0a9a04f470a454d8a9a018c19583af027a34fa2a6c32b00d204f4709432b9a220cac2a68c9f076604ec7074d118656327c034813b1c1533fe7e88654993f15341958ee90766327a60dc4b90fc9153619580631b0204ec2a64bc587620ef46d3454d8656018c69e432b8742032c05f806900c634a4195854d1836350c5e28d47074a35044f48d2d1937344424b4c1b8656153469483a1017e33fc1d483b31836387c64d89e91a5a3446637827e99ff15340348e13066227a22a6c0690a9a33fc71283c51c4533fe1d983af1c55153603480631a22350a195c54d19fe36dc1958ca899ff19fc3408d29149e27a22a6cd290742032c05f806900c604ec6db8cff1b22365c5ea83a51b1e153424b4cff9b6e34a41d080cb017e01a424b8cff1e3e336c1df854d1e25))) (q (q (ReplayFast.packedGroup 6 0x31945d28500852b3e946a88295052e31827d4c55d0af92d561768fa8968f2d545a34fa99cf2005c055c18501b602aa654cca9047e3e9e00b802d06f12d1e5a3850f0a0a2d127d2cf9f1f7e15ea5f6c63b0aba2fb2592cb190a1e2c927ccc2ed1f3e17c42bc857b06de3f047cc4c758be2028463a4fa18be2006405083751a592c8e5918b7a9537262471989e489a32a6c2688a688d4f1a9c2594f9f8c66158473c4f9394f613545334f83818a3e0a633c461081610f261dcc6715952cb6044808f017a031c61d4b2b8116006c7cd44cb96562cb459184ca96cf00a42538f92966f007c0674b2b96ce2cac59b4b6796ce2de42678b24971f022c0128e78966f2cdc2638b8e964f2dbc0db868a89972dac2658b269f3b119c29a49438b9a173c4a14a1b8b9a286a7cdc2e105c602347ca4f9985da3e54017815f1cf13e5614a8297005d34b66968442951319043218a889f2718ec33882950ac218da7c8c5d70cd53e3e0f5829a9aa315e46a885809f1716b42d48f8788da3ed27c1c1a71f89340e2f88d0296df18ec2f88c80968f2dbc2848b469eff3eac0fe4b8b8c9a0a3c1768b8a9efb1ca41904f6f8496081c395831c9ecf139c34e4f5f83d62a4a74dc5cd11752a465488c6703bd2e2e16f84311d352dc6286850516e10c265f0830917153d361a384169e43190c553470d9eea1e8c30a870c9dfb184c6604edf809a029a74dc2cb12e524ee0f981ef12753a6632785650c6d3a1e0f981ef127939fe21882de9ce318c43138e709cf308fc7dc482d850e20b25c4c641171139c610a85b09cb73dcc3294e4b83d6265a71bc6390ce20a3c3268636995332a411f4e358c5216b253cca790a0a29ea719c1eb0495389671285050a162472712cb6f0a22246a70fcfc70ca9384e14782e69bdb07bc66e493983e607bc49c49298a2a24a2654c561195124a6283850d125132063388c80970f0a1c3cd8b8696ab141c289850d16a9377e283850d173937262648b909b6f036c0534d9983d6260a164c28f17c20c2432682c908620af249fc1ef127d23be28688ee9833154c31f8c189b270a1c3238616974316042bd83751741345e68b8b769aaf203c14f4c6785da102c0b18a9109fa18d4170823f036a007c6334d518c663efa6a5c64f05812cae26484d5165534fe69f8f7099eb07cc63cc28719ea195a5c5c43112e52cee0f98a93850e0a6a548c2ed1525103e1a98c78848713242698b8a83bf352c59d8a910862023c12182ed02c603342078fad09fa06147e281df0c4e049c09d81b705820c5a6a6c469019d0ba6174828f06120b826a5c029047d24464888d4b121a143c48e4d4b8a22145c5a349118a26143428a89109a8f013c0544d4395d2145c47c4bdd83de2f726a0c34d08ca104a69fc28719e934f622e84969a63192c2d84d2d9a3611742224bd985de2f6242bc05910ad214e02c88529a4700a41224d1f829a2b72244c489019d347631c86850d05346686086569a2f13345b44d118352033a065c5590c7e032a683c4691a0d0d561aa83470af107860f081d30af5341e122802d1a35340e1b8881a9a0303a424b4cfd99ea196267dc5c30c19337e2eb855d19bd33be084829e99d3175c6a04cdf8c96169a66dc70b05352c8e26684d7164533660848ccd99ae203205dc5c901752c561908b150ca9331600c820297b318e45ec4cb78bf62e02654c1d30afd329e2d885a90bb63ed264ec3710afd326e02b8444991f347c7b84c7d86ea07ec2bf4c77832a033a63ac375088931ce23d860e98bb07641224b2d89a2134c2628b2c98af17ec7af4c21832a071a60dc5b519891e2606b8788823316dc08c47bd8f7a3a2a55ac0d7156904860c8812086a311b41a8406d81ae01b224cc6330931130632084c0982b38cc71a4c05831a31f25fbc0df17ed07d601b81f48f6303543d84bc785da2f1a4cac0d513291d0e13887428e6f018439b473380661cca299c4490a650fee0d083fa8657068419548ab8b6a2f723b9c19b11551c9606f87728d83038c360472381a61c920cfc0030e4505ae337867102d600ac0b480cd1a36067c0064bf3808a31d25eac67118b92a465488b3b0155090e1828413005a0d4c5d182429677005c11f4acb82c613fa549c16309fa18d47dc4a91818608fc016841294cb11ac5654973851e0af24b8c1ef18ad243e2dc81ed17b923863b886f291af00a400a820289330b8417382eb09311da606d8768919f074410d48bd8c6616b245dc60f18021962448c63505811f1e024907c871b0cf41c647bb839e31da3dcc0530229171628385c48f6f3ca479c85e91db91306264849d0981171628a8513121d151e2e285468ed72cfc2fd8b408ec7193c2ae85a68dcb16ec2e789728d333ee41288fbe8a97151c59d85cf12e1151e2e885cd1341151662c857081b30364548415381aa113c0a94533867e1074200431986320c5c293c2e91f7112462ca8c8e8863076411f42db85b63aba1fdc46709ee14ca19bc33707f6233c0f788d687f707ac0f688e0866f22ec46381f311790cce02880a6865b020c07981891ffd046631f855318e61952065cd170ca9016602c80cb0232019419983b30752395c1d0806307f60ebc72d832d1c890cce032806307f60e846ab83ab074a35546a7832d1a950cbe0bd80a8865713dc0b342c38a8e1a0a065c0cb00b3) (ReplayFast.packedGroup 6 0x2c8c31b496b806a01c24afc95b12be0bdc4b54b5583d6089a5a6c1eb21252d2e5aa8dde966f0b0407f863696470a44591487580ce21d2591c293005d2b5e75f8e9f043e365a354c18503521aa2547ca8f16452ae6052844089a313445414a8f89aa134c59c4a899d5a32946c04a8785320d2a4f5c0f901f618da4edc1b51a2126f675682231b01262e6e087331be525ce16582bc927f198c78b487580ca032418a82ba90d7129427e486985ee33720dec28f03791e1e6eb829a8efb08b41fc85ee8a5711a455c44a18c82387a24fc64f0b51126e0dc80ba837b02ec0d681bc89071c7c7be43878c961a1427085db0cc90c7e34284e517a506f61768b8f0176058c73c81bd003e033c205852b15950ba617485070a122d32174cb730a262d5a0efc76f1155044e2458483019d02ee05d8113070d04f61ac83f28227143405d813d16fd02ee05d82e91bbd02ee24d80bb0c6a077c18f84d310d621a45b8850f02c614040898b4a863f02ec14781df09363c8418f850d150233d44f0449b863e02ec31a8ba303be1554147849b12e6127c4f2449b8a0a1e1c4de89da863f21d4174c93f01750b8677e856c81771df45d7831f01760b842aa81df13d61df40b182e91512262a05dc0bb063f1df46ef40bb85c22e8c24d81df0efa058c1748a890aaa27ac05d84a112a50b863be8ddf03be27ac3be82ed02c60b8417a8a87063d262e05d89810992262a543cdc916f50c7e4f78b0b03e60c7a4f5c77d147d17de2fb856c93b707cc63c8ad6937b13342698b6492e7133426989da9053066441447878c82190c543449f93d6127c4db84a1137d1df65aa81df0a1a0bb40b18fb9045a27945c18a3103e61df20efc1df176214343c3493f8c6a2e8a3c3c1df17091e165d4850d16f91df62e18787049517de37889bc8bdb141c54744a18c862e1a103ccdd05360bd438882e3040e08b4125424d8ca63dcc62f41df83be09341c3c13d1755077e12681df175d0c2e1478e7f12e50b262e38c5918bd077e0ef8387059215541268b9d061627ba1c3c24d03be0e1c5c582f5161628fc2aa831d0e4e1dc44b8899c870f27bc5ce855506172a745c88a3f03e60a1c25086490efa2a4a089c16305da10340898f9483bf058c2aa824d0c7204f417681df0d0e0b246388ba30bee126c318863503762e3c1708fb91cf20c2c1168431003e033c2058acb08de11ac6988fc50bda2a745c88a3f070e1e120efc93f02c609341768ba303be18d45c78fb91cf208b40da81a91f822cdc2058acb08de11ac7388fc50bda27bc5d6878503e61c7c455493f849a28fa390c1f3127d09367fa824d16a90e1e14386490e4109367f1824d027a2e8c318863505da058c73c801f1f7210c4170830b0c721a1c63885f703760e1c2058acb08de11ac69882c90a1a27945428b8103e632a249fc93f136d319e1af8b4e95af143453c424d849a2d522f6c5550bd92a6e0f78fd88f0f3f9c62f44818bf6291a126c24d03bf058c1768ba30c4e18d473c8fb9002e10c405581df1f0620a41658127058109361268163027a0bb47ef86270c6a128c73c8fb9002e10c41be87871f0614d44148c670596120409982c08f0f0bb40b18fdf0c6a3ee4116813d1fd2058c27f850d07f228c45c18ad70f0e1c0454d424d849a058c09e82ed1746189c31a84a3171e39e47dc8017003e10c427380ab06fe077c7c1853b105214d4165846b058204a41f741df82c6077c27f4ba382c60bb45d185011f063e72126c24d1feb04f47f4c50d16fd3f860f5899e890318d431386791fc20b2c334424d85da058c7ef86351f72139c31381b5045a39e400f8b8f1fc606a4414838709020b2c205866b0cd22b2c2d9867918ce11041ac8091049a33c628689e4849b07cc678824d1fcf1c043bb4113822602840c24fe38a1a28c27f0c16305da06a44144fdf82c60bb42808ba308163e0c29a4fd99526203c62f4cc19982317a7d6c7390c1d3e963078b2706391e463c8860e8b1b143451644898ab2191c2fd820b0b191206240848884cf01a41334d5183de32a61438c1a96bb15e402b81fc964f1a943954a918b9e253a513cff10e7521d62868505144d0b3616688748d37139c166869a827b2c9c09e868716de3eb45ae4295815601440c2413d964e0bb409e8ca902c62a447c18cad1aa23e9441486350c52140404782949f4b058c1768b27195a3544147864d1cf23e9400b8679015604ec3334fd198c215e261dc50d16e9197e1658666827b0bb432f8c3b02c62a4409e8f83105218d462bcf9d0a0130ee5a3865f9fa22c9c5ae8ca90cbe30ea414c31705c1197e5b7865f0bae18042ee88290a1a2db45c08c57165132a65ae8b558a1a14145ba413d964e0b2c1768163164e1774147864d195219e4334813d16a93f465ae8f9f8a1a2e0a7ccc3730af92d765938f990d0e2dbc5ae478d8c4e1402374c6e90f193e667cc8b5c96cf00b45b34295852a19e43338297828e199214acf9f052a0a5a7e2c5fb17593e665938b6f1f8a2ebc6568d510bae198413e8601175a17ec7774d518be20bb46a8837106ea2cb47cc4fc582c6377e6ef8b7a96f30b2c3354b5b96b614345bc4fc1862e3f125bcc50f16992d6e5bc851316b53ede2338412995332a47dc4b27964e3ebe5ae8fad8a1a31962878b4e96bb2dec2898b5c9523058c54884fe852f)) (q (ReplayFast.packedGroup 6 0xb4e16985b51126141444342d3912a1414444412182421fac4574201818e181c100426385a62112100c0250436023c6bb808d040235e42c288a6840335b42f48d7882430314046808b04020484314864f0631048639b853706f608042c18527018a023c046808b0b66396c2d3863306320a843f881211b7612fc3f385c710f9048604581210bd2370c1318d628243023404581211ab91fc63f885c711391ff60638caa8e6f023c04585b30a02189c3188e5b0b4d0dee047808b0b660dec29b85010c4e18c484485a686f70dec10080c7018a008c2d981250c9e0ae4655437b8b06149c04780270026022c6a48d591aa613cc22b834106f610043a4904907160e841d3837d1a9d0dee6ac808f1aa6022c6a484f3011234dc2108d5506f6200c446437b811e354c0448d37018e02f401380130836108c6a7837b070e1252100c7ef0b66080432580c70ffa32aa131c18901e612fc39b873f1f62046a100c64b017a0224009808d004a022c2d98ce51c260b2c33386790cf60a0c134820104c635ec00980250406023404588a5108a1fe441081ef1ab60b4c6b242eb811a022c17582e28ddf1cdc3778c04824303cc0908d7e84c7022404682631116171c44e8807045e20fa445c7f10fa208bc3ec47ef98962282293c5b30fde149c6c88bab11162e1c29bc0c7018a14da699c2d31b41222e062808d0116189c31886350b5a34cc0458d61011a35f46d082e7111534ce15783189757022c6b0808f20a5222e16988428a4f022c6b0808d1afa023c6d780c7018a16cc32585270cce1a1430285351b7236d427f888a8a4f022405e8013011a00942d9852719ca080c5d58bef8506098a5d5cbab1b0d149e3258583011a009404585b3042e16b43198bef0a4e0cd25f7c025042e35d40098d6b011a35f41108bef20b237425f7c08d1afa073c0458d61011234ec062824917de1d0c1688d328fdf1fbc3f5c5b50b7e1faa829c4ff1b6a2232445c5e9111540de6dc85871ae91fbe3f78013004a08646ba82211ad7080c6b54e5b818e18125d0c5f11741392e016802b05312e4e2f8857896d7396c63645c98b9240da3b6c63b19721db465d4b6981ae330a51cc0ef023908460e5821f042127b65be81ef130d26ce49881ef1199251e4a38a3903da26ca49dc93b1c9627b24bfc4ad12fd289630a829a92ff2e4c4bf8a250c762da431c82e116d52dde31d86390bcd25fe31d897f16d207bc5124a298c762ddc4c081ef14511e5e3cb8f728edf1dbc2b5505184ee334a826c79700e91cc68008730a08f10cc1bf5045886e2b2255fc0d51ee6108455f5043831e2e2a73fc0d71cfd410608b814a972718ec31c8b93131e170c4c64b938c7618e42e785c717253c860218f209a1f12f425c8d0ea07f193c16242d9851208bc16c435586aa104a5aac6f716a940f617b831ca07707cc170493f927e3d3a81cc23d05c940de0f782e0a06b17cc2bd503388ee183a605c46f18151e463c88570a0633634759821f1d2d324619f840319220d92816ca69068e0032815c5f10b01409e0468de09e1b3c342c48eb486af10341ab464783a20ae410b42a98c8e082c154502588be0e7261bceed1d1208847564bb5986e20ea4d2c01900f9267e4cf8bb5134216d44d250239342252c0f9893c948707ac0f68a4298033004307499f8b9e170c2dd899e9eff01247bf4bb58b8e16fc5da50218ffa033a80ec03700e14066079811a9f9f03cc0ac4db59b6a13cc6d745d3899e19042e986531f9e3e3a80ac4eb02cd08162ba8204873f05ac1cf5013879642a2808c34108a20e2a801c03300e12a1e016802b150d1b6636c86be9fff012410181fd1ffb17cc2bc4ffb81ca0fac24b8bf3091e11742214ff98aba175c2bd41d983b2085a386c465069a05422ffd0690c0d116e22d85fe85c31c3430882e08e1b1c3432a420580ae08127fac21503f93fa623384108ecf148c0ac900b0ecd2f5e2178bd69fcf1a1427086649fbf01ac4dec9bd1dd93f660ca808b01d240b20b2c19502c93f060cc8ffa82ab016c0aa47d1811a022413187d09f3b064425c8b8a9f37115c64a4f93889612f464a4f838daa3fc40874f7388a20d041c4432b81fa0caa367c0350d9d3c8619e83a5095e0d8a60dc1ef18350b5e14482d69137143444d4c019802195277ec06700ca18cc31282c085530a3417b82a89daf01a403380650c9e135c31982c49c4b029454549299252389263ec5f518f934462f98d108ff7193434282cb0ff53a7e06f8a509cff0eec01c80709be701541bc4de181d2421a6efc24504d5375e044808f08852e1e045808f0a012cae60a8dab170e3702592c2ed01160234062888f1655168e2d18636834f069c18a4b1d964a14342898b1c89af193c2d644d189ae1342698c417001934462b081f90af533d607d818483c307841224cdd82c204440c24cbd805e057c7cd4ca9997a387a652c22f049531e67508def04923b72638c08b011a3ee23dec7bd1da12e3e0478b8e98b314344c44bd39dae37841248e9495d314342878ae8975702f413d4ba3817e09ea5c8c2f7140521ae0b0886a96bb015c2bc47b1807e1ec2566c63303aa2d72014c02915992e3e1a3802e971703bc08d42378bd208da534cfef0019135e7c984d714d10e662358398970f0e9c6d94b73859e052a534ca6314ce134c5344b718c9e) (ReplayFast.packedGroup 6 0xe3a3fac3e921dd1fc62c283b5209a0e3a3f7c2b70c6e0d2c07f84a68fd7112419f84028fcf0d041c543d787ae26947c047db9fe601ca3ecc06301c6033a3ebc08504e2413a3eac34b17e11f4606b80728f970f4414b4491879e12423e1c7c31b560ebc7a747c387460ea46de47bf96262b6417b8aa48f7b2a8458782f715a91eae20e8c908f3f18ec183478d83021a6a39bc4bd12fd1cbe02b837e8d3f034c61c469b809a0452303c0510c76181a32fc0550229181e1a39046893325fc31c8607093213142668a2e8933181c31c84991451181e31d86390c0e28a42648ba903de266a303c63b0c72131426689ec8c07260c4d0853789922632293c4bd096e311a281cc3d1a1a3074687897e8933132451e437b80160e2219ac3351d423b0c10f8d9a866b0cd411182211ad10cd674182251ae10cb6272866485a727fc4dd81f3152908ce81882d30466359a17cca8515860bdc57d42eb958e2a3417b8b0085c7250449c896485a740c411282211add0b360718297809601f213dc017005a0df2131c5150a2e2d22118c3cb0af1006e44b801a824318143b140c7818e13242698878818f218c2668864818b022c04784ff0112009c009868f0f5500960138023094d006e00d81211081006e00d80c7004e0544063802700363ed42d9869b004a192c09080c7018a02f404780890046022c2d984e70cca19ac29a867b09fe04ec35481c6804b396c00d85b3004a031c013867b09ce1cba012c64b018e009c046802501161cdc7dc8633042e329a090c01b018e009c45c8fb5070e054203fc5f51ef1006e09080bd04621efc14b801b0506205a00dc7f900361efc05e827b044a016c047808900fe004c0468025011607f41318e891d2239847478dcf1d0a086415982af08a20d041da80d30b0638e4745838b031209c434f4297803619342d9867b0cbd006e3df80c50b660b3400d82d30fb20c5c046808b05ce0b8c314867b052d0b4e00d87bf0fae1f6c14682f705a607943ed879f0fa90b4e3df80c505a20c4400d87db0fae0bdc05e82830c0e1f42131c0bd00260094169401b8036031406380bd20421efc0098025062e098c17582d384f607f41194263818a006c06380bd204216cc13185370a4e16fc3fe88ae84c7023c04584ff0f7e006c06280c7017a408411182d3062e023c046808b04c6398c7548ea709e620f442382f71055098e3df801b018a031c05e902104460b4c624808b062e2b0402d808f011201fc1318e6b1cd237347188e6708a60ed406984bf04e21a7c7b9426398921efc06283170446006c06380bd2042023c1318ec91c7e3b1c27984bf10ed0b4e0628317011a022c7558ecb04c639b2166c01b018a031c05e90210f7e16cc05e82831fbe1fe2119c223044a3a02118c0c7018a006c05e808d011616cc62982cd037e0bc4118884301761cdc17290210a06313a118cc53059a06fc44c87f5004a08c410c85c70ba2228442a8d030a1e217a118c1210fea088c45882cd04621fd42d98c4f0c9e171c65088a084630b4402d80c7018a006c05e808f01120234045902118920cd475d8dd31cca3ae47528e3d01a600cc2288341046608c419642cd8b6604843fa82d30036031406380bd05990b4e4248c530fea22c4090822300b602f4047808900fe0234012808b06f6384c42182d304f620241178ea31daa3b4c6ea8ed104320ed4228834101a60bec17c858320950b4e05e828305e60b4a1bdcc53018a0234045888e85a7022404682690be61fba166d021059e0a0c7ef42018c7617cc6374121859a0b4c1008121189e1fec2d9837b018e180c24c86098be21e3224cc0250432031c05e84950932225442d84791b11126630484991af11e3659683711bad1cde1478c708c13161c2c28eae893316246dc42d3859a0b4c1004319811a022c14782e485a702f42d9828319ca313a166c201024216cc72d876284031efc62185b305a6080406280bd002601f418b869b1171080624c82d3018a023404585b3062e0c641008629059a22a224cc2d3004a16cc10b80c5011a022c281831885a704842d987bf05a6182441888490e6e126442182f71b051266046808b05c6126434085048e6f2124418808d004a022c454821b0e6e210c17382e30c6a0bb45c387cb0a16223239bc73705ee16246b9460982420b4c3c688af0403031c30480250436080481b478d818e181466f4737811a022c6be8d331ac108062c482008a0b3f6c68542d385a61412303c089011a1ef2169c7370b66181c16980bd002601f427381431f2d0b4e044808d0cf219ec1348837101622d417b82d28c0f16cc422808d01160b8c17586810cf6181a39bc7bf1099181e05e8013004a01f427381fd179114163df88490fea20c431d85b30636181c42182f70a09181e00d80c5018e02f48108bd5011a022c17382eb059e18d43148f7f186d141618d801b018a031c05e90210b66141445482cf1e19141605e801b018a031c81086050b550b4e1178ed08243048428282d30fdd140e31488bc8933023404582e7093238d2169c0c7018a006c05e80130b6601f481084e70c0e14dc16981430a050b4e2d980bd002601f47f387fd05a5181e06380c5011e022c2938fe70f85149e047808b0f19140e04786270116140c32585b30cda0b4a282c1210b661fbc1bdc64d017a004c03e84e716f1))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1c7ed804906da2c8c323864f02860afa03dc2ef07ce3f6c183806303a2031c00d807b0c8e193c02483d10f8e0db46308b2303fa03b42bb83710662167c2c1879f0286104415f88810d3209a412282d11c823b8c7378ee50dde3baa34cc6991f810f962e2890c85df0f9c7ed830700c607447e983e5018e006c03d86470c9e01241e887c706da2c8c0fe867b05e60bbc0a182bf1102153c0cc81c68f8f07443b182028c8f0f9c063801b03a2012403182170406048c63045a383a2018c02482030ae61f1c1e8879f00f63f6c10c8411832a0dc419787631982225c04d9008818f3f4c2d180c71cba3f4c09a8f2e818f01240e880c704050c0601d817117f9031e1808e5b06da0c047ed81d10432167c06384110b4601243cf806318c2392432380ff001a2dc2180c1d1060110460e890f10603085c0e883010431031e0e8804900c6038c6148fdb04fe080c180825b06da0dc40638331882211a47f740c780920f942d187e71fb60744101837106da038c13f8c290602167c45382590f3e018c0d5833103860c9c097809b1112372c72c8b710842031c42f47e7825e397a2d1c1d1042e04e41f283d11fa60e84024879f03a2018c15087e71c5a3da47ad8d27097a28e410186dd0aee0dc48678f731ec6023c5c782750b461d8c10c47e783a208641f283a100c6160c645844b184e1b7486787e70ff20e3c25e8f6b01c2224a613c3010b3e0a8409c83e500921e7c0e880630d86080c6138a39097a34bc6608e7c984f309c6608dfa99170c042cf813907ca0f44024879f03a2018c68a8e2704060db42bb8371198239ec20881891eae11247ae8cab0972337a208c08f08d2104413a8c8a99573d747ab8cab19bf42247b04cc186da022c630810316e132ae279853d0a991f9e22587e68603193c1e880490ec632ac2d383010bea158c1bf47e7871e1f9c25e8f64995732ac1834cbd8092080a183c049060d32ae3b183d110351ee63dc865f0afd329e027820285bf0b7c1734c8b80ce00bc10c8217094a2fb22d1c4690432322c25285a2992312940824753811a3e8a041c0830ea5320625c889097ab2f5447a4c538a362cba390c721129a07b40f789b6989f145c289890292b3254c4ac84d312a11bde37b822a989712dc25c8e50989302942fa8d2c8f0f07bc2e38786988f11a46454715869e16c20a6c14d21490aa617b8715055130e67e98ffa986f03840bf4c2b8c7e170432a4c1d8bb2342a4bbc989135613544bb4c09924613544854c0583ca342a5f8c011003a018c5f8423187aa08c25fcc651059d281e50388f502122b0a3cec0570f392fc608a814a97ab2f5447f47af81a61eba039c3a100e52e465c88a0697af248c2888b7a97ab0bdc47848c9851207bc66042938a2a232213ac63305263f42138c27504e23a92498cb7f0a2a24c2403c6290c4218bc31a8806958303a456047f988ae1fe25e0c45119ed1fae20e87ea8fa30f1c3e848a78596229a410c44b10411f6604787d89757034c8014ba988ba2f5a013c4b71f35004e01380129173060445c40df81be41125c3c2ed19792cde1498b36964b192c653401380262c922a6c54d17152d4629290a90881036e06d8ac8865f036c1974b4980a63f22448c18920310ca622e83288fa300dc11287d0910f189c44847c3910e1f0c1d983ab074a36a2443c88716920efc1db8db096933d241e28da6910f221c7a54b278be2121c1b8843c95df11cc3074a3b8bea3202471c5670bbd141632585051941084e13b82128f170fdc3c583f48b1b238c2c68a3a83c708540f14ad98ff60492563c6a30ca928b62fa8b5091c706e4516851511c52b062318c0e910f221c7ac4ab98bb63d9a539cbbf0bf62f02206c5f1081a0dbc221449788c6125a51ecafb021223fa3a6c5490e9912262df84889157355c4554a2983de355c4b848a58aa62292146c28d0f351b6601f83630db2025a0f9c1f30ee23f34512856c8f0f0a243c349ed86e240aa2dbc5b70c7e419a1a7c34f1f6926a639d86ad071202d403849a585ee2b9a4c6c2250ad201d467583668d9f03c4367496588a62fe24a0c053009e061245ec5790abe34b245cc0db116b013405448af83de15bc14f48a99b023b9c1dd8ee0914f139c326866a914b0d842b5480f8aba17647cc456f901e15ba450c48719f12276029804902950b7e69482de91332c9c3064897811e019c6a6489588ba10bc1824893811e119c604485b90b6378a446c6790d020ce2445c487088922263138635057d221e3e183bb1b6521f62fa84928fab019c3ea48798be615fa3c9c0f30f2521de539851314f521962fa8ab890c710cc7a6485b9db2092474b485580a22e3a06ec0dd04a609fa426c54107f51f560e887d4909313342698aee8d970e8429243df88ba0f7a359c54307f50f7e1ef832883ef087c0e580370fa207dc36586b2908f17ec4d447db842200dc3ed43d781ca0f5a3ecc4690fb11de622583a30ef11fd607484630fe912461a28490908b17d413f484381d6421a002c071000a084a420c2d11809168e2cf85a2907f325c21882e68f4f0f543d3483d852239c474c4837889e09e4827423784e608da418c6df08fd20ae0e98251047d0e2e0388007071520861d18858902f37147c68dc6900f30ac1224155878e035c22681548ffb1b74867838e823f3ecc08f47f9897e) (ReplayFast.packedGroup 6 0x168c23888bf93d6052a3a3c8bf0a2a25b2319c633159a15ea156cc370295004602b855d0c9e18ec00d85b31f4e0de45d284e909960d1465085a308e22fb43a38011055a052a480c5131225231e5818020916f1434289897a915f107c060407b80f60fc2451c30f019d227e25184a50826059427f489b84ca329c134489992de13244b648938a12246a442c45f069d22062e18880910711bc06748818b9e268a43fc21509ad21ee0b08c9090eb14344c14605872a1812438c515118d21be533850d14c504f609e8c4f163121b60848cfe856f145415b48678a2a23aa430cb290a2a242a15bc2b712050bde17b8a5b05ee269455442f7957a0bdc535485d8aa628a242bc85710ba108420e8de490bb3c542138de890af37ac79384231e2d21565778cf8841b0bcc10647159c960d3a31ac6310c6a1c5215bc90909922412008c011056d1d4e00887528ddf0044377430780220c1a177c01105dd21460088b4884eb004413a484b80222b02421c011112520ce0088854904f0044421481d8022303a40cc01116e1204e0088b589023004481347f7802237823f9c0111fb11fb60088c0a8fd300444ed47e580222e3a089c01102251f860088b228fbb00447ca47d380222e823bdc01118c11da60088c108eab0044562453b802214ea322c0111101033e00880ce890b0044242402f802200ba31ece1b1c4212fc6fb45c18f061dea259ca2d093512862838513163504f628a813c83bf154c32281de893f07bc2a982871b26336a1a9c5f517b10aee0288768841b17d4052826a827b144c4804119965e132459440c991320c8205fc23d014a02fc1a48353151502fe00882ed170e00bc16e8cf480d30abc0ec4067842a127a032cf1f1d7e162c79a4011995a070c00840638bf61832010c2ed1a4900762dd80c880230aec0348063003a0b2c42b84a10042019400887f30fd21fb42ef813d023101964098856803f04244574011803e004415d801d0042080c25082cb017e019c03182830bbe08ca010c7f700ca008431e884b2182316a032c2bb003a0b2c45b40218576007416588b7004216cc250884b00ca430432a864110fd032631f87d280cb212c03290c11855019642b80210b66128415d801d05961fcc3f6863f0caa1e8c3aa87e111360194034806309c61f9424e80c909660d6428983ef090e1f72064c1b90419019626487e48043008442b87e100d2018c65684e307e60dc4064402180ca008415d801d0596215c43689ed0b81008642b84a100c60084008801f03fa20442b987751027138c65648118be6007403282bb0596215c436857906e21706289885c80cb00740338065103a0bd416282850c66170440981e505361c1c3d68c2b1021204e0338063046640d45d14811894202fc033806310ce21fc32084c90cae1e8c7e6829b0506079411945c1803a019c032881d05ea0b1414284a11032204440985c1093a032c2c6481d9096128440e88191f8e30aa40ec84b063a1c9c7e6884b003a02fc03380630b9e0a0c6c68eb3104e087c14d44a190ae007432784a10bb2328a250c2bb003a20cc165884b0942227c3f485cf1c3e190443d44a18fee0aec00e88330596212c250881d03de0c74393884f8ee23f3451289708943019c03180bf0506007c00882030fee08cc2d9884b0fee20cc2e484a1102520ce3fb8067003a193c034806505ea40fc31985b10bf23b5c2d982bb0596213c40e88331025213e00e806900ca0bd400f801110ae3b5c2ec8203017e0a0c65684e3114607bc7478e391d2a12f444248338c822b1a413c06700ca0a143098ca8803b007442b47d38bf62b1a00ec01d10e1031e0638e548f930bcc05285f504d9137617985f31a39032628987dc803b00740dc8cac80b312fc722401d904e20cc06480bf0f92214427381c70a72004400e8115017e0a0c02c884b00ce1374700820b199a1f4a26ec84f00ce0194031820d041638ec6b78eb101de00d426e875b0d921b4c358811b10a702c4038484f8022007408a806900ce0194429884f0419214e03480651c1e37d425e8e0a90a30aec0a38883017e01a403380650fe60a0c427c20b1c763abc25e8eb08f9320cc427884b019202fc0e383870f92336440c484f859e0aea413cbf9057732b415d84e300ca218215dc06500ce209c15d82f5109621bc429805910a2213c598482790de214c02c884b104e213c8608f7090c306e45f8484f909e13542678860909f2144264884e90df019c032886f110e3bf471b887490df02fc14180c900ce019418b886f1065225e2e18643158d223e0638e529113154c2da856a90bf0dc45c940ab820602aa374c4890dd218322b0c56103a215ea3fec4210e451fe6023807c8fdf24ec4a347e782da41fa3e3c5e91dc91bbe0458c768a971bbc2e1854a8ddf151c2a585c712e91a660d5826c8c8f0df41bc85f11a150ade15b83070fdd168e03d8c36823f064425f811f0ff1167e3fe811a8823106c2094219867a08621b3c4bd09723c02063c0c7097e12e47a040c79e8612f47a3407b9852031c03d421980c2116482540c783a2031c10c4331895e010c1b340c78092031a183c66f0c6e0bbe25284a3005d01ee03d81d10092080c2ae8ffe818f0744807407b83a208640e883e7060e0dc403d80d9009207f412a85a3018e06640db888e818f018c1f380c70036)) (q (ReplayFast.packedGroup 6 0x340c00e887683e30a8c2e680cb027a19643d18fcd04620e1405d81f1045e1434169422f93fa424c52641f1819617341518231027a0e1405d836b09d605bc32c87a30e363f340f8850d13fe26ec0f5895283e326e452e89fd149a0b640f88289213608bc16a80f105f50e1611886590f5a1c243d486a510aa0dc445d886f08f60c8452f42d393fe424c52942a3819604f4151849b0946224c1c282d305c1126e15180cb027a128c1c2855505a617da17dc10d05f6126a151c5cd019604f432882a30946224c2e48958854719643d187830ee208c425185550bee0a8c63645cd81961732329c8d902122782065c6530196190c09e858d050e33fc50089348ca7190c09e8b150196194c0dc8b088ca7032c2868af8849b14541264559850e21b2260ca310a26288a146cbf314e209b2065c0cb0c8604f458a424d8a0e23ea065c0cb027a190c32a87a31f9a23fc28a8a09147a2032065c1b9019506d62f88d092055032e4248643027a194432987a31f9a093414684e909822bcc06589c714163d7c3fb40cb95fa190c3298ae30a262bac3d087590f521bf432882f3014a032c583855d18fa15640c281b517ca01f45b94559820e323c50544c1851a1434424813d0c86194c3d486a515c204f4639449b8f6a1b32146c24d027a190c42486530f420a345798afd093a144c5758d03160e15646c98a0a851b093409e86431092194c3d486fd15d214346818af709122582126c24d027a190c42486530f461e0c3b88af315fa2c14289849d0aaa31b462f8aeb051a0d640f28aaf09aa126a126c84915d204f447686430ca61e8c3c18fcd049a1434260488183de2a4a43dc9530a1a254243acf5f11b921c62ba8cf88fef258c28689608fe33f943e4458f92720b8c0f689ac85a7143416944c195ea271459d8a08870b27f453e903b1371032e24e864301950936126855516d60a8e0f2835909a9032e2ac80cb070a163c15184c08603035418047d38fb61f4a033c56500cd1f6e2af887a808f3fb400a816b0cee19c43378045008e1aa23bec03713190cb6342832c88b311643f84767831a1d9a282c5d70a091b962f888bc8bdb087c3ed44d5841a1df471244cf8be215ea08cc119099e13545b645c59f3e2eba2b1c9190a162d92251ca7d0a1a2a521b5ca790a1a17b2055c6750c6e27ac05542d9950227f44dc82d9149904f609e888086af21d44cb42938ac60e4c1b584a306ad04f62e7813d0526171468187f68b8b1b94149c1b9052516ee12c8be2852717142e789030b9e16ec14945c5827a171468188c08b8b173c2e1887113050f962e283e50a2e142c5a2489393fe134c4fe426391d6098c48043e58b8a224c1f248c18b9e230247bc15f005d23be48284d31b9123b6582850d15e9090e1218d1691d7098c48f4899926614545c04877952e134c53f486794ee144c542482d96be144c5bf45cd8b9a21da32bca990a1a2a022e6c50f0a1a29b2288cb0b0a1a2bea250c4a11246144c48b44a18a2a145c5a742b79a86145428988f6846323bc53d851111d904f609e8230852b0ff411780931bb104f648d855d027a16cc4a185cd206a079400885cf129e226469f413d827a17342e7896c827b04f42e7865112ed04f64a1891b10ce173409e85b30a26251c3218d3f105a195c0f281070f5a3ea468587090d0217c414a84a115be058c81e8ab6827b194400885b3056e04f446fc51511bd04f628a813d11d617c46028d3e90cf219c49681bf151d251e0088a90925b219c26a8651056d219e496891b0aba18ec2d985cd10ce25bc4a385770a0e286433784850a1a286a4a3cb93128d25be0f280111a7e2a42433c01103ca250c69f8866928f144c50a492d923616cc68585f10b9a04f40df8b1c92531454286892c91df1454477491b8ca2152a488c5130a12277245bc2f3104521ee1b78b928fef22dc4c0850f12f11a2607f82be8afb0b1c15e45618246044443d44858d123dda177c2ef09f500462e7857d1236004444089110fee15dc2d9856109c60fdc00d81b109091fde00d891b1102206c48885b30c9e243400884e3036224a43b187f707e924a60e0801b072a033a48dc011037217343a34911910216cc68585f1002206e4460c8c112f2145c46148c18a2a144c460401180221b92481c5bb13091b962e785bb133214344c2457d8b76269a118c5cd0dc900464408011046216cc24bc64f1942157424b423180362204008823106e60db43f08d030aba193c31d8215060e2d1a118c011110208c42b0c5b30aba15f432785a30997328424bc6050b5108c600882310b660fc4440801b072a340c3f4891080f701ec2be40118ca213a42658497110216cc2ae90350be615e4327856106de0d140088ca105e6168c23881b70d16208a2b0c65109d2132c44085b30aba125c2f98579206a07ec688864f0c76006c7c5802f06f21f842d18307120611c416388190d163dec4944497892e22042f885cd1639125e44085b31a1615742bc80570c9e07f47ea8560846322042ae85b31236125c2f989471a0608c424a8be90ec5251e2d9891b1a01125e2d988811236125c681893b81d2125248dc45f08c61d8a24bc5b3091e17c4685855d1726015c0fe806717d2125a489c9890a2a23322b0c5611f1524361e885a3194124165bd84cd16d921264248afd09922bca481c1230582) (ReplayFast.packedGroup 6 0xac6968d1b182e058421e41018be615d46eb80fd03f6057c080416189de03020afc575182e19bc0cc819b032e003444a815f0362188c006834d0cde18bc0b082bf0196085c68185dd10a90586337814702861f0c1f7847482bf066433b8175067104062ba86770be609a422284ef046903f60db80a505e617cc07e8cf910920dbc08081850fe207ec0af8d231fca318a080c5f301fa33e41b7884902221c3a07ec1b90c1206dc20686a9081a06e43048d111286103434581a9036e029417985f30c7604440c280fd02be040c0b081011bbe0c546248531001a0dc42b983230c6e078432d82ac8d1710340dc80a505e607844388139030a18240db80a50be61fc461c8fd303f6058437241e1837218240db80a505e617cc09d81850fe207ec345815f13d207846314871881a21c40dc8609014a0bcc4a18111030a058407e8c4902960dc42744871836e06e4304840d0d531fc4345c0a505e615d40fd8cdd189110360dc81b7014a0bcc31d802b0fb60dbc2af840d1c4a21e422e84ef0d520c8c438868a911f36743998df08d5319c4354813b056121c60db85dd1a0221c43f8470f836e07ec3f8414d829a041c387909a829b0294179814d03091f9621583768e9718ec2bf86750c6d0d566818354818f031c447461b92fa28840f589d68a5713dc7f4430589d614b217dd02305f6290c74389b485f7268452189f2842f006407282b10cde19c429588cd042e0064072866f0c56188c015802d0e96107c30d8fbb0fca14a42d882fb082a0e9c182474b803203940604305874a0cec3a58470842f0064072802d042e19bc33883050a57420483d8be90a560032182c62b0c4613b43b585b1069a22ba072c67117e601f406180e51fba0c1247dc65111f624424c0c13d0c1d25ee3258f908ccf192c33349798aba175c3258fdb1f1525de2df820b16aa3d7a4b8c64f0aba1f6c5c983751f163fd4323471f83de092c3828fc30e3e3e3c30a8970899f133c488423983d6329411c8b4c92eb0ebc4b640e181c229ba0fdc1fb03f200ba4b7c0ef190d25b61c2807091c71f74173473586ce3bfa2c7c061010e11448274365884e0e8c35d873520920cf43bc83650b06238a171c58f05c628340f589c890370a4440d496393be366451548498112023c22047598eb215641dcc84917290dae1dc8a4b06d525862e8903292b717c464e47158e2a3ed2212c42509560da24acc449083a1cf23ffc7130a65021604287fe86f71b4c80084bf08ae0dec12b49539e0e0d9e1b38e47096e390a063cc4b018d096e12d827c905320a464b46fd802a1bf243bc64d10ed25466af8e75075e39ca4a7cde71a720ebc6f548558c0214b43ac8854928f3ae422b8ec0916302343db88b08ccf175c333407ba11a01ea484c517121108f611e81e29287344401781fb0fa524e633783528d131a2431b470d8e1a40947eb843c925b0dbc1ba87e09257267c2ef8e96925309f42a585e71d2d232e2e388ca924b266c286898691b7278c08488da91771f241ac89e919f1105e45d848e881f103c20b491f976214345c241df893a077a48dc52516a2110a1aec35d18cd243662c899c90cb33c44f748279fc628fa2c7c5670b1d20362ac80ca8143028464d4559836e15623f4d07b104e43c4432437d805a3312051c0a306f915662e1855905450aae143880d0556041c82041e38aca078a3efc7df0fd10a461f3890c817f023405f4275852209d23bec3c10ef9233601682168ab317244ad88cd0ab22622437c9d90a2627921aec36106ba2ca2178c2f110dd1a8e35186588c6b030c5f486349223246c25048c19222230248dc1b91f5d0bbe3f282ee923306e425041e38522078a48bc47716c1230646089d291a3082c5c045598c86156216ac2d50a2a2342482c5d91f51240e50f84771445240613b81528343068406748ff986242ba2a6c1910a9923b62f888ec9027204c18348d3811a022405e8bee91a3234c28988d091f70dbc0da45bb930e171c5be4489809e16ea1fec3fd091117062858b56891317ac2e0848891f3044c22048ed8afe05f61a5817c917b24a45eb42d985b2145445e48eb849a183246ac8d50a2a142c4ee48d591a6141c46a48c18a0e275245ec507125521b646088bd10d9236628385151249230679d8d9f07663cf245ec3bf074a368245dcd3d0885224e126850d1f8a1712126ccb7170508c6126823090ef1a14334486f8cde1a0a436cda507523d0242aca731e6d212685b8b9e8fef17ec5db47c798ae13f23accbb1174e146c5cd43058cde19d4006902d0609124e7268f0f054a3af21e1c46109250ee63ac83b907920ef41e18da886d72cac60a8bc506d51ed60778f8317151d661dc8759077e0edc6df47599b5a0f147a846fd80560df21dcc6fd0eb20ee41dd8dc08eb336f41e08f688b131d646b8447588f611d22c2c5850b0e162479245859d72161476247a180320e6a3acceb9075e3af237ecf551e9e0f1c6d545cd9d62332474a44d19d9e1f1c777449b9dc63b841d48d80860b1114182447b966a314c59c4385806a00cc40b436b982a34d217dc455082a0e8c20c42d99246142c5ba42d591a6145c4e942d395ea132457f42a391ce1454518423191f2142c57841f191fe145457d40cb81962a9c065822f037207c2117ca850a2a23c20f8c2a30b9a032c32881f109a2))) (q (q (ReplayFast.packedGroup 6 0x49c07a4179809a3afc0038eb7074a053c050853908960cec06a818108fe35c43a8812920923e4c71e40f583f638f2003c1791d7a001c75c804d1d7e3f4c6b883b3009a05e475e8fd31ae2053c06f8dd3000e3ae402a8ebf17561aac369811501ea03dc71e8e65097a22420bcc0071d72013475f814f01ce0eac0d887510d5e05e475d82551ba62eac2144255886622d20d8c0071d72013475f83ab0896028429c81a51ae2035c23f81ad883624420d2c0a103860e220bcc04d1d7e0eac8248f73097a05d20b6c4671fd2323420d8dd301aa11fa003c04d1d7e0d140038d7107a204a471e82bf02da3af41568b2e82db001c6b883450d29001e00390131d79001e0038dd30142057c2108ebb011e11940738ead019e06cc856415f809a3afc1e28bab0d6a1b7c06980a10a7211fc2248ebb011e06947564007809a3afc0a780e71dbe22d406f843308363af475d844902da35c406b83c502be1d443a786af072e407403880771d06001c60b8255080626f424884d082db015407383d100f9057e0a780df1d7a039c45a804d1d7e028429c80d7078a05e209fcebd1d86117c2cc404d82be01340c2813f1d6e01541a287571be617c448d413f8142107c0c2815f027e35c40c084490501013607380a1029e320c6428edf116a17d40268ebd05860974756404d88e60284073814f116a3b7c0af804d02da138c292404d835a053c026815f068a0f3432f8fd70362191a0d6c14f0715057e07380a1029e04fc6b88539190a3ae40c281ad1d7a162422580d703023adc23a841b02be11fc2c187510d5e0ce45d5901d1ba63a0c76f843b0aea098468e85e288eb060475b80d7029e028429c80e7159237cc6e9834717563aec35a8421106106b62a480a0830b138c0504181829e028429c833b1cfe445439e414f829e06046e94179883610cc0c2847e829f04e40a78eb702de02840bc81ad037e39940ba818908ea150c2a48ec11d7e320436a900b1f9e13ac27985311d7511d66b880d300b6020475e84751d86128c0ab844b08923ae475d83cf0a49128e75e8d7101a61adc3558bff17563aec1d085250b11055e0c486d3012a1c74361815705fa0a8416883111d6911d60c48033078e10245d5841b08421aac75d80951f9e13ac62381d4829f053c0698429827235c20a7c0a1029e3afc09f816f1ae2265420fc5491d79105e22f8718829f05d420b84bd09723ae4760817908d600fc0b78e65031203cc20f841b012e1adc04a815909d6053a20fce6501e6062401f816f0852025c35b809502b213ac7c484f11d75105e050803f02de107c39f86bd082e025c75c841b08463aec7c484eb02f239940c48792883f3ec444881791cc9105e7c980271d7a10362a18ec088132eac069895c880b03d434d43ad9ae201d45d589bd066a305c6e9438983563ab208dd0010da60e24005811a873f0f3c761438b982e3ab219ccd710d5e2eac03b8dd3067226f219dc0e70836109c45a8dd28673292419a43238ff235c2164c461025906c607d80f9068a320c64281b084ff039c13f8eac857f12e44128ec0855b039c1db83c51d6e35c402a807c851b1f9c21f42818a4a3aea138ce7f083a0cfc65786ac84d7118424a425f876608d2121c3b3097a08d63cb8baa83f712f459741d7990632140eb81e1949e3ab20ebc0510876097c756415584e205520eac60b1d8906c62c8839a835304cc71e41a5889e113476287ed1d81067e21386d8830b112475d40e781ce3ab20bac1271c7905ae3578baa82c304dc71e415f8896035c23f875120921abc1c540a1814222f412380bb01421714486882704722b4c2868ac2829b0bb4147816300423ee417a822d1edd041665287c10e09028645e81b7014103060c2822d1a3d0286050891f0a22028443280c111de0a02080c2430f09030645e813d16b603f43c2813d0b8e2492050c0a110c902fe3318efe81432d2c3378639117a0bcc7d780fd105e02840b18bc7020a193414787f11f720df446b8941017e2142050c8bd16963ebc41780a50fe203f446b837d029a00bc02b80c10bea02840748417074211cc02481e50202057c4498ab90596128c43d85c71f5a14420afc8bd02de057c165888e829b22f47d780fd105e1fc41be81e50202074c0eb81d103aa318c83490ad062a03045928893029a057e251887b0592195a0a6c64d12e5040645e8faf0fe222f441782a1020a04040f28ad30a2221a4413410581fa0bcc0b187f110520df44a087dc8203143415088bd05f2209c288814d158503ae2b6856b03ca22ea060c7e90f924014631409f83e6335204dc3c50f1100f631580fd0be600f43ed90350af20dc404d8c1717e6030204dc67701360b34803409b8cde18ac311833b115e0fe47dd842b1a3614a422a8469075a169c3b584ec807b17cc04d803d04a215d412a8161088900f6338809b18ba03f433b866f0c5e18ac311862d083617cc123874b06e20dbc146839f080a101c02f809f04da0fb420f803d0856341c0cf845509da0634480409f84a6030204dc62b18fa19dc33780fd0be6027c1358be7034a218c04d409f8cee17cc2ba8dd70202027c1348a8b088a117407580ce813f03f460b809f0dd640bc006409f820215d42f9843d013e03f460b8dd702d618bc31680cf081207ec060812f02720412080c5f30aea03f433780cd0202) (ReplayFast.packedGroup 6 0x10bc488414f81ce210a09fc543092904e60978d70824f023c07381271d82119c0d041278102374c0bd81270102374c1fc813f1d7a03ec0228ebf0a7a14640038e0301b210cc75b84af123a153c342812f1242230c71e85cf04ba3ab476186c11d71049e09f8ebd1d7e0fe407d80071c0614f4226812f1c7a12e4285854c81f735c406b80fa81033afc04780071c0602046b880d302723ae41d98bab03c239940b886cf024e002c0a78eb683c302041fc81e11d8213dc7c2825482730fe404081e11d8235c400381391cca1acc005816f0656052a09cc34d000e380c0b886cb03f50206040834d0d2a020423280071c06002c0b881391cc902060408eb702be0952040ceb91d7e02040978e3d000e380c12e8255016f1a3c76040819d7e0e8412a815f07d63adc76181b11d720cf40038e03095e018401d808101ce03bc25e825d1d82066c1308c95071a02dc2c28b8b0f6a003c3a986d50dba0a2c75286c50dc2073419885b709b50986257803b0e761cfc36286c906c6143c26c425d9f3a3ecc0134255800e380c0bb800a83c335c406980fb9d7e3aec04780071c0635c401a80e701f63af41e280710d561ac436986c91f3a38f41ff853d1d76001c70184651d7212dc25684d8832735c475f8ebd078a001c701803500e21aac3698f9d1c7a065c3b2853d089a064c75c84b70a41064e07c839e81f73afc6b880e708ba03ec24a80071c0600d40738c83190a106c217842b085a374c75b83bf081205bc0b88e6503c2308207dc4731d7e001c7018d71006a14e407d841b090e10ac75b83bf095e01c435686b103861b143648ae106d2137c2e18fac81f73afc0038e031ae200d407d806f0d56400436987651f3a38f40c98eb7004e350475c41938a723afc6b8853109d6146404780071c0600d407383df06523b0c1e58eb9128e12dc22c85231d8a064c41c8eb481f735c4073825507be0ca44de83350796122475c8dd3027e03ec73242558a723afc0038e03006a3adc1df84af00e21aac35890010d92009c26f8eb9069a1e9c2e78ec280971e5c038400b800e380c025800b01de06c60978e3c821b039c537404b809635c40038e03001603bc71e8ebd0e660f14026c1331d7d002e75e804d1d7e04340b0800b1ae21ccc025c24704fd002e00580e70f963af4086800b068e06c420d804b06f20f9c761860b1d8a3ab43ec81af035506c675e8eb90896013475f810d02c203540038e030076039c04b86bf0dbe11fc29e816d90863b020b0c3ab0d963ae2086c04d1d7e002c75e80d5000e380c01d80e71d76108404b86bb0da204340b08d7102da0e8414b416d8016001c701803b1d7a3afc75d842102c235c406a80970d7e1b7c22480e708fe131455f87cb1d7105861e28408809b002c75e80d5000e380c01d81451ae2058475d842117fe102435d83a10b120f1c35786d1068a2994761806f02163b04026879d07363ed42748e831d5a175c0f7823b20d20ee449c837682c305146b8800b1d7a03540038e03007602440c68eb90b1225d420486ab0da611e40b08ec104ae06a20b0c00701aa02440c68eb912ea1ad436f844b068e023c2a0816d07f606c2005cebd000e380c01d8eb7132a1ec46b886bb0da2002c1db8ebf02c212c4086400b9d7a3adc4ca8d71000e380c005819f828a3afa0b0c0071c0603bc0b0400b8f621aec36880d5095e1e54005819e83f7023c0038e0300762eac204841b1f1214ac0d8c4eb024e39920c6c3cd0a490606215874c824f001c701817101e21aac04a812702b105e60038e031cca05c46b880d301ce3adc4ca86cf1d7a3afc22e81758a921252093c18d03163b0475a8467024d057e1a3804b07c230920a7c4eb0a6104fe22e813981ce1bba093c7691d5903ee0038e030a7205c407d85491d7d03ee0038e0301e2115c25b876709d614c475b80f7804e289c3ca404d81ce01343e5804d01ee039c6418c851d5a03ec4888845123503ee5fa8a5081ef3af46b880d7000e380c01a83a1079e0f340388ec30d561b4c07b80f98036039c30582671d8903de75f80071c06066c7608f9d032e38f2026c04d1d6e14e475e85411d82113407b81451ae103de73f80f50d6a3aec36f873d0836350207ace7f222a2562026c007009a052c0dc80f51d6e3af475f83b7000e380c25785251d7610741468b1881eb3adc75e8ebf076e001c70184af008614e41ed8ec30cda04f426f875d0d8a16ec2b38424809b04bc75b8ebd0a72039c6b88e7f0d6a1b7c4ac8ebb011e11941ff400782ea03d475c80071d6e013475f814f0142320c6428127005603e407d80f71cca04fc09c8d710072057c75e8179075a1aac3698c81081905e622f83d50b31057e09c8d71024e03d475c80071d6e320c6428181089e0d44762413f81f603e401580f51d72001c75b804d1d7e320c64283a1076e0ef409f4127800e3adc0268ebf01ce049c1d083bf0645049e0038eb7029e02840938ec10a863af419d81391ae2057c3c68dd2824f049c732804d1d7e32047d886b10852053c5d5869b1ba5049e0038eb7024e3b0409c8d7102f23af4226818082f303d475c80e708be1bba093c08b01ea3ae4073846b034103d60a780f51ba6049c2028e3c824f2444050804d1d7e001c75b83a5070612f4597848702720fba07ac911009a3afc0038eb7074a02840bc8ebd090e)) (q (ReplayFast.packedGroup 6 0x1c2c38b835305562a0a041ceb9001e3afc000800b008a04bc6b883b301023aec0038e03006a035c03886ab200240442c186ad0d721c4c2288043099a12dc760813f1d6e039c0cb81c702463f2c0418dd301b6106c5e084eb10a9020e00081971d72020475d80071c060c042108e65202a2f02022ceb9001e3afc25b8ec1001600040408ebb08a214e42a18ebd075604e4021c0811d76001c701803501ae03d40388eb70d6a1b7c23f841b0842036c6e9400f82660002005c0010266003c6b8816f1d723afc25b8ec1001606e400081971d72010c2ce8dd31d7a014409f8eb680173ae475f84b71d82003c6b881b91d723afc1d98001032e002c00080ff000e380c01a816f032e020475d8eb90682018404380431ba602240bd859d1cca3af407880d7027e01c475b86ab06921a340e4802e801705bc164852d00161f1c0bd8dd2808700040cb859d0015003e09780019d7238f40078001097a067a000c00f000238f40408ebb1d7201147b980431d82001c70181451d7e09741d8810d1d6d010e75c80811d760d042288e3d000201141c88ad11d72020475d834108a238f400080450722010c36a839708062f0436d80d11ee60e8400780e71d8a31442fe817f1d06020c2788e64810701840408ebb010e001c70180ef0682010434881c903360e5c5e084eb01ce020c75a818f015a02740e387730a823af41d58ebe813b001c70180411fe21ae40b7817b0216374c0f4809c815b0c6c18182d1036e05a2041c2dd0489010e0408ebb1d7238f400080451ee60e841a08451001e001c70180ef00c2021c0738a3904ae224482182a11d82399475a817f1d06010402184030e921a4c0e68acf1d49010e073808b0c8a02040214045800e380c07780811d760d0422880e70e761cfc1cb8fb1080628e412b889120860a847608e651d6a022c3228043959e3142007ce3d1d72020475d80071c0635c401a8043001e03647b9400f8086001c7018d71006a000471e80ef01023aec75c834108a2018404383a10b120ecc1da8ebf1d861fd4762868f1d82064412b800f0daa1b740e48397219e100c1c88c510bfa02b40698ead0106374a021c0431ae2000471e8eb9097e12f47608ebf008a0e843478588808b15040cd80071c0600d40408ebb1d720d0422880451d7a035c03886ab20021c4c8088bc10236100a022ceb901023aec7c2804509d610dc5e08dd302d61d22021c0071c0635c471e80ef01023aec75c84511d6e315407b80431d8212f40cd8ebf0a8204fc0abc59d1d7904fe0cd80811d76114473f80d70d562a8c38987eb0a66046e2fd84eb210a3b12022c54101ce09aa000c0071c0638f407780811d763ae422880e70836000475e81571d6e108c6e9804518aa03dc7608461027d010e021885901b31cfc8678fb10d6a214c5c54045800e380c07780811d76114402280d9065e05140b78e651d7e06241d284bd0f2a046c36641579c7a000475e841b1d72039c0ab8dd302b235c41f083c31d8206440ac8d71028a3afc25e80071c06020475d8b8b0dba433c7b983b1021b0434761415981023aec0ac82431d7d055e71e80011d7a320c64281571d5905661ee8a5482af01443928e9e8003106c0038e0301de020475d8eb90682018404380e7084210746e98eb700a2036c616832f02de39940c4815701ae35c4756814504a6096475f8ea51d0612f400081cd001d055e0c480071c0603bc75c80811d76055c36a90292016163c0ac84f31d82066c3aa846f1d8a09cc75682531d49055e0c48473000e380c07780811d763ae42288061010e2e2c12b84bd1d823afc0cd81451ae2162401a807103ae055c3554127887221f45e7400988be002207dc0f11cc902a61cb83050a65023e00d80e70c16220c762408384a608fa040c08101ce03ec6e9808308ba10bc0ba408381523adc040808f01ce3af40938d7100b6035c73f86ab012a053c0af8eb908ca0d3429283d91d8604cc71e80cf10861bbc0c381991d8239946178eb5089a020c17e815d09d6346a0afc081035202040a780a91d6e049c6b88e7f0d561b4c073825702d9053e0038e0301de06a2093c145010103ee0548081028a03ec1d0852518a903ee00380810152380c07d8e6502e205146b88eb70086102420d817881f71fcc04081331c7a213476080071c0603bc0548eb701ce3af407d8eb908ca1bba07dc3a3089603de12b84bf0dba433c42c40a98102001c70180a91ba6063475c80f71d7a002c06a81711cca05146b8858912da1aac0998e3d06f6213476040f7810211741ee818081530d1c219805106fe02a40408bcd07c60f7475e8ec308d20752054c081179a0f8c0738433185a34444198051015232340a7886a810302046e980fb008a03dc0938eb708660f445e5412782c205bc07d81271cca053c76080071c0603c475f879502be1b320b0c0811ba603ec022814f1d823afc0038e0301ce02a421784331d7a3adc1db853d095e058426c84b9036105860038e030eb6057e3698f9d036103de0408dd301f601140a78ec11d7e001c70180e71d7212dc07b80a9083610bc2198ebd1d6e20843988f2081ef053c7608ebf1d7212dc4a380fb000e380c0938e6501e202046e9816f01ee3adc219815f1d7a058429e8b2f0ece0f9c2758ec3188e16142d581b9171903ee0a78ec10102374c1fc80fb1d7a) (ReplayFast.packedGroup 6 0x40ec74482cf054224a41d08e971256306402085711d1a300c2a287910eee0f3c1f38641089e1be47478d67128a0e3c06b82270e82433c13b8feb0d6a0012020d03b0082155c7ba856d0c821ddc37c8701128a089c0e7824a80833a2416782a11d2e012c30886410ada1ddc3b886f90f1e33ec307804100b5012e74482cf05423a5c32a8ac718021ea40258041054e016e115894480ab00540218035009a0b8402a81ff002a013413e89af1d2a13244d84055809a00d4021801503fe130c2fb8611180609f417089af09623a240a08dfc809b1c8401a404b8caa1e8c3b88e891d2e15c47ba82cf0aae0a840208d6702920f6c09a8e951d1e12f471c40418b06113c06b8aa31cfe3a3c355859b201a084c7404035802a010c0ff827d009601042ef85e70b06013416782a100aa04ec09881431bfa38e46b380350c8219543d6870906420b4a01ac0ef006a0e8451c8fb10d6201c405880b5183e167c1ea8e8e80ab0054021804b05c60c8439387290f4a1954309864100aa12b44b140559f9a0152026c1ff04fa3a2417183210e4e1ca47e687a50caa184c320804d020e015614e8a32809b07fc7448e09009a1fbc2698962809b06e419b8963021228ca020c27d00863bb416782a103fe3a5c171801506421ca4395813b0262050c3d286a51c2239246c68655008203bc320811d1f621ac4026806f01ae183a026c04304fa3bb40988e49059e00540ff8e9705c601342c182a10286363419087290f4a1954320813b1c2203bc08e86db1fd6084475982af1dea063c814805d0e561a944f381eb0192183c40a80d7106d01360ff8e9706421ca43d286550c7e27c47f08a408097005402186590f5a1c24025832105c5012e0ff827d1252061474a4043802a152c00882cf04fa170c2e7835703fe3a242718ee90a6e258a00ac04300290116465892e80872eec2e389aa802b09f40ff82fb125224ac0508bbb002a26d449e89cb0057213c66a401584fa3a2416782a10742160c00a8969142207cc01586f30f1e4034115860f0d56035c73f896b1bb9005600a809f129500562718e950a720a841d08583002a145426f87611fd628bc015c1f30e3e1bcc3dd8226802b027c2718e951d2e31ac634881f11ca28bc2838513095a12ac51b8a211bfa3a342a2829300aa04441e785f9107a00ba007c18b0fad002e40c8c888013006c044808d186a216c4044007931223445424001800200547604001801e3adc000800907963af40408ebb000e10846e9805108360cbc73281a51ae2035c00584f3032500560078eb7000200241e58ebd079e3b0c0cd80f8800f06946b880090742001c70180350002003c75b83cb1d7a035c03886b50dbe020475d8449079e3b0c0058ebf08fe14f4760819b011d003e0058ebf00120e840038e03034a35c401a800101023aec6418c85067e12bc1388ebd08be0f54761877d1d06003c3568bab00ea0eb46e989bd03063a7c24481dd17ed003e0038e0300163afc25781a51ae2020475d833f0002002401a83a104e23af41ea8ec30efa3a0c07386c51fe20d8c20d84231ba6351c0b7817b01f61e52005c0090742001c70181a51ae200d400080811d76021c07383d307b20f3475e8ec31d6e035c73f80f5083a006c19f8ced0d5615a43898e830a66182c27585c71d5a3b14415852f08da20747608eb50a3a0552004c0151d7a002c00480b68017005475e800f00163adc0d28d7101ce0efc8778ebe8013005475e8001001e3ed400c81a51ae2039c6418c8500122eac6e98ead024e3a7a004c0811d76114c0048001001e3ed4015800b1d6e0cfc3558713080225942758e65032a059c0dc847a8013005475e800101ce002200ac0811d76002c75b81a51ae20eec73f80f50d561ab429c8713015214cc6298ec0801f002c75b81a51ae200040408ebb08be11ac75e8ec1077639fc07a8b2f0d56146c3ff400b834a35c4000834520263ed475e844708d63b040058ebf078a14f402181b71fca3ab2005c001068a3ed47c38fd7029e04cc000846b1d82404c75e84470b0638f4007800b1d59003e0d28d7101ae3b140408ebb010e3a94628827318f61b5c22d400b800211ac7608e3d032206946b880d71d8a033402d80811d76021c0038e0300161aac35786d3012a20dc4b78eb505420c9c567831110823992005c00108d63b0471e8191034a35c406b80071c0600d402d896b115a3ad413c84770476037412381531ba50006000812f00023ae46b8800b07660132005c0071c0600d400a800f02de002c0408ebb1d720d0403080871906321411a8f731352374c8678ff102f61ad4732807501e21a440858ead03ce3a7c741804f0e49005600a8001025e162200acebd0002005406b8138802b020475d800b1d723dcc86786b50002001c701896b0271003e00580011d72020475d80071c06003c75e812f1ae2162401a80d70095003e005800101023aec75c8341000e380c0978d71026600d475f825f0766374c4d480df0d8a3adc0d68f20801700040cb8eb9001e3afc25b8ec1008a055c75c800f1d7e00040058045025e35c41d980071c0600d40738197038e12dc76084b50976020475d834108a201840438c85027e035c0218eb700e2133426286ab0d5a400435c8ff12022020c0928be5002a03b4732868d021e0c042ad828b1ba6185c3cd80db1b6e)))) (q (q (q (ReplayFast.packedGroup 6 0x4400d8d0300c2085403d83951a82169480f8067010e0ad41868bed019e06ec0e2812d1276227c42b8152810f2234895899280f717642ae807b0ec5019e12d8ee11d9e3b947778ddb084617a45b140618bb2125a02ec55d0bb200ec2bc86811ffa193c185805d0572132a02ec55d0bb200ec005864f1ffa0a3c160821503fa061444e403b8bb2193c0bd836d0012006c1b987e10c9e18ec2ae85d90076039c1838011030100ee1ca80090036193c31d855d079a002c14882b106da0dcc3f08bed00ba1f5415e8d4b0346033c007c1c10141002e004801b0bb2157431d864f120a3074407836d0cea206400583cd07a201743bd8215212d002e004801b120a0db431d855d101e1f842ec81830022340c32780e7060e0ba2004c5d91a06157431d864f19ce00ec03080e709ae002c0c18905183a203c81a836d0d0210c4004877b0fc2206408189eb0156129473c8e17015e103c0af8c7911b5002e2ec80610016003c2318120801f15742ec806109ae168c79180e700160fd400783f080c31814005c03b0bb21574327876300ce002c1e58ffd14ae3bb2005c5d91e5e0e4c2ae85a91a06350403083cd07a2002a030c5d91e52340c2ae8ffd0af23c6c2188679083a1edc3338b62801715742ec85a919ce18ec34e83f706e622c4005877b00bb03fc45f400f8bb2168c6cd83dd0aee3cbc0078f2908d20d52007c0d70896176403083a10b0640441a0873b0e7e41241cb86b91f6201741478275100e0ad40458edd1e22003c73b405d8bb2339c2ae863b0c9e2fb402e877b02fa02242758def08021ff404980d480bb0a8407680ff0206393c3508e76807700ec2fc810f0d4500ee2ae81690bb2340c1d085670c9e3ce42d487630b460e541c9803b1b363cbc227810f1e660f347fe8f1b0862104c01c87b70f563ca201dc3d3021e3cca011c64f00220c2413e80230bb23bb2011c55d0c9e008c2678ca1010e16a2011c0f90c9e0c2414786710aba18ec59b8bed0046244447d85f1036a062c01d8799027e404c29280dd01862b2c1998440807709f47718d8107660ebc74d402381f2193c184827d051e352c2ba80231dc63b8424d83a3074a13bc09b8f04804715d4184827d051e19c431d834f110a030c0bf88a88027193c184828f16ee166c2f3827d01f2025c2f3864f061200ec2c9828f0b6624442f881b500ba022c0468023017a004c17382970f720bd415c80c50986052a062c6590f5a1c2406280c880bb179c01d8911036a0dd42c988fb0ce20a3c3278b770c6e03e42cd8215005e040c34489eb01c20172064c31d04610176187891106ea193c184827d042a0a3c21880c91cf2028415d8113129e01740b688dc812f313404b403b8bce0624327830904fa27ec32783090b363b8c10485b3031a0bd44d5803b14220c747d28729075e1bd4114418d8bce32cc1478bed0c9e32c42ae86890b36085414785e7196210c441f830b0116123434082ed012e0b7c49b8e891a12036c28b83750c35062e3278635052d025e65980290b461f5424d403b84fa00ec0f582150b363a2410285a3093500ee13e8b170076160c2de85e51dd900ee000828f177e193c15e82f5007607ac4d5403b863a1c9c7e6872b0d4a1c0c150824b049e0a7c3dd817700761bb435c89ab0ba22584307847d012d03e607c8189943a273c3278309031606242eb8b428317193c18480d103d619c4147855d0c7616cc0c58579172619e43338ae5163e2424284814d1665062e327834b003616cc068827d03d63a2401487d51f1503e650f864f061203444e88ae703d603e47be418984fa3bb20c3c287040d060e33386791ff102fe05f8f028303340c174417b9fce02820bcc2d9037230ec5ce417589ca0282054c0a91b1505be1768d1c82db3b3c1248e8882d7055c65e416992b624420b3c64d16f105862dc8bdc8097041c025415f8b1a28844728a37140a0a544da415d823a1f3428a887282b3159c328800482af43441364155805e1f7481c41538b822452024c05700920fba0a7c36514b105160e88ca6828312fc72b413f879e2092072c1bf0141011e203804701c904e628a89328267070c050412f842e29a2093cb6d024b144c5a9410f821e04760dc80a0823723642b1410f8232043c32084c9014204f42508b830caa1e8c08d8b7f13121724151411b8f062c9c68183f90bd62262088c1c30195043e493851516d904366908d94821730fc2c640fb8022195201ac5bf006903e67e187a50536184c62d404180823fe207bc2eb10da2cba077c81b1839035606a8bfe810b017c04240e78aca21fa06fc34d08ca3fbc3a240dd8c7623b2055c6810155036e31d881281b3200c17740d1814206e43a340cd8cde085c69840418bae25e43ed80411fa900f6339803c81930bb463888f71cf103063fd80a0817708b402d40b7a0d222ca05ac1eb0dee3e3a058c5bf1dd902b670a86631c5502a66c086631b1902760f7822b109e1bca04ac4810c19023e5f58d1307523412043cfd51f0d020e27080a081030e1c050407596ba15ea037c55f0afd01764a7895102e2327a02dc8a31c25015639089a313ea07ac522404d8be219bc31d80fd017612140de80ca80970bcc05280c10419010e3638aa4808317cc6748ff90a0a015c87f40358bf61ba200ac3cf1fad001613e81ff009a015400a8043006a) (ReplayFast.packedGroup 6 0x3c31d8639090e10dc03d8cbb18d2089401b8abb0b6a0402067c00f122210ac65f40c98c0e32fa04bc097011d0316047863b0c72152c1e9808f0b6618ec30e86190c7242342d3899e8177179c667408f811e003c05d83e9199d02ee5bb80ae811f01140078c69011e003c65d80a7001e32c409d8c13093225fc2a184b71995029e0078cc6811f02bc31d863907aa179a045c00f00f632ec45c84b712fe304a03dc00f01a62fea022c0a7011e01ec17a808b013e18ec31c80bb059e06dc09e85bb0a2a011205dc6190c42056a047c0bb020e022c2d9808f013e003c31d867f0c7219f40e881ff1292226c0ec80110b76042402287df028e117c1f9407b813e003c03d901b196902f6007822317a101ee0078cb50116006c2d9861d0c3201ec42585a88177027c09d800f182501ee045863b00f502d62c1899e8117023c007808b07aa333a045c08b015f003c667408b811e0e8431d863907d2177c05781170b0618ec0ff8c41013e003c33f867d0276022c0e8889b03b20a8429d8503023e02d2045c11701d2003c30e86190c4219fc31c867d0c3e16c4231881d058a0b3c0e181af102214d41348503175213ec04580b59a561cdc61140af813e003c057812b186502be0078c13013e023c1f48131188a30f44bf85270a860282055c00f17a1023e0208b77011e18ec22f837d1f69029e02b800f0c7619fc33e81ff06fa2acc1bf843702ad027e0078cb0811f023c04f86e317bd027e1d383b517b5025e31d86390a95003e00780a103860a0a022c63b0c720112045c63b0c721d6203dc639133d018e2fd8bb880c31fdc5d9404180c62cfc045807b00c20104030864b1652022c5358b3d013e0344050807b00c2025c084890b01260c7c17b8ded15cd025e59e809f01a207bc2d78727012e0c84573409f942e047446f406380c6025e030868700f618e404b817905e2218204bc5071651018e57380d10b7e2d0439c8062812719c40b7408b8182018203dca1f01162cf42f8813300f62b7c2898afa80f71a0433a808b167a19e441189d100f607ac068407b80f61a0433a808b167a19e441189d10be22c845a081050a2e2af448581870a12058c0bc407b8d0219d40458b3d0cf2208c4e885f1164229ac06881eb00f6145c485814d0a1205e2045c08b13a204cc573809f0b8e0342045c5f51642144c594407b9682287c55e823913a101864308b43014206fc0658ae72182021a02dc917167d01362c58f1c804b07140d9811311f2210c5e140238bae192c19640138006032a004c51f059a1602001c9110c9e000c01182470126002413e85f1021e19c431d855d051e18dc009857f11f60dd402681e3004a12941838b2d10920364044853f17a5009614780870f5a1c2401284a702063ee447182ed05ea0322026c0030046091c327804d16ce08fa026c08d0026000c01182470012013404b80a0802700240018023048e25c400985f10ce218ec2ae864f051e18dc7ea8029189a15d4253804d014e0c1c0278443081613e47de86710c9e016c70982af0c69008e001806100f60024045802312e217c43278003021e19c431d855d051e18dc04387a30f063f3400880a10372235404b81e50aea33f414f86150ca6029c183804f088a110c245845d07f213e405d85ee814f19c43278017042a074c31a80a7088a110c22e84f900b5025e338863b0aba193c1478637094a17c42bf837501b6085431a8333123639c483d90f111f1008e03d864f0006024c04387ad0e12008c16a88c71181008e4e185131389004e32880130045024e163830880f7193c2ae807b00060c6431d828f01260c1c48880fd05b1024e0fc823c8007047448880090232022c04387a3012600242f8855d03ca15fc0018fcd06ea025c47d80aa807b00f410040ab8be215740f2857f125a0dd431d8ac31246142c32780870f461c6c7e6909b02e60b5c56e82f5045a078c01783071712346409190a115e1025e0f2863b011202f441d87e30f8a01f484d81eb02ee200405083ed18de234a001c5150f9e021c28a80970a0e000c3d68709064207c2001c5f10aba024c0f2857f06ea18ec008808b0512000c49680870f461c6c05780ab0235000e3378003007a235405a88c4815f17c42ae809303ca15fc49680a101160a241ba80090c76021c3d1871b040202ac46a89070ba62312055c64f060e08540f1822d0f660bd42be40978be2157404981e50afe0d64008851511e6127450386a68127022c04387a31f9a424c503829e8013025c049855d02d20024681808b015619c41478bed058e3f5401484a7015e3efc0b182b6815f022c2ae81690012340c04980ab058e0bb415b40ab810e1e8c7e681e5058e424c55685131555025e04b808a8127022c04980978142138c32785f301de091c04387a31f9a15740b481e5053e0a6c14290930bb20e84008810f012e022418c8bb51315025e327855d02d207e403d8d030c760c1c0dc83e48127043c18d85d9002209f405084e31e11022e05084c1011619bc2f8863b010e1eb438482a3090a0c84509408b80ce28c2043c0fb0c8228d407d8641010e004432c811901f618fc3208b971a06049a043cb950b92264203dcc7d1221019e283817880c30c64405405d82ba086201dc15d0d21002e0ae86928013002c2ae85d900763ff402e8c070af219e433386750012)) (q (ReplayFast.packedGroup 6 0xc45bf802301f72e0401a8b82806300a414385c7110207bc0188c1b008a1c443c78b810de2183c1c380c50ae10306060802881f3087400040ed83de0042059c08d100901ce3bf86e7201a1ad410780b300e5039e5cc8bbd03be2ee2072cb61041629da070c483121d037e06f80e11b4202547a040e1810e033c6d240df9e7a367c0648f3a81bb360404a8ee080c3280c523894d07fa288a014c11d0051003633184710c56175c2ed864b0832010422a87e5001a405c84685b08027004c03040db9a8a38b40538e2281b337ac73a81711c29035e749806f1acd03560378d9080273edc009401d9faa0072068c0d112ae171c54f40d18b7e16d44aa4071874201c2001c3a1000501061d58040819f0ea402040cb875e0102064c3b3008103161dd8040814f0ed40204095877e0102048c3b1008102362e5804081130f040204087874a010203dc3bd008101be1e2804080db0f2402040698ba20102033c4eb094d018e27f817880c314040bc403d89ea05e2014c0290a2a00f2025c967141e2c3455888c9162100863ba80208007000c2ea403d80062e12014c003126d00762f8836f00dd004e27e81788023018c030400597e6147c0b540038142044400289190be2000c1b8888b0122340c009813d017a021c3d187a90e061a9400e804b03d6093a001c919000a00442f8800318ea3e84239866f014e032c04387a90d4a2602001c06d0022004c002813d0ca2000c2f28029007a02340448c4d037e310c42d880a8053004c00289190be2194400185e50c661804008813d0052133c31580a704fa3c2c2b08067049900f6328813d000a004c0018087123217943ed87ad0e1217c4386860100221f4c01781d1037e09f47818eb31e16162c1908b12803b02542c64011800a004c48c80bd027a00443d180870caa190c11740118e063f3400e851513ca0044151401d9f9a1c0c09e88dd126a007444c8d0318120a8c03d8659169a38cc47890c111ea08b45f081f080272464002813d01fa00f406580870f521a94009889911d6145400e893480272464002803d0025012e4fc801d13ed00861b58040802307ac14f8177049d00160028011126100160728651000a0314008802100d205e2010c0cb010e1eb438487a30e363f340088b0f148a0c7402582f500422b52062c011105902f608e89128023004448840a38bea1104051843c8023047405e880d0022159c06282e11312145405c40c58b9202f64068011010e1e8c3b8858d18da0d6408581e50f0602f42aa84d5054502f60ac8559010e1e8c3b88011017a1c8462f40bd93f205642ac8011010e1e8c0f987710e42042a05dcb810416262205cc9b311cd02d61ad8040815f131c020408f811e080a025d093213607940254017802e037a055c0170e29029e00b8484814b005c259409f802e28ea04ec017150d026e00b8f7e80ff005c03f4097802e076a047c0171f55022e00b8682810b005c31b407b90ea239a03bc35d008101b609980ca80d3141c5bf405d92c20102022c5c7013900ae0f7802a80730d7c0204037802e28b2018c1ef109d00960f6822a802f027c0a1801680370edc0204017804a006c007863b0c7200c42c18037002e2f4464c8c7f16d2374480686ab00ee0e842a380ba802f00dc33e800f0cfe18ec012806903fe226c0e4801704d20df446b80310b06006c31c8cc317a2326463f8cb116d202f466785e7074200e465c876d0c0e1cbc65f80a515b604548678c130d6a25aa01cc583001e00e40228cbb08962a8a022c3a104de18ec0ff82470b06003c31c859519a6113c03886ab0df6403404290b50f760bfc1508cb5064a0b3a01bc01b001e18ec01b81ff03a6431c1238ab300ae330c5e88bfb1972109c1dd869e806f00c42c180250036003c31d861d0c3219fc31c867d00d2330c5e88c6918fe00dc0e5805d0b5a0114667824704da152c2a387d103ee0e4c35585c30ad240342dd898f1972083c02883cd01720dfc663841b098a026a02ec00f18d2009463f81cb17a200dc00d8b69198618e403480310b0618ec2d985e700ba0e8412385a10bda07dc35586ad2002403434b820f192607d48288897050e16544c38cbb156a1de43968649093a0d0c3b74069801e2f44634821f18fd017601885830c7618e42f383a10b66009400d800f17a231a463f8b690bda168417d86430d562b1c8068c92808b00c4012801b001e187430c85a90b5a08cc05786390c76152c007867d18d20bec48885c321e210f403d83cd198d00c6007863b0c7200c2012c00f0c7618e401280318bbe267c66740258116160c00d800f0cfe19f46678cc317a2166c2cb80d71976334c1d78031004a2fec022826503b232c403482b3196a30cc13c818f00ba01b40648cb8808b003c00d808b199e166c65d8cc3006231a431d8054804b003c6678cc300620ebc020863b0cfe18e433e809104da00144888849088a0f8c01280a08063003c31d8639008a1e7c0a281ff197200c45fd8247029d022e0078bd10036330c1e380410b66182c66985a507ea051c04f404580ae1e7a00dc00f17a20314047801b008a003c6638c69197208942b4807b8c7618e4301401b818a029c04780970796006c00780ab019e01ec05a853b0116332a05ac045011e003c31d8639197631a41128037016a2aea03dc0cf0156011404780970796) (ReplayFast.packedGroup 6 0x4e022806b00263ba40588ee3070203745f983d7003210fc02d80048163010404380c9000a3b847e98d80802701ac0228a47002602f401e802b176d01ae04780a0808b0114067821c808b02f405880bd0002082c06a806b01ea00f40678a03008a2a8207ac0bd0002082c77480a101d62a34057800681ab180405e8ee9151226f406a8d8101ba00f41ea83cf06fa0014770815108d611947758ee50a7a03d206ec10701ba117c3c040d580023bbc2c58ee2811300fc04440cb873a054401e83db06fa2b5c42340158216032c00a80d51e3d042e085801b00de363a085cf19018a365a065c0410196365a083c00500de360207cc10701f201bc0208da0820f368c79f80c91e89041628a80d882072e4402640f99b4a032c7a040cf81d6028205fc073014102a607c81030152033c05f4103810e02546c340f99b0a3bdc0648efa81ef01cc52583990a9d000e001813b000901de056803901a1012e03b8b7e805304cc025400d826600340144093812600a2011c023005102a60548028817f02fc01440f3865a00a205bc133016d03c609980f681df04cc83440ed8266257a075c8770051036e26e802881b304cc5ea40d3927e00a2068c1330f79030e09987be817304cc17140ad82660be2053c1330bfd025e5e48028812304cc4f4408f8cda00a2044c69d0051020e165802881031394014407b8cca00a203cc661005101ce342802880e3193401440618c9600a202fc13311d1015e09988fc80a704cc57d405182662bb2027c133062501360998a12809304cc58640438bae00a201fc5db005100f62ee80288077198c01440338cd600a2017c669005100b609989cc804f04cc530401382662c4a008c1331561002604080288007383409980270022004c12c881700120e140698071026600a400480030bba00441be85db0bfe38bc6148e050026094470381cf04b2205c83482470d561ab437d86b9046e1c8c2088e28802337fc05e80290266383400980090006176c2ee85b3002207bc5188a470aa6183c3c787710a2a229405c80eb1445004609980290012000c2ed85ff1c5e1774008402783563512009c13304fa3832001c029001202847f384e1070e193470681331c5a00240028003215a41a410e80d1062e1e2c7028e19026a0a946fc40098052002471680ad004e388c0648d45002629c47064027804e004a00cca6f01861e62009ce0d005204cc70e80091c5a02b404a8d45010e388c360801920d23ed2004c00500260024013ce0d026641a43cc40098b66001471180db01220022009ce1d011201ec6a28009829238aa001c133000600242ae81ab04fa41a406d87991ff9000e09980290012157432585830ace38b4002827d0be640d4077882b149235147038385000638141658fda8007088c0e780730005002601481330026002483480830f15004e09981aa801304cc00980090be609f2009c1331c5a351406d80891c3a41a43c0400b82662c02002c029000a004c2ee85db00163a7405e80271e6203b401480271e62001400985db148e17ec2c64027805204cc00280130bb617fc77340139e5e02f4099800b1d3a089477381ab1b29002e0148005157200a400280131e5e17741be88d700163384013819d17ca2b6432684e7005a3cb441a8305009200f4047402d805204cc00284e71e56004c79785dd06fa00b425b8f1d02a241a4773402d972e3b9c0148133000a004c79785dd06fa17fc61490691e6200040a8804c804f00a400280131e5e177401388cf000239341be84e71e5600bc79688351e3a12f4016402f8002393425c802d8c022e5c79880430416211a013c029000a338432684e7113a023c10181d1110d004e01480050b66229c099800b17ca233c0008ee70bfe42b479883170b0e124c552400b9dce00a409980051572139c00581670026233c000866b0c523cbc13e85ff04a242b479882e5062a161c3df8f0e802700a400284e70016059c7978ab91d3a02f411080f8801704cc0538133001602f40098001021a06ac77340138052002c00284e71572004c013867b0cd2193410e40138052002c74e80050bba139c55c86790bea19a430086270c9a3cc410d8011005a07bc00980610b19009e09988fe801700a400285dd18820df446b81ff009e055401781c903a63b6c0198133005200142ee8c4111ae0df4027802f03a2000402f81d31db607240ff8155048e139c7958e7507ce0f6c78b8f1d067a014401f800b00761bfc39d8743004e3c3c0d38f2c807f00fc6f582591dcd014607980f11c9a04a470a40338266091c0028e751b2a3b9c8568259062a37ac78780d300661d0c8328070809f00a400284e71e5639d403c8057009e014c6ca8f171bd6036470a80d30d9d00160148175005204cc04b864b12f619a433c867b00a22fcc00286990266029e13e8ee6800b00140ff40518052025c34e8f2b1b2a032478e859b0002025478b84911e6225ec2c1879d0eae3a740868051192637ac80686ab0f5d025e79580a70206025c6ca41038206038c7734103814e1e8403e40a79e3a3cac04880c91b2a021c7978f1714e23b9a04bc0951fae3c5a036c02900da03240538f090aea197404b85cc80db00a477f806d1e0615d432e809705b5035e09981ff00aa09f406b8101826607fc02a827d1d2903fe0508031931203045188029150a))) (q (q (ReplayFast.packedGroup 5 0x86001801f017a2eb401a8bae800302840798023000e188c00080bd00d2008401780338b7e2d82017c513006100061208007017a3344050807301e6008c3138625123217c43ed80211726025c03a80f7001a07f40008d8c80431f6c00989ed06e2340c31886250136008200fc0a1018206e4117401b806a2ee200cc0a1004600642898a74803302840118a7e802f15bc549400180da0002007cff7000100360a18000801701e4000400580760002001c001000a002c00a803f0286010c1bb8003001a3e346c2806f1df100360008003002a00ec01f8043000a0ddc0078efa8007000400a803b007e050c001800d018a0262006c0010006005401d800b1f1a3c12001c015008600fc002800b0036000c257804a800b000400a803f02860014316862f001a005c457400580020054021811d0032028407f803b001601e42a7803f02860184041804f003e17d40028467005e041407c401f8002010c01f803b01ad00660008015007e002c0a1804300f200ec01b80d68017000400a8043007600fc074800b082e0ddc247868f026200c400c80b500722d7a00cc0190249002e0008015007e01e4030800b08be007c01b8083005f013c09780aa803f000400a8c0d007e11cc0a18043007616cc01781ff003e3a5404a8d66805f000400a804303fe00fc606800b08be11cc2d9801f0f323a3200fcfad0171002e0008015007e1a3c01d85b30262007c606800b0e6a254c1b38058801711cc7d6800a803f0004017801500f200fc0a1800d086a022c021827b00761bf407483df06b204c4041868f0b6601841798037013a059414c8063009e019c0428551003e031c2838b6c803f03b406c8103015a007c068402f800204ec0988083002a00fc3478143008601e401d811d005e00dc02780df01e201dc06c8103015a042431e402f8002005401f8143007616cc60680a8803302bc7a581411ea50036000803f007611c40068415010e106200ac001028e018405f807a802700f442f40018002001e04080a0800b10f404e80a28003004c0028089017a0054019808f00e20874000801904162a3454e84c5000d00665d68b97154a131405d40158142001401e85b30026022405e80eb043a000400a820b14062a840f788ab095a001a009c0a1002616cc0474013800a3ccc01e8089017a02840758013002b2edc5528bbd1536291a009c013000a022405080eb043a029c79a80ef01960192002c00519c6004c0508073011e03ac0178061043a03bc12080a70bc20e7445b80651131001600980150122001200ac0a1011e0064009801b0082005407182cd00fa1e8478940138026006603080bf005d) (ReplayFast.packedGroup 4 0x27045b7886e804702f40058001048207ac4bb8a85002a009a00bc9f512ee2a82003c00b000e02f46a880c11509001e060800b002e042405e8007023a017c2418160802f002c42e80bc800f002c05e85530b7207bc00b849f041607bc2dc84a90b5e001a005c00b017900862f08000801700040058043148e030450180350b19002e522804d0002002c010803f136e0384523402181fe00e40058001000a16cc2b3810100aa26dc3c8806f0041002e0118001001600fc0268a4709062222011c00b06b228c41b08a2301422284151400b801600e4518400b8ace0a8c0608a31001602bc51a400b8002002c0028023013e01fc081804f19e5008e000800506ee240c06980b71df5008604680b311c2009200fc03d000100560028cd7053e12b42588e950ebe3bea009c51300a1000606080bd0002280c2c68035002a291a000c0010141001e3798226800303cc030801f017a03ec07980610002007c05e800700362eda003c0bd003e00040798061050e07bc2e38a9b01cd000600f80bd000e00042f9802100e603cc01180970c4618940f280db00622a4c38882a700263db409c401380d2004c2898032804302f40018021005e14342df8b80805f00040108d110182000c10d8007117a03f463280bd018200bc2628ecd0a1e0392017c50f16a5)) (q (ReplayFast.packedGroup 3 0x14c0038011007200fc00b80a50051005e000801500a6004401c803f000e145402b4011817e002c00a81ef000216cc0098053000e1e1c2b887770e0e000c01f8011014a33bc02b400380060082009c003004200040298007007e004a00ac00700060122007c0c1001e0332003c0230182001c4788007017a008c01a8934800f02fc00a80bd0182001c00f858305e6087400b820b008e208a00bc015000e03f40608866800f030405e800700362a8200ac0bd002e002c01280c1004600544bb805e802b009400581eb0482000400a80fe804b005c46e80238a2a03fa00bc0c1017e02f4003800b002e008c4df802d0552) (q (ReplayFast.packedGroup 2 0x140608003000e0062006c003001602f400280010086001c7af8b610e221a9402e40058006030405080010086001400385f10026090400e80f7002a024c061804f0019005600180010086001c44c400d800200147798ef1019200346c1401380060004021800701fa2262008c0bd017e00042d980150026) (ReplayFast.packedGroup 1 0x4004800700062edc05e8003001600ac0084003803e0006003800500060004021800f0142003406d8262801b004c00180010086001c00689f68027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29166 : (runProg 6 (evenMask 217) (s29166,get4 s29166 0) p29166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h56 h63 h64 h76 h80 h84 h87 h90 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s29166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4216 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z913 u84 84),(R (R Z5323 u90 90) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,Z6072,Z1893,Z1893⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z7096 u24 24),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4603 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5469 u106 106) u117 117),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2057,(R Z6408 u24 24),Z2057,Z2057⟩,⟨(R u126 Z3208 126),(R Z7490 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4991,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1574,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1574,Z1574⟩,⟨(R Z2346 u110 110),Z6616,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3524,(R Z7715 u24 24),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5150 u84 84) u106 106),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1764 u106 106),(R (R (R Z5782 u63 63) u106 106) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2612,(R (R Z6829 u24 24) u28 28),Z2612,Z2612⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,(R Z5371 u90 90),Z974,Z974⟩,⟨Z1928,Z6148,Z1928,Z1928⟩,⟨(R u121 Z2953 121),Z7149,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z291,Z4688,Z291,Z291⟩,⟨Z1341,(R (R Z5498 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u57 Z2095 57),Z6464,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3331,(R Z7529 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z519,(R Z5019 u106 106),Z519,Z519⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R Z5662 u63 63) u127 127),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2422 u63 63),Z6672,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3611,(R Z7751 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R Z5181 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R Z5828 u117 117),Z1818,Z1818⟩,⟨Z2656,Z6849,Z2656,Z2656⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4408 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5403 u90 90),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R Z1974 u110 110),Z6212,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3021 57),(R (R Z7238 u24 24) u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4910 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1391,(R (R Z5541 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2213,(R Z6512 u24 24),Z2213,Z2213⟩,⟨Z3382,(R Z7594 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5075 u84 84) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1672 1),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2487 80),Z6740,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3649,Z7778,Z3649,Z3649⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5234 u63 63) u127 127),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1834,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1834,Z1834⟩,⟨Z2675,Z6879,Z2675,Z2675⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4554 u106 106) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R (R Z5442 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u71 Z2012 71),Z6280,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3115,(R Z7309 u24 24),Z3115,Z3115⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4946 u90 90),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1496,(R Z5588 u106 106),Z1496,Z1496⟩,⟨Z2285,(R Z6552 u28 28),Z2285,Z2285⟩,⟨Z3443,(R (R Z7689 u24 24) u28 28),Z3443,Z3443⟩⟩,⟨⟨Z632,(R (R Z5117 u84 84) u106 106),Z632,Z632⟩,⟨Z1729,(R (R Z5746 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z6772,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3730,Z7830,Z3730,Z3730⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5273 u106 106) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,Z6004,Z1857,Z1857⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6988 u24 24),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R Z4150 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4248,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R Z5342 u90 90) u106 106),Z917,Z917⟩,⟨Z1898,Z6092,Z1898,Z1898⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z7118 u24 24) u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4632,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5474 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2069,Z6420,Z2069,Z2069⟩,⟨(R u126 Z3306 126),(R (R Z7512 u24 24) u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z459,Z5000,Z459,Z459⟩,⟨Z1580,(R Z5634 u117 117),Z1580,Z1580⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6632,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3534,(R Z7728 u24 24),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1787,Z1787⟩,⟨Z2623,(R Z6834 u24 24),Z2623,Z2623⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R Z5375 u90 90) u106 106),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u46 Z1942 46),Z6168,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2957 121),Z7158,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z295,Z4704,Z295,Z295⟩,⟨(R Z1363 u28 28),Z5509,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2145,Z6480,Z2145,Z2145⟩,⟨Z3341,Z7572,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z574 76),Z5029,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u80 Z1642 80),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2427 u63 63),Z6688,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3616,(R Z7757 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1822,Z5841,Z1822,Z1822⟩,⟨Z2661,Z6858,Z2661,Z2661⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4464,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z6224,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R Z7246 u24 24),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4916 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1427,Z5560,Z1427,Z1427⟩,⟨Z2245,(R Z6520 u24 24),Z2245,Z2245⟩,⟨Z3388,Z7599,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5082 u84 84) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1694 65),(R Z5712 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2498 80),Z6748,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3665,Z7798,Z3665,Z3665⟩⟩,⟨⟨Z811,Z5241,Z811,Z811⟩,⟨Z1838,Z5968,Z1838,Z1838⟩,⟨Z2681,Z6905,Z2681,Z2681⟩,Z4102⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4574 u106 106) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1126,Z5452,Z1126,Z1126⟩,⟨(R u71 Z2019 71),(R Z6358 u24 24),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3120,Z7325,Z3120,Z3120⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4953,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u126 Z1530 126),(R Z5598 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6568 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3495,(R (R Z7693 u24 24) u28 28),Z3495,Z3495⟩⟩,⟨⟨Z649,(R Z5125 u84 84),Z649,Z649⟩,⟨Z1738,(R (R Z5755 u106 106) u107 107),Z1738,Z1738⟩,⟨Z2576,(R Z6796 u28 28),Z2576,Z2576⟩,⟨Z3754,Z7844,Z3754,Z3754⟩⟩,⟨⟨Z869,(R (R (R Z5284 u63 63) u107 107) u127 127),Z869,Z869⟩,⟨Z1861,Z6020,Z1861,Z1861⟩,⟨Z2735,(R Z6995 u28 28),Z2735,Z2735⟩,(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4274 u90 90) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R Z5350 u90 90),Z941,Z941⟩,⟨Z1919,Z6124,Z1919,Z1919⟩,⟨(R u57 Z2939 57),(R Z7126 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z247,(R (R Z4648 u63 63) u127 127),Z247,Z247⟩,⟨(R u121 Z1276 121),Z5483,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2078,Z6436,Z2078,Z2078⟩,⟨Z3319,(R Z7516 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z467 76),Z5005,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1600 u87 87),(R Z5643 u117 117),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6644,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3568,(R Z7739 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1791,Z1791⟩,⟨Z2642,(R Z6841 u28 28),Z2642,Z2642⟩,Z3828⟩⟩,⟨⟨⟨Z35,Z4364,Z35,Z35⟩,⟨Z1038,(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),Z1038,Z1038⟩,⟨Z1956,Z6188,Z1956,Z1956⟩,⟨(R u121 Z2961 121),Z7175,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4716 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1373,Z5516,Z1373,Z1373⟩,⟨(R u46 Z2154 46),(R (R Z6494 u24 24) u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3355,(R Z7584 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5046 u63 63) u127 127),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u80 Z1649 80),(R Z5683 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6700,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3632,(R Z7762 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5199 u90 90) u107 107),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1826,(R (R Z5852 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2665,Z6864,Z2665,Z2665⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4478 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,Z5423,Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z6248,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z7258,Z3071,Z3071⟩⟩,⟨⟨Z334,Z4926,Z334,Z334⟩,⟨Z1447,(R Z5568 u117 117),Z1447,Z1447⟩,⟨Z2253,(R Z6528 u24 24),Z2253,Z2253⟩,⟨Z3415,(R Z7634 u24 24),Z3415,Z3415⟩⟩,⟨⟨Z609,(R (R Z5092 u84 84) u106 106),Z609,Z609⟩,⟨(R u65 Z1701 65),(R Z5717 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z6757,Z2507,Z2507⟩,⟨Z3691,Z7810,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5257 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,(R Z5986 u24 24),Z1848,Z1848⟩,⟨(R u56 Z2685 56),Z6959,(R u56 Z2685 56),(R u56 Z2685 56)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4586 u63 63) u106 106) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1143 7),Z5456,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2024,Z6372,Z2024,Z2024⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7346 u24 24),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4965 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1542 126),(R Z5609 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u46 Z2304 46),Z6584,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3505,(R Z7698 u24 24),Z3505,Z3505⟩⟩,⟨⟨Z657,(R Z5132 u84 84),Z657,Z657⟩,⟨Z1750,(R (R Z5764 u106 106) u117 117),Z1750,Z1750⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6808 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3776⟩,⟨⟨Z881,Z5298,Z881,Z881⟩,⟨Z1867,Z6036,Z1867,Z1867⟩,⟨(R u126 Z2815 126),(R Z7000 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4294 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5355 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1923 u117 117),Z6136,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2949 121),Z7140,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z270,Z4668,Z270,Z270⟩,⟨(R Z1282 u90 90),(R Z5490 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2082 u120 120),(R Z6450 u24 24),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3324,(R Z7523 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5012 u106 106) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5653 u106 106),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2401,Z6656,Z2401,Z2401⟩,⟨Z3589,(R Z7744 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5173 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1814,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1814,Z1814⟩,⟨Z2647,(R Z6845 u28 28),Z2647,Z2647⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4380,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1047,(R Z5397 u90 90),Z1047,Z1047⟩,⟨Z1966,Z6200,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7204 u24 24),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4732 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1384,Z5524,Z1384,Z1384⟩,⟨Z2196,(R Z6502 u24 24),Z2196,Z2196⟩,⟨Z3373,(R Z7590 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5060 u84 84),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1654,(R (R Z5692 u63 63) u127 127),Z1654,Z1654⟩,⟨Z2454,(R Z6721 u28 28),Z2454,Z2454⟩,⟨Z3642,(R Z7768 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5212 u106 106),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1830,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1830,Z1830⟩,⟨Z2670,Z6868,Z2670,Z2670⟩,Z3931⟩⟩,⟨⟨⟨Z88,Z4524,Z88,Z88⟩,⟨Z1114,(R (R Z5430 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6264,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7281,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4933 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5580 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2264 u12 12),(R Z6538 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3427,(R Z7641 u24 24),Z3427,Z3427⟩⟩,⟨⟨Z621,(R Z5100 u84 84),Z621,Z621⟩,⟨Z1712,(R (R Z5731 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z6761,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3716,Z7823,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5267 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1852,Z5996,Z1852,Z1852⟩,⟨Z2695,Z6976,Z2695,Z2695⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4596 u107 107),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1149 7),(R Z5465 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2044 56),Z6392,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3201 126),Z7367,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4981 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1555,(R (R Z5613 u106 106) u117 117),Z1555,Z1555⟩,⟨Z2339,Z6600,Z2339,Z2339⟩,⟨Z3515,(R Z7707 u24 24),Z3515,Z3515⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5138 u84 84) u106 106),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1760 u106 106),(R Z5772 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2607,Z6817,Z2607,Z2607⟩,Z3784⟩,⟨⟨Z897,(R (R (R Z5309 u63 63) u117 117) u127 127),Z897,Z897⟩,⟨Z1871,Z6056,Z1871,Z1871⟩,⟨Z2825,Z7048,Z2825,Z2825⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4220 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1894,Z6076,Z1894,Z1894⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z7097 u28 28),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5471 u106 106),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2058,(R Z6410 u28 28),Z2058,Z2058⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7491 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4992 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1577 u63 63),(R (R Z5631 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2347,Z6620,Z2347,Z2347⟩,⟨Z3528,(R Z7716 u24 24),Z3528,Z3528⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z5151 u84 84) u106 106),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1765,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),Z1765,Z1765⟩,⟨Z2613,(R Z6830 u24 24),Z2613,Z2613⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4316,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R (R (R Z5372 u63 63) u90 90) u127 127),Z980,Z980⟩,⟨Z1931,Z6158,Z1931,Z1931⟩,⟨(R u121 Z2954 121),Z7153,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z292,(R (R Z4690 u63 63) u127 127),Z292,Z292⟩,⟨Z1355,(R Z5499 u117 117),Z1355,Z1355⟩,⟨(R u121 Z2126 121),Z6468,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,(R Z7567 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1637,(R (R Z5663 u106 106) u107 107),Z1637,Z1637⟩,⟨Z2423,Z6676,Z2423,Z2423⟩,⟨Z3613,(R Z7752 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,(R (R Z5831 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2657,Z6851,Z2657,Z2657⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4416,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u117 117),(R Z5406 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1975 u110 110),Z6216,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3022 57),(R Z7241 u24 24),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4911 u84 84) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1392,Z1392⟩,⟨Z2242,(R Z6514 u24 24),Z2242,Z2242⟩,⟨Z3384,(R Z7595 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z5076 u84 84) u90 90),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u1 Z1675 1),(R (R Z5707 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u80 Z2489 80),Z6741,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3651,Z7779,Z3651,Z3651⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5236,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1835,Z5956,Z1835,Z1835⟩,⟨(R u56 Z2677 56),Z6882,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z4064⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4556 u106 106) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R Z5444 u106 106),Z1123,Z1123⟩,⟨(R u71 Z2013 71),Z6284,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3117,Z7320,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4948 u90 90) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1497,Z5591,Z1497,Z1497⟩,⟨(R u76 Z2286 76),(R Z6556 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3445,(R (R Z7690 u24 24) u28 28),Z3445,Z3445⟩⟩,⟨⟨Z635,(R Z5120 u84 84),Z635,Z635⟩,⟨Z1734,(R Z5748 u117 117),Z1734,Z1734⟩,⟨(R u121 Z2547 121),Z6778,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3732,Z7835,Z3732,Z3732⟩⟩,⟨⟨Z859,(R Z5275 u106 106),Z859,Z859⟩,⟨Z1858,Z6008,Z1858,Z1858⟩,⟨(R Z2716 u84 84),(R Z6990 u24 24),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R (R Z4152 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4252 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R Z5345 u90 90),Z926,Z926⟩,⟨Z1899,Z6100,Z1899,Z1899⟩,⟨(R u56 Z2884 56),(R Z7121 u24 24),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4636 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1244 57),(R Z5479 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2071,Z6424,Z2071,Z2071⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7513 u24 24),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5001 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1582,(R (R Z5637 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6636,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3563,(R Z7732 u24 24),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5158 u84 84) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,(R Z5796 u107 107),Z1788,Z1788⟩,⟨Z2632,(R Z6835 u24 24),Z2632,Z2632⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4340,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z5376 u90 90) u106 106),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z1951,Z6172,Z1951,Z1951⟩,⟨(R u121 Z2958 121),Z7163,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z296,(R (R Z4706 u63 63) u127 127),Z296,Z296⟩,⟨(R Z1365 u28 28),Z5510,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2147 46),Z6484,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3351,Z7575,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5035 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1643,(R Z5673 u107 107),Z1643,Z1643⟩,⟨Z2429,Z6690,Z2429,Z2429⟩,⟨Z3617,(R Z7759 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1823,(R (R Z5842 u63 63) u127 127),Z1823,Z1823⟩,⟨Z2662,Z6859,Z2662,Z2662⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4466 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5420,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z6232,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),(R Z7250 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4919 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u76 Z1430 76),Z5561,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2247,(R Z6522 u24 24),Z2247,Z2247⟩,⟨Z3390,Z7602,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5086 u84 84) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1695 65),(R (R Z5713 u106 106) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2499 80),(R Z6753 u24 24),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3668,Z7799,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z814 1),Z5245,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,Z5976,Z1845,Z1845⟩,⟨Z2682,Z6915,Z2682,Z2682⟩,Z4116⟩⟩,⟨⟨⟨Z141,(R (R Z4576 u106 106) u117 117),Z141,Z141⟩,⟨Z1127,(R (R Z5453 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u71 Z2021 71),(R Z6360 u24 24),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3121,Z7326,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z370 71),Z4954,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1535 126),Z5601,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,Z6572,Z2295,Z2295⟩,⟨Z3498,(R (R Z7694 u24 24) u28 28),Z3498,Z3498⟩⟩,⟨⟨Z650,(R (R (R Z5126 u63 63) u84 84) u127 127),Z650,Z650⟩,⟨Z1739,(R (R Z5759 u106 106) u107 107),Z1739,Z1739⟩,⟨(R (R Z2581 u54 54) u58 58),Z6799,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3756,Z7849,Z3756,Z3756⟩⟩,⟨⟨Z875,(R (R Z5291 u63 63) u127 127),Z875,Z875⟩,⟨Z1863,Z6022,Z1863,Z1863⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6996 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4278 u90 90) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R (R (R Z5351 u63 63) u90 90) u127 127),Z943,Z943⟩,⟨(R Z1920 u117 117),(R Z6126 u24 24),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2941 57),(R Z7130 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z267,Z4652,Z267,Z267⟩,⟨(R u121 Z1277 121),(R (R Z5487 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2079 u120 120),Z6440,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3321,(R Z7517 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z477 76),Z5007,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5646 u63 63) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6646,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3570,(R Z7741 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5168 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1794,(R Z5805 u107 107),Z1794,Z1794⟩,⟨Z2643,(R Z6842 u28 28),Z2643,Z2643⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4366 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1041,(R (R Z5384 u90 90) u107 107),Z1041,Z1041⟩,⟨Z1957,(R Z6190 u24 24),Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z7179,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1375,(R Z5517 u117 117),Z1375,Z1375⟩,⟨(R Z2160 u58 58),(R (R Z6496 u24 24) u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3357,(R Z7586 u24 24),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z5050 u63 63) u127 127),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1650,Z5685,Z1650,Z1650⟩,⟨(R Z2451 u127 127),Z6708,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3633,(R Z7764 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u80 Z794 80),(R Z5201 u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1827,(R Z5853 u117 117),Z1827,Z1827⟩,⟨Z2666,Z6865,Z2666,Z2666⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4506,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z5424,Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z6252 u24 24),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7261,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4927 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,(R (R Z5571 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2254,(R Z6530 u24 24),Z2254,Z2254⟩,⟨Z3422,(R Z7636 u24 24),Z3422,Z3422⟩⟩,⟨⟨Z615,(R Z5095 u84 84),Z615,Z615⟩,⟨(R u65 Z1703 65),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6758,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3696,Z7812,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z843 65),(R Z5258 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1849,(R Z5988 u24 24),Z1849,Z1849⟩,⟨Z2686,(R Z6961 u28 28),Z2686,Z2686⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4587 u63 63) u106 106) u127 127),Z164,Z164⟩,⟨(R u7 Z1145 7),Z5457,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,Z6376,Z2030,Z2030⟩,⟨(R u126 Z3195 126),(R Z7355 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4970 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1546 126),(R Z5610 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2310,Z6588,Z2310,Z2310⟩,⟨Z3509,(R Z7701 u24 24),Z3509,Z3509⟩⟩,⟨⟨(R u46 Z659 46),(R Z5133 u84 84),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1754,(R Z5766 u106 106),Z1754,Z1754⟩,⟨Z2596,Z6809,Z2596,Z2596⟩,Z3778⟩,⟨⟨Z882,Z5301,Z882,Z882⟩,⟨Z1868,Z6040,Z1868,Z1868⟩,⟨(R u126 Z2816 126),Z7032,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4300 u90 90) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R Z5356 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨(R u121 Z2950 121),Z7145,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z271,(R (R Z4670 u63 63) u127 127),Z271,Z271⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5492,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2083,(R Z6452 u24 24),Z2083,Z2083⟩,⟨Z3325,(R Z7524 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z515 u12 12),(R Z5013 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1606,Z5655,Z1606,Z1606⟩,⟨Z2402,Z6660,Z2402,Z2402⟩,⟨Z3591,(R Z7746 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5176 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1815 u107 107),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2649,(R Z6846 u28 28),Z2649,Z2649⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4384 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R (R Z5399 u90 90) u117 117),Z1049,Z1049⟩,⟨Z1969,Z6204,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7216 u24 24),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4904 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1388,Z5527,Z1388,Z1388⟩,⟨Z2197,(R Z6506 u24 24),Z2197,Z2197⟩,⟨Z3375,(R Z7591 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5066 u84 84),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1659,Z5696,Z1659,Z1659⟩,⟨(R u46 Z2456 46),Z6724,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3644,Z7769,Z3644,Z3644⟩⟩,⟨⟨(R u80 Z798 80),Z5215,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1831,(R (R Z5862 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u56 Z2671 56),Z6871,(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4536,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1115,Z5431,Z1115,Z1115⟩,⟨(R u7 Z1997 7),Z6268,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3103,Z7283,Z3103,Z3103⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4935,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1476,(R Z5582 u117 117),Z1476,Z1476⟩,⟨(R Z2266 u12 12),(R Z6542 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3428,(R Z7647 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z623,(R (R (R Z5101 u63 63) u84 84) u127 127),Z623,Z623⟩,⟨Z1723,Z5736,Z1723,Z1723⟩,⟨(R u57 Z2522 57),Z6765,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3725,Z7825,Z3725,Z3725⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5268 u106 106) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1854,Z5998,Z1854,Z1854⟩,⟨Z2700,(R (R Z6982 u24 24) u28 28),Z2700,Z2700⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4598 u107 107),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5466 u106 106),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u56 Z2047 56),Z6400,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3203 126),Z7381,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4983,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1556,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1556,Z1556⟩,⟨(R Z2342 u110 110),Z6602,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3517,(R Z7708 u24 24),Z3517,Z3517⟩⟩,⟨⟨(R u80 Z680 80),(R Z5141 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1761,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1761,Z1761⟩,⟨Z2608,Z6820,Z2608,Z2608⟩,Z3786⟩,⟨⟨Z909,(R (R Z5312 u63 63) u127 127),Z909,Z909⟩,⟨Z1876,(R Z6058 u24 24),Z1876,Z1876⟩,⟨(R u56 Z2826 56),Z7066,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4228,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R Z5338 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1895,Z6080,Z1895,Z1895⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z7102,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,(R (R (R Z5472 u63 63) u106 106) u127 127),Z1235,Z1235⟩,⟨Z2061,(R Z6412 u28 28),Z2061,Z2061⟩,⟨(R u126 Z3302 126),(R Z7501 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z436,(R Z4993 u107 107),Z436,Z436⟩,⟨(R Z1578 u63 63),Z5632,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6622,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3530,(R Z7723 u24 24),Z3530,Z3530⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5152 u84 84) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1773,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1773,Z1773⟩,⟨Z2619,(R Z6831 u24 24),Z2619,Z2619⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4319,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,(R (R (R Z5373 u90 90) u106 106) u107 107),Z986,Z986⟩,⟨(R u46 Z1935 46),Z6160,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2955 121),Z7154,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R (R Z4692 u63 63) u127 127),Z293,Z293⟩,⟨Z1358,(R (R Z5502 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u121 Z2128 121),Z6472,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,(R Z7568 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z545 u107 107),(R Z5021 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u80 Z1638 80),(R Z5665 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2425 u63 63),Z6680,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3614,(R Z7753 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z749 71),(R Z5185 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1820,Z1820⟩,⟨Z2658,Z6852,Z2658,Z2658⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4420 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R Z1976 u110 110),Z6218,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3032 57),(R Z7244 u24 24),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4913 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,(R (R Z5555 u107 107) u117 117),Z1393,Z1393⟩,⟨Z2243,(R Z6516 u24 24),Z2243,Z2243⟩,⟨Z3385,(R Z7596 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u65 Z1689 65),(R Z5709 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u80 Z2490 80),Z6743,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3661,Z7787,Z3661,Z3661⟩⟩,⟨⟨(R u80 Z804 80),(R Z5237 u106 106),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1836,Z5958,Z1836,Z1836⟩,⟨(R u56 Z2678 56),(R Z6890 u24 24),(R u56 Z2678 56),(R u56 Z2678 56)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4564 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R Z5445 u107 107),Z1124,Z1124⟩,⟨(R u71 Z2016 71),Z6288,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3118,(R Z7322 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z367 71),(R Z4950 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1498,Z5596,Z1498,Z1498⟩,⟨(R u76 Z2287 76),(R Z6560 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3447,(R (R Z7691 u24 24) u28 28),Z3447,Z3447⟩⟩,⟨⟨Z646,(R Z5121 u84 84),Z646,Z646⟩,⟨Z1735,(R (R Z5753 u106 106) u107 107),Z1735,Z1735⟩,⟨(R u121 Z2548 121),Z6794,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3750,Z7838,Z3750,Z3750⟩⟩,⟨⟨Z864,(R (R (R Z5276 u63 63) u106 106) u127 127),Z864,Z864⟩,⟨Z1859,Z6012,Z1859,Z1859⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6993 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4260 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z938,(R Z5346 u90 90),Z938,Z938⟩,⟨Z1902,Z6104,Z1902,Z1902⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R Z7123 u24 24),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4644,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2074,Z6428,Z2074,Z2074⟩,⟨Z3317,(R Z7514 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R Z462 u12 12),(R Z5002 u106 106),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1585,Z5638,Z1585,Z1585⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6638,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3564,(R Z7734 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5159 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1789,(R Z5797 u107 107),Z1789,Z1789⟩,⟨Z2635,(R Z6837 u24 24),Z2635,Z2635⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4344,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1023,Z1023⟩,⟨Z1953,Z6180,Z1953,Z1953⟩,⟨(R u121 Z2959 121),Z7165,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z297,(R (R Z4707 u63 63) u127 127),Z297,Z297⟩,⟨Z1369,(R Z5511 u106 106),Z1369,Z1369⟩,⟨(R u46 Z2149 46),Z6488,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3352,(R (R Z7578 u24 24) u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5041 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u80 Z1644 80),(R Z5678 u107 107),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6692,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3619,(R Z7760 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u80 Z788 80),(R Z5195 u90 90),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1824,(R (R Z5846 u63 63) u127 127),Z1824,Z1824⟩,⟨Z2663,Z6861,Z2663,Z2663⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4468 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5421 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z6240,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),(R Z7252 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1439 76),(R Z5562 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2248,(R Z6524 u24 24),Z2248,Z2248⟩,⟨Z3412,Z7628,Z3412,Z3412⟩⟩,⟨⟨Z599,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z5715 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u80 Z2500 80),(R Z6754 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3689,Z7801,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5246 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1846,Z5980,Z1846,Z1846⟩,⟨(R u56 Z2683 56),Z6919,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨Z160,(R Z4582 u106 106),Z160,Z160⟩,⟨Z1128,(R Z5454 u106 106),Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R Z6364 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3123,Z7329,Z3123,Z3123⟩⟩,⟨⟨Z387,(R Z4956 u106 106),Z387,Z387⟩,⟨(R u126 Z1536 126),Z5603,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u46 Z2297 46),Z6576,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3500,(R (R Z7695 u24 24) u28 28),Z3500,Z3500⟩⟩,⟨⟨Z651,(R (R Z5128 u84 84) u106 106),Z651,Z651⟩,⟨Z1741,(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),Z1741,Z1741⟩,⟨(R (R Z2582 u54 54) u58 58),Z6806,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3757⟩,⟨⟨Z877,Z5292,Z877,Z877⟩,⟨Z1865,Z6024,Z1865,Z1865⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6997 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4291 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R Z5352 u90 90),Z958,Z958⟩,⟨(R Z1921 u117 117),(R Z6128 u24 24),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2946 57),(R Z7132 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z268,Z4656,Z268,Z268⟩,⟨(R u121 Z1279 121),Z5488,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2080 u120 120),Z6444,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3322,(R Z7518 u24 24),Z3322,Z3322⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z5010,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6648,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3572,(R Z7742 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1797,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1797,Z1797⟩,⟨Z2645,(R Z6843 u28 28),Z2645,Z2645⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4367 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1044,Z1044⟩,⟨Z1962,(R Z6192 u24 24),Z1962,Z1962⟩,⟨(R u121 Z2963 121),Z7185,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1378,(R (R Z5520 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2191,(R Z6498 u24 24),Z2191,Z2191⟩,⟨Z3359,(R Z7588 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u80 Z1651 80),(R (R Z5686 u63 63) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6712,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3635,(R Z7765 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5206 u90 90),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1828,Z5855,Z1828,Z1828⟩,⟨(R u56 Z2667 56),Z6866,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4508,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z5426,Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R Z6256 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7262,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4929,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5576 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2256,(R Z6532 u24 24),Z2256,Z2256⟩,⟨Z3424,(R Z7637 u24 24),Z3424,Z3424⟩⟩,⟨⟨Z618,(R Z5096 u84 84),Z618,Z618⟩,⟨(R u65 Z1704 65),Z5725,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z6759,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,Z7813,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z845 65),Z5260,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1850,(R Z5990 u28 28),Z1850,Z1850⟩,⟨Z2690,(R Z6971 u24 24),Z2690,Z2690⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4588 u63 63) u106 106) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1146 7),Z5459,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z6380,Z2041,Z2041⟩,⟨(R u126 Z3197 126),(R Z7357 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4978 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,(R Z5611 u106 106),Z1553,Z1553⟩,⟨Z2334,Z6592,Z2334,Z2334⟩,⟨Z3510,(R Z7703 u24 24),Z3510,Z3510⟩⟩,⟨⟨(R u46 Z661 46),(R Z5136 u84 84),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1757,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1757,Z1757⟩,⟨Z2602,Z6811,Z2602,Z2602⟩,Z3780⟩,⟨⟨Z885,(R (R Z5302 u63 63) u127 127),Z885,Z885⟩,⟨Z1869,Z6048,Z1869,Z1869⟩,⟨(R u126 Z2818 126),(R Z7042 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4306 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5361 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1925,Z6142,Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z7147,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z272,(R Z4680 u117 117),Z272,Z272⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5493 u63 63) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2086 57),(R Z6456 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,(R Z7526 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z517 u12 12),(R Z5014 u106 106),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5656,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2405,Z6664,Z2405,Z2405⟩,⟨Z3609,(R Z7749 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1816 u107 107),(R (R Z5822 u63 63) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2651,(R Z6847 u28 28),Z2651,Z2651⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4392,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R Z5401 u90 90),Z1054,Z1054⟩,⟨(R Z1971 u110 110),Z6206,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3018,(R Z7217 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4905 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,(R (R Z5531 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2198,(R Z6508 u24 24),Z2198,Z2198⟩,⟨Z3376,(R Z7592 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5071 u84 84),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u1 Z1663 1),(R (R Z5697 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z6737 u24 24),Z2459,Z2459⟩,⟨Z3645,Z7772,Z3645,Z3645⟩⟩,⟨⟨(R u80 Z799 80),Z5217,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1832,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1832,Z1832⟩,⟨(R u56 Z2672 56),Z6874,(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4546,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,(R Z5433 u106 106),Z1116,Z1116⟩,⟨(R u71 Z2007 71),Z6272,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3106,Z7285,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4936 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1487,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1487,Z1487⟩,⟨(R Z2267 u12 12),(R Z6548 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3430,(R Z7650 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z625,(R Z5107 u84 84),Z625,Z625⟩,⟨Z1724,(R (R Z5737 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u121 Z2535 121),Z6767,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3726,Z7828,Z3726,Z3726⟩⟩,⟨⟨(R u65 Z853 65),(R Z5269 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1855,Z6000,Z1855,Z1855⟩,⟨Z2706,(R Z6983 u24 24),Z2706,Z2706⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4600 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5467 u106 106),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2049 56),Z6404,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3204 126),Z7393,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4986,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1564,(R Z5618 u107 107),Z1564,Z1564⟩,⟨(R Z2344 u110 110),Z6604,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3519,(R Z7713 u24 24),Z3519,Z3519⟩⟩,⟨⟨(R u80 Z681 80),(R Z5146 u84 84),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1762 u106 106),(R Z5777 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2610,Z6822,Z2610,Z2610⟩,Z3789⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5317 u90 90) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,(R Z6060 u24 24),Z1879,Z1879⟩,⟨Z2838,(R Z7084 u24 24),Z2838,Z2838⟩,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4232,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1897,Z6084,Z1897,Z1897⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z7113,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4628,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5473 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2067,Z6416,Z2067,Z2067⟩,⟨(R u126 Z3303 126),Z7503,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z440,Z4994,Z440,Z440⟩,⟨(R Z1579 u63 63),Z5633,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6628,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3531,(R Z7727 u24 24),Z3531,Z3531⟩⟩,⟨⟨Z705,(R (R Z5155 u84 84) u106 106),Z705,Z705⟩,⟨Z1779,(R (R Z5792 u107 107) u117 117),Z1779,Z1779⟩,⟨Z2620,(R Z6832 u24 24),Z2620,Z2620⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4322,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z992 u24 24) u28 28),(R (R Z5374 u90 90) u106 106),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1937,Z6164,Z1937,Z1937⟩,⟨(R u121 Z2956 121),Z7156,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,(R Z4696 u117 117),Z294,Z294⟩,⟨Z1360,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1360,Z1360⟩,⟨(R (R Z2131 u106 106) u107 107),Z6476,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3337,Z7569,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u80 Z1640 80),(R Z5670 u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2426 u63 63),Z6684,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3615,(R Z7754 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1821,(R (R Z5837 u63 63) u127 127),Z1821,Z1821⟩,⟨Z2660,Z6856,Z2660,Z2660⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4440,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1076,Z1076⟩,⟨Z1977,Z6222,Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z7245 u24 24),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4915 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u76 Z1426 76),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2244,(R Z6518 u24 24),Z2244,Z2244⟩,⟨Z3386,Z7598,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z5081 u84 84) u90 90),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u65 Z1692 65),(R Z5710 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2497,Z6744,Z2497,Z2497⟩,⟨Z3663,Z7791,Z3663,Z3663⟩⟩,⟨⟨(R u80 Z808 80),Z5240,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1837,Z5964,Z1837,Z1837⟩,⟨(R u56 Z2679 56),(R Z6891 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4570 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,Z5447,Z1125,Z1125⟩,⟨(R u71 Z2018 71),Z6292,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3119,Z7323,Z3119,Z3119⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1499,(R (R Z5597 u63 63) u127 127),Z1499,Z1499⟩,⟨(R u76 Z2288 76),(R Z6564 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3489,(R (R Z7692 u24 24) u28 28),Z3489,Z3489⟩⟩,⟨⟨Z647,(R Z5122 u84 84),Z647,Z647⟩,⟨Z1736,(R (R Z5754 u106 106) u107 107),Z1736,Z1736⟩,⟨Z2560,(R Z6795 u24 24),Z2560,Z2560⟩,⟨Z3752,Z7843,Z3752,Z3752⟩⟩,⟨⟨Z866,(R Z5279 u107 107),Z866,Z866⟩,⟨Z1860,Z6016,Z1860,Z1860⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6994 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4156 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4272 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z5347 u90 90),Z940,Z940⟩,⟨Z1908,Z6120,Z1908,Z1908⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z7124 u24 24),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4646 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1274 121),Z5481,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2077 u120 120),Z6432,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3318,(R Z7515 u24 24),Z3318,Z3318⟩⟩,⟨⟨(R Z464 u12 12),Z5004,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1591,(R (R Z5642 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6642,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3566,(R Z7736 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5163 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1790,(R Z5800 u107 107),Z1790,Z1790⟩,⟨Z2637,(R Z6840 u28 28),Z2637,Z2637⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4356 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,(R (R Z5380 u90 90) u106 106),Z1032,Z1032⟩,⟨Z1954,Z6184,Z1954,Z1954⟩,⟨(R u121 Z2960 121),Z7166,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z298,(R (R Z4708 u63 63) u127 127),Z298,Z298⟩,⟨Z1372,Z5514,Z1372,Z1372⟩,⟨Z2151,Z6492,Z2151,Z2151⟩,⟨Z3353,(R Z7581 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5045,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u80 Z1646 80),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2449 u107 107),Z6696,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3620,(R Z7761 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5198 u90 90) u106 106),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1825,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1825,Z1825⟩,⟨Z2664,Z6863,Z2664,Z2664⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4474 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5422 u107 107),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z6244,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),(R Z7255 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4921 u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5565 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2250,(R Z6526 u24 24),Z2250,Z2250⟩,⟨Z3413,(R (R Z7633 u24 24) u28 28),Z3413,Z3413⟩⟩,⟨⟨Z606,(R Z5090 u84 84),Z606,Z606⟩,⟨(R u65 Z1700 65),(R (R (R Z5716 u63 63) u106 106) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2501 u110 110),Z6756,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3690,Z7808,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z823 1),Z5256,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1847,Z5984,Z1847,Z1847⟩,⟨(R u56 Z2684 56),(R Z6948 u24 24),(R u56 Z2684 56),(R u56 Z2684 56)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4584 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1141 7),(R Z5455 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z6368,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7343 u24 24) u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4959,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),(R (R Z5608 u106 106) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2299 46),Z6580,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3501,(R (R Z7696 u24 24) u28 28),Z3501,Z3501⟩⟩,⟨⟨Z652,(R (R Z5129 u84 84) u107 107),Z652,Z652⟩,⟨Z1744,(R Z5761 u106 106),Z1744,Z1744⟩,⟨(R Z2584 u58 58),(R Z6807 u24 24),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3775⟩,⟨⟨Z879,(R (R Z5297 u63 63) u127 127),Z879,Z879⟩,⟨Z1866,Z6028,Z1866,Z1866⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6999 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4292 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5353 u90 90) u106 106),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1922 u117 117),(R Z6132 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7135 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z269,(R Z4660 u117 117),Z269,Z269⟩,⟨(R u121 Z1280 121),Z5489,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2081 u120 120),Z6448,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3323,(R Z7520 u24 24),Z3323,Z3323⟩⟩,⟨⟨Z493,(R (R Z5011 u63 63) u127 127),Z493,Z493⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5652 u63 63) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6652,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3574,(R Z7743 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5172 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1813 u107 107),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2646,(R Z6844 u28 28),Z2646,Z2646⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4368 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,(R Z5395 u90 90),Z1046,Z1046⟩,⟨Z1963,(R Z6196 u28 28),Z1963,Z1963⟩,⟨(R u121 Z2964 121),Z7203,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4730 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1381,Z5521,Z1381,Z1381⟩,⟨Z2194,(R Z6500 u24 24),Z2194,Z2194⟩,⟨Z3372,(R Z7589 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5056 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u80 Z1652 80),Z5691,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6714,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3641,(R Z7767 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1829,(R (R Z5856 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2668,Z6867,Z2668,Z2668⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4510 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,(R Z5427 u117 117),Z1110,Z1110⟩,⟨(R u7 Z1995 7),Z6260,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7268,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4931,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5577 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2259,(R Z6536 u28 28),Z2259,Z2259⟩,⟨Z3425,(R Z7639 u24 24),Z3425,Z3425⟩⟩,⟨⟨Z620,(R Z5097 u84 84),Z620,Z620⟩,⟨Z1706,Z5730,Z1706,Z1706⟩,⟨(R u57 Z2516 57),Z6760,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3713,Z7821,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z847 65),Z5266,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1851,(R Z5992 u28 28),Z1851,Z1851⟩,⟨Z2694,Z6973,Z2694,Z2694⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4592 u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1148 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2042 56),Z6384,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3199 126),(R Z7360 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4980,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,(R Z5612 u106 106),Z1554,Z1554⟩,⟨Z2336,Z6596,Z2336,Z2336⟩,⟨Z3512,(R Z7705 u24 24),Z3512,Z3512⟩⟩,⟨⟨(R u46 Z670 46),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1759 u106 106),(R Z5768 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2605,Z6812,Z2605,Z2605⟩,Z3783⟩,⟨⟨Z887,(R (R Z5306 u63 63) u127 127),Z887,Z887⟩,⟨Z1870,Z6052,Z1870,Z1870⟩,⟨(R (R Z2821 u117 117) u120 120),Z7045,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4308 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R (R (R Z5362 u63 63) u90 90) u127 127),Z973,Z973⟩,⟨(R u46 Z1926 46),Z6144,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2952 121),Z7148,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z289,Z4686,Z289,Z289⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5494,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z6460,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3328,(R Z7527 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z518 u12 12),(R Z5016 u106 106),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5661,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2412,Z6668,Z2412,Z2412⟩,⟨Z3610,(R Z7750 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),(R Z5178 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1817 u107 107),(R (R Z5827 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2652,Z6848,Z2652,Z2652⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4400,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z1972 u110 110),Z6208,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3020 57),Z7218,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4909 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1390,Z5534,Z1390,Z1390⟩,⟨Z2207,(R Z6510 u24 24),Z2207,Z2207⟩,⟨Z3380,(R Z7593 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1666 1),(R (R Z5701 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,(R Z6738 u28 28),Z2485,Z2485⟩,⟨Z3647,Z7777,Z3647,Z3647⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5221 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1833,(R (R Z5868 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u56 Z2673 56),Z6876,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4548,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,Z5436,Z1118,Z1118⟩,⟨(R u71 Z2010 71),Z6276,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3114,Z7288,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z364 71),(R Z4940 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1495,Z5587,Z1495,Z1495⟩,⟨(R Z2268 u12 12),(R Z6550 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3441,(R (R Z7688 u24 24) u28 28),Z3441,Z3441⟩⟩,⟨⟨Z631,(R (R (R Z5114 u63 63) u84 84) u127 127),Z631,Z631⟩,⟨Z1726,(R (R Z5742 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R Z6769 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3729,Z7829,Z3729,Z3729⟩⟩,⟨⟨(R u65 Z854 65),(R Z5271 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1856,Z6002,Z1856,Z1856⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6985 u24 24),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4602 u107 107),Z194,Z194⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5468 u106 106),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2052,(R Z6406 u24 24),Z2052,Z2052⟩,⟨(R u126 Z3206 126),Z7489,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4990 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1565,(R Z5619 u107 107),Z1565,Z1565⟩,⟨(R Z2345 u110 110),Z6614,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3521,(R Z7714 u24 24),Z3521,Z3521⟩⟩,⟨⟨Z683,(R (R (R Z5148 u84 84) u106 106) u107 107),Z683,Z683⟩,⟨(R Z1763 u106 106),(R (R (R Z5778 u63 63) u106 106) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2611,Z6826,Z2611,Z2611⟩,Z3793⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5320 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1888,Z6068,Z1888,Z1888⟩,⟨(R Z2851 u63 63),Z7090,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29166 ok29166)
