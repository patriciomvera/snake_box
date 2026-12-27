import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s39329 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12885426187) (lf 936831191771381782) (lf 90117)) (node (lf 127005875298467) (lf 13422362676) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 666609718516678668) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 5534689829625983565832) (lf 2023655) (lf 2023655))) (node (node (lf 112711552835717) (lf 864776897476165660) (lf 7453376406470775062560) (lf 112711552835717)) (node (lf 12282388643) (lf 8486511180285328752694) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987481672) (lf 137998776336406) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3260685) (lf 891787497708224520) (lf 3260685) (lf 3260685))) (node (node (lf 10134659209) (lf 981886979388424232) (lf 8191291208715307974694) (lf 10134659209)) (node (lf 11732417495893935570974) (lf 1035933474525855808) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6913024067) (lf 101166210785318) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 101164465553420) (lf 3359031) (lf 3359031))) (node (node (lf 4228112407) (lf 9150449846254446313516) (lf 127557308121156) (lf 4228112407)) (node (lf 40136939708425) (lf 1117012562409242714) (lf 40136939708425) (lf 40136939708425)) (node (lf 893029) (lf 1130525565012131902) (lf 893029) (lf 893029)) (node (lf 3318163) (lf 81369766592532) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597573) (lf 819740897712603164) (lf 7674593216869081333786) (lf 1597573)) (node (lf 12550774955) (lf 1117012562409111604) (lf 12550774955) (lf 12550774955)) (node (lf 15034097868) (lf 1103490769752735756) (lf 15034097868) (lf 15034097868)) (node (lf 1007675) (lf 675614716802023432) (lf 1007675) (lf 1007675))) (node (node (lf 2214731785) (lf 116558702215196) (lf 909828290805055524) (lf 2214731785)) (node (lf 65425170161687) (lf 864793390150582330) (lf 65425170161687) (lf 65425170161687)) (node (lf 9224371956933029609626) (lf 1130514567479771162) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227927) (lf 1044949471886704648) (lf 3227927) (lf 3227927))) (node (node (lf 50029859676187) (lf 13422362664) (lf 1044949474168406058) (lf 50029859676187)) (node (lf 869299194305118368) (lf 125357748158536) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108474425509) (lf 137999850078246) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408193) (lf 999876089399148556) (lf 3408193) (lf 3408193))) (node (node (lf 12953329821) (lf 954857686116761644) (lf 130857453863000) (lf 12953329821)) (node (lf 1663051) (lf 15435907174) (lf 1663051) (lf 1663051)) (node (lf 7449976913) (lf 16846225476) (lf 7449976913) (lf 7449976913)) (node (lf 3457383) (lf 6272586621870053474326) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9463472261) (lf 774704904928591900) (lf 127553684144154) (lf 9463472261)) (node (lf 130303739125901) (lf 8264979114614571089974) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569875) (lf 1130488178797658132) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 7453205256490795139080) (lf 1941725) (lf 1941725))) (node (node (lf 12013723795) (lf 136349911810076) (lf 8191291207615796346916) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1008908578226700346) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913153249393756454942) (lf 1130512368859136032) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244321) (lf 7674512144379207122956) (lf 3244321) (lf 3244321))) (node (node (lf 119859250954395) (lf 14630469672) (lf 127556906319946) (lf 119859250954395)) (node (lf 14161633475) (lf 9150611993433217990732) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 138000118513706) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162443) (lf 7453178241490100633620) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 136350985551916) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 1130485978969063432) (lf 1679437) (lf 1679437)) (node (lf 111830139851395718072385586) (lf 1130525565817438282) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3252619) (lf 8781388851895389683734) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152083120300038) (lf 9150404801462079504412) (lf 7453232291282698944544) (lf 9740205152083120300038)) (node (lf 4362444841) (lf 7822338321638029361206) (lf 4362444841) (lf 4362444841)) (node (lf 16577716423) (lf 1130534358286712852) (lf 16577716423) (lf 16577716423)) (node (lf 3350935) (lf 7453250292487068925960) (lf 3350935) (lf 3350935))) (node (node (lf 14295408787) (lf 116553870114856) (lf 1071957877524906022) (lf 14295408787)) (node (lf 105015911211163) (lf 954868681233039424) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212065) (lf 1103475378200330276) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244331) (lf 7010483400919983849484) (lf 3244331) (lf 3244331))) (node (node (lf 88521223348365) (lf 11543150636) (lf 8781560010671462629438) (lf 88521223348365)) (node (lf 97926681115943859833552900) (lf 123159530176596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136355080093896) (lf 12349038680) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490133) (lf 7674593213570546450452) (lf 3490133) (lf 3490133))) (node (node (lf 88253503491431971867082756) (lf 900825483422728244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121510062301325) (lf 1103490769484300296) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224480056518695862450) (lf 1130534363252768862) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3539325) (lf 855766397136388118) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 155655) (lf 14630469643) (lf 7010483408616565243930) (lf 155655)) (node (lf 22542605918217) (lf 112157300195380) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412361) (lf 1130485979237498892) (lf 53331750412361) (lf 53331750412361)) (node (lf 1693419988264583256) (lf 7453151213295266594824) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 112161729912964) (lf 8043681221830785957916) (lf 1044946174962384928) (lf 112161729912964)) (node (lf 837769598262853778) (lf 1026920777712959542) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 50033349713947) (lf 1130534358420930582) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 999873890375729160) (lf 3211535) (lf 3211535))) (node (node (lf 12416376969) (lf 1116994970222805032) (lf 127554489614374) (lf 12416376969)) (node (lf 106115691405495) (lf 136352327729216) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504023779) (lf 1103486373450989606) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 7453340366678639755276) (lf 3359035) (lf 3359035))) (node (node (lf 35736342749213) (lf 8265042159511796252716) (lf 936857580050448454) (lf 35736342749213)) (node (lf 48933703852101) (lf 1026943867457142880) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693613) (lf 134703462531140) (lf 7315693613) (lf 7315693613)) (node (lf 3490145) (lf 909808494495481876) (lf 3490145) (lf 3490145)))) (node (node (node (lf 106663500726404) (lf 954848888546983964) (lf 7453250302382673575962) (lf 106663500726404)) (node (lf 3020251173) (lf 1117015860944044084) (lf 3020251173) (lf 3020251173)) (node (lf 5704933443) (lf 1130514566540247052) (lf 5704933443) (lf 5704933443)) (node (lf 208915397509228) (lf 6272586614173472079880) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 5436088337) (lf 119857237147676) (lf 7453340379872779288612) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 109963645616186) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 134705744920602) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 1071984263790706696) (lf 3162395) (lf 3162395))) (node (node (lf 50031738740763) (lf 112157300195368) (lf 909831590682116158) (lf 50031738740763)) (node (lf 1153027620231119008) (lf 136352864600136) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1099005867797004452) (lf 1103512761730449446) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3547567) (lf 5682272796012252938260) (lf 3547567) (lf 3547567))) (node (node (lf 123158188531868) (lf 119858310889516) (lf 123158188531868) (lf 123158188531868)) (node (lf 58829979639883) (lf 16442679364) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317522370640) (lf 1103496271203270726) (lf 202317522370640) (lf 202317522370640)) (node (lf 3457387) (lf 8191048005539336503318) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074117765) (lf 918820090991247388) (lf 1044946174559731738) (lf 11074117765)) (node (lf 1062952877763674276) (lf 102266795671606) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972254741) (lf 1130496974890811412) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018081) (lf 6272631650169745866760) (lf 17249018081) (lf 17249018081))) (node (node (lf 1220629) (lf 954857684640038952) (lf 828755801064947750) (lf 1220629)) (node (lf 16711688377) (lf 125356808634426) (lf 16711688377) (lf 16711688377)) (node (lf 15101321435) (lf 1103496268653133856) (lf 15101321435) (lf 15101321435)) (node (lf 3424547) (lf 8781316788803793485836) (lf 3424547) (lf 3424547))) (node (node (lf 18143888236565) (lf 1117018059967332392) (lf 127557308973136) (lf 18143888236565)) (node (lf 46734143692867) (lf 1117004865827848268) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143297191) (lf 1130534359763107882) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 8781343814799604269076) (lf 3342667) (lf 3342667))) (node (node (lf 12013887651) (lf 954863182198259764) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 1130491476527284232) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 114357464399952) (lf 2007251) (lf 2007251)) (node (lf 3449251) (lf 7674593214670058078230) (lf 3449251) (lf 3449251)))) (node (node (node (lf 221195) (lf 7527109337371195686940) (lf 765699903489130528) (lf 221195)) (node (lf 532525) (lf 918834386655871030) (lf 532525) (lf 532525)) (node (lf 122059885166742) (lf 1103472078725873686) (lf 122059885166742) (lf 122059885166742)) (node (lf 3514795) (lf 101164197117960) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 426024) (lf 1044939578295173158) (lf 954848892909928580)) (node (lf 9224227824150619963546) (lf 8412697187890150195264) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890896033) (lf 1130507971080994852) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457325) (lf 828752500785184780) (lf 3457325) (lf 3457325))) (node (node (lf 121506572181645) (lf 819749697295401004) (lf 999903577189843006) (lf 121506572181645)) (node (lf 12027628456416746422278) (lf 1035944469642133588) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 59930564976683) (lf 16846225592) (lf 59930564976683) (lf 59930564976683)) (node (lf 3227993) (lf 765693306419363860) (lf 3227993) (lf 3227993))) (node (node (lf 94569074278532) (lf 1008911876090232884) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062963875027697804) (lf 909801899774525448) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 958549) (lf 5534653800828964536328) (lf 958549) (lf 958549)) (node (lf 864776894657298439) (lf 855766398478565398) (lf 864776894657298439) (lf 864776894657298439))))) (node (node (node (node (lf 286731) (lf 125351439925259) (lf 738675005847797786) (lf 286731)) (node (lf 1400875) (lf 1026937269984591924) (lf 1400875) (lf 1400875)) (node (lf 5436448841) (lf 1130491476795719692) (lf 5436448841) (lf 5436448841)) (node (lf 136905775456441) (lf 8781316786604770230280) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 647185) (lf 918820093004709916) (lf 1071984265401319456) (lf 647185)) (node (lf 11363716796102272647188) (lf 136351656640566) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696388194831515674) (lf 1130496975293464602) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326223) (lf 891787498916200456) (lf 3326223) (lf 3326223))) (node (node (lf 12416458889) (lf 1008911876090232872) (lf 7453340383171314171946) (lf 12416458889)) (node (lf 105565935583414) (lf 8265096218100487585864) (lf 105565935583414) (lf 105565935583414)) (node (lf 15504007331) (lf 1103490771497566246) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 891789696731480076) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293661) (lf 7822338316140471222316) (lf 1044949476315889738) (lf 53330676293661)) (node (lf 128107132035271) (lf 126458870415456) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906480301) (lf 134704133701700) (lf 15906480301) (lf 15906480301)) (node (lf 3391845) (lf 8191291198819703324692) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483101701) (lf 1035913683047612444) (lf 936849887898239002) (lf 2483101701)) (node (lf 3020201997) (lf 15301640244) (lf 3020201997) (lf 3020201997)) (node (lf 1745107) (lf 1130525561656688652) (lf 1745107) (lf 1745107)) (node (lf 2056381) (lf 7674539163777948139528) (lf 2056381) (lf 2056381))) (node (node (lf 1812111379) (lf 1026906484061798428) (lf 891802890871013412) (lf 1812111379)) (node (lf 105015777091735) (lf 8043735281518988918842) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305037) (lf 1103473178908606496) (lf 15101305037) (lf 15101305037)) (node (lf 3293467) (lf 6051198665889813790732) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957988797898440714) (lf 1026937269984591912) (lf 114361557975108) (lf 85232590957988797898440714)) (node (lf 5033730115) (lf 116561923440716) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 138000118349866) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260741) (lf 7010438369321756573716) (lf 3260741) (lf 3260741))) (node (node (lf 3422855203) (lf 123156845821996) (lf 3422855203) (lf 3422855203)) (node (lf 99740291233317385855918090) (lf 138004682154094) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 1130525565549002822) (lf 974931) (lf 974931)) (node (lf 3408241) (lf 7674566193072293806102) (lf 3408241) (lf 3408241)))) (node (node (node (lf 188423) (lf 7084369465202851627036) (lf 999883785980543002) (lf 188423)) (node (lf 1062952877763625100) (lf 8265006136212335362102) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12544308436063486509076) (lf 134700107071508) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162371) (lf 738665111585325064) (lf 3162371) (lf 3162371))) (node (node (lf 46731190509573) (lf 94565113888808) (lf 855785095410728998) (lf 46731190509573)) (node (lf 34638576050203) (lf 8265042170506912530496) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 137999447425056) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 7453160222693544607756) (lf 3211559) (lf 3211559))) (node (node (lf 1279039888305635348) (lf 16643981352) (lf 936853181466968126) (lf 1279039888305635348)) (node (lf 46734412161093) (lf 8412697198885266473044) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076843046387410583718) (lf 138001998348358) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211601) (lf 720657310145576980) (lf 3211601) (lf 3211601))) (node (node (lf 29140078338083) (lf 1035927976698888244) (lf 29140078338083) (lf 29140078338083)) (node (lf 59928551661581) (lf 1130494775062216712) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023635) (lf 134705745363024) (lf 2023635) (lf 2023635)) (node (lf 3187075) (lf 7453250300183650320406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42334217805837) (lf 837755299711893532) (lf 7453340377673756033056) (lf 42334217805837)) (node (lf 1369129474045837328) (lf 8412670160794827784246) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 1108007568218308758) (lf 1130496975025029142) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211529) (lf 101164197281800) (lf 3211529) (lf 3211529))) (node (node (lf 1252030384766599174) (lf 954863182198259752) (lf 91265371242534) (lf 1252030384766599174)) (node (lf 12685107357) (lf 8412724209487914467392) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564941984) (lf 909817292534661156) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260721) (lf 828753600296828940) (lf 3260721) (lf 3260721))) (node (node (lf 8117414157133615890572) (lf 7379535393577343860780) (lf 1071984267414585406) (lf 8117414157133615890572)) (node (lf 12027736546106338197510) (lf 136353669906516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288176133265261609034) (lf 1103490773108179006) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391835) (lf 936849887495585812) (lf 3391835) (lf 3391835))) (node (node (lf 125355869642884) (lf 1116998268757737524) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465227) (lf 1130517864806744072) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 6272523563778688778248) (lf 2007253) (lf 2007253)) (node (lf 327687) (lf 909809593067536406) (lf 327687) (lf 327687))))) (node (node (node (node (lf 548899) (lf 16643981319) (lf 8781388854094412939290) (lf 548899)) (node (lf 10994520700901422022666) (lf 1008926169741606964) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 123709085556937) (lf 1130494775330652172) (lf 123709085556937) (lf 123709085556937)) (node (lf 1121531563521933496) (lf 6124994647185017716744) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1140957193) (lf 8412670146501176623132) (lf 1044926384021225508) (lf 1140957193)) (node (lf 34638307680279) (lf 8043645209526441345082) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066907) (lf 137999044608026) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277077) (lf 1044946173351772168) (lf 3277077) (lf 3277077))) (node (node (lf 101165137297544) (lf 12885426216) (lf 909820589123387434) (lf 101165137297544)) (node (lf 106115691421857) (lf 119860189937736) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134604257418382426180) (lf 1103496269055787046) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277119) (lf 7674755338759085572108) (lf 3277119) (lf 3277119))) (node (node (lf 10625756967207516225564) (lf 9150503889449974857772) (lf 127557308186704) (lf 10625756967207516225564)) (node (lf 114362699792520) (lf 126459138850916) (lf 114362699792520) (lf 114362699792520)) (node (lf 7449960527) (lf 16845045828) (lf 7449960527) (lf 7449960527)) (node (lf 3539301) (lf 127553281654804) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630618117) (lf 6715389547731715719196) (lf 8191210137324945391642) (lf 4630618117)) (node (lf 103915460059301) (lf 16643981364) (lf 103915460059301) (lf 103915460059301)) (node (lf 1794259) (lf 675621315817947156) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 6051252706886319079432) (lf 2105533) (lf 2105533))) (node (node (lf 10403094675) (lf 9150620974244193681436) (lf 1071946878650187812) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 8265123232001670463546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832738461) (lf 138001058627616) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 7010429357724455305228) (lf 3490077) (lf 3490077))) (node (node (lf 120409073885339) (lf 1008926169741606952) (lf 108863999901766) (lf 120409073885339)) (node (lf 5570650179) (lf 1008918473831350348) (lf 5570650179) (lf 5570650179)) (node (lf 13208400242012121219142) (lf 1103492970789290026) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3227975) (lf 675621313871790100) (lf 3227975) (lf 3227975))) (node (node (lf 6644097059) (lf 1035922479409578028) (lf 6644097059) (lf 6644097059)) (node (lf 13691871426) (lf 1130484879457419272) (lf 13691871426) (lf 13691871426)) (node (lf 1007667) (lf 936859781019861066) (lf 1007667) (lf 1007667)) (node (lf 3359091) (lf 6125057705276382412822) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740061023700435124228) (lf 8264961085922410414108) (lf 7453223284083444187168) (lf 9740061023700435124228)) (node (lf 1564839) (lf 8265042165009354391606) (lf 1564839) (lf 1564839)) (node (lf 1098999269653364884) (lf 137998642118676) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3252619) (lf 747672309497905160) (lf 3252619) (lf 3252619))) (node (node (lf 10182981046450943836164) (lf 102258474123304) (lf 936849888703545382) (lf 10182981046450943836164)) (node (lf 11585104749883086422042) (lf 112163071557696) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457315872) (lf 138004279853088) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326247) (lf 6272586616372495335436) (lf 3326247) (lf 3326247))) (node (node (lf 88521223397525) (lf 954857684640104492) (lf 891817185730150462) (lf 88521223397525)) (node (lf 46734412128261) (lf 8412724220483030745172) (lf 46734412128261) (lf 46734412128261)) (node (lf 136904835915977) (lf 138002266783818) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375445) (lf 8781388850795878055956) (lf 3375445) (lf 3375445))) (node (node (lf 29139809902597) (lf 864793387331960884) (lf 29139809902597) (lf 29139809902597)) (node (lf 12249124497688531337228) (lf 1103486371437723656) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056371) (lf 16443572312) (lf 2056371) (lf 2056371)) (node (lf 3416479) (lf 909828289865531414) (lf 3416479) (lf 3416479)))) (node (node (node (lf 81000834017453136398098442) (lf 8043645193033766928412) (lf 8781505950983259668512) (lf 81000834017453136398098442)) (node (lf 3557187619) (lf 116560447045686) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769417) (lf 1130512368188047382) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 7453340364479616499720) (lf 3326217) (lf 3326217))) (node (node (lf 1237139) (lf 1116992771199516712) (lf 909818390100131878) (lf 1237139)) (node (lf 864795044787617948) (lf 123158187999296) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1859683) (lf 134705745002532) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 1044926382410612748) (lf 3424565) (lf 3424565))) (node (node (lf 6375612447) (lf 102266124582956) (lf 936859778536783940) (lf 6375612447)) (node (lf 126457260597442) (lf 123159932829786) (lf 126457260597442) (lf 126457260597442)) (node (lf 893035) (lf 909831586588475454) (lf 893035) (lf 893035)) (node (lf 3162463) (lf 855765298966937620) (lf 3162463) (lf 3162463))) (node (node (lf 10847144904496058220550) (lf 981894675969933364) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214727) (lf 134705744773128) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 7674476113383164837896) (lf 7986798647) (lf 7986798647)) (node (lf 918834384642424843) (lf 7674755344256643710998) (lf 918834384642424843) (lf 918834384642424843)))))) (node (node (node (node (node (lf 155653) (lf 13422362635) (lf 999881586957287446) (lf 155653)) (node (lf 15503646887) (lf 981896874993221684) (lf 15503646887) (lf 15503646887)) (node (lf 7449862223) (lf 1103463281961631756) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 5682263782215928414216) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552966797) (lf 9150449837458353291292) (lf 891800693055733792) (lf 112711552966797)) (node (lf 12282388627) (lf 1008906379203444790) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 1130525562327777302) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 909801896486141960) (lf 3293453) (lf 3293453))) (node (node (lf 12416376981) (lf 1026922976333217832) (lf 1044949473899970598) (lf 12416376981)) (node (lf 1432179870104240158) (lf 126456722931776) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 6913024035) (lf 134702523793446) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 909828289194442764) (lf 3408183) (lf 3408183))) (node (node (lf 6375596055) (lf 105564659515436) (lf 15569977412) (lf 6375596055)) (node (lf 48933703852103) (lf 14630600794) (lf 48933703852103) (lf 48933703852103)) (node (lf 893005) (lf 134705745215550) (lf 893005) (lf 893005)) (node (lf 3342687) (lf 127553281490964) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335443) (lf 837755296490520604) (lf 747682206444732442) (lf 1335443)) (node (lf 102815948431523) (lf 14630469684) (lf 102815948431523) (lf 102815948431523)) (node (lf 15034097864) (lf 1130512367516958732) (lf 15034097864) (lf 15034097864)) (node (lf 2056411) (lf 8781325793804024987656) (lf 2056411) (lf 2056411))) (node (node (lf 139273) (lf 8265123215508996046876) (lf 936849888569327652) (lf 139273)) (node (lf 65424633159703) (lf 9150449853951027707962) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224362949183415074970) (lf 1130517866014703642) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277079) (lf 8781587002582412951560) (lf 3277079) (lf 3277079))) (node (node (lf 32437539397651) (lf 954875276826345512) (lf 999892582073565226) (lf 32437539397651)) (node (lf 1153027620231151800) (lf 126457259802696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307766132901) (lf 1130525563401519142) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440961) (lf 127552744783884) (lf 3440961) (lf 3440961))) (node (node (lf 15100813469) (lf 9150539918246993887276) (lf 15100813469) (lf 15100813469)) (node (lf 50033081294923) (lf 136354877866086) (lf 50033081294923) (lf 50033081294923)) (node (lf 909421) (lf 134706147213380) (lf 909421) (lf 909421)) (node (lf 3359083) (lf 7010456384819777716246) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000343173) (lf 94568469331996) (lf 7453376403172240179226) (lf 10000343173)) (node (lf 103915460010125) (lf 8412553067204515938358) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 1130491477332590612) (lf 1744981) (lf 1744981)) (node (lf 1941693) (lf 7674566185375712411656) (lf 1941693) (lf 1941693))) (node (node (lf 12013756563) (lf 819749693805658152) (lf 1044949473765752868) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 9150593969139103825978) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393756454942) (lf 909815093511405600) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277089) (lf 666609716570521612) (lf 3277089) (lf 3277089))) (node (node (lf 981886983818403986) (lf 1026943867054456872) (lf 1071967774337515594) (lf 981886983818403986)) (node (lf 15235375299) (lf 125358016593996) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 1130525563669954602) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195211) (lf 7674539170375017906196) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 864791188308672564) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 1103466580228128776) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 134705745313866) (lf 2023669) (lf 2023669)) (node (lf 3375481) (lf 6272640665065582018582) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13490004101) (lf 100066027552796) (lf 7674593220167616217120) (lf 13490004101)) (node (lf 3020234769) (lf 8043699250522946633782) (lf 3020234769) (lf 3020234769)) (node (lf 14966907031) (lf 1130488178931875862) (lf 14966907031) (lf 14966907031)) (node (lf 3416479) (lf 7674611221371986198536) (lf 3416479) (lf 3416479))) (node (node (lf 10537312389) (lf 119852807651368) (lf 7453340380972290916390) (lf 10537312389)) (node (lf 102816351084699) (lf 9150539929242110165056) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345490641) (lf 1130496975964553252) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260715) (lf 720652910756888588) (lf 3260715) (lf 3260715))) (node (node (lf 103914654638221) (lf 7527091331768779194412) (lf 936853182003937342) (lf 103914654638221)) (node (lf 97926681115943860034904068) (lf 1026937270387376212) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136355080077512) (lf 16845832280) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539285) (lf 1044926382947483668) (lf 3539285) (lf 3539285))) (node (node (lf 88255274378863047984037892) (lf 918839882200645684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 1130512367248523272) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 134706148212846) (lf 2007157) (lf 2007157)) (node (lf 3383707) (lf 7305766419586253045782) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286727) (lf 15033171975) (lf 7453205266386399789082) (lf 286727)) (node (lf 2751782921) (lf 1117004865827602484) (lf 2751782921) (lf 2751782921)) (node (lf 5436465225) (lf 693631316280950796) (lf 5436465225) (lf 5436465225)) (node (lf 206716307161204) (lf 7674512142180183867400) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 112161730035853) (lf 8265042150715703230492) (lf 8781559994178788212768) (lf 112161730035853)) (node (lf 29140480991253) (lf 125356540198966) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696389844703002698) (lf 1130491477735243802) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244303) (lf 127552476184584) (lf 3244303) (lf 3244303))) (node (node (lf 10805747849) (lf 12482723880) (lf 1071947978161979430) (lf 10805747849)) (node (lf 12953575611) (lf 7822338331533634011208) (lf 12953575611) (lf 12953575611)) (node (lf 15369789635) (lf 1130507971215212582) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 7674701295563557027852) (lf 3391803) (lf 3391803))) (node (node (lf 53328528793629) (lf 900814490588217388) (lf 127556637098054) (lf 53328528793629)) (node (lf 44535120437257) (lf 9150612004428334268512) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 138001997414468) (lf 7315497005) (lf 7315497005)) (node (lf 3514795) (lf 1044946174157078548) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 981870486713860124) (lf 7674611231267590848538) (lf 1089541)) (node (lf 3020251149) (lf 15033172020) (lf 3020251149) (lf 3020251149)) (node (lf 5704933395) (lf 1103496267310956556) (lf 5704933395) (lf 5704933395)) (node (lf 2105595) (lf 7010456377123196321800) (lf 2105595) (lf 2105595))) (node (node (lf 663569) (lf 8486511165991677591580) (lf 7674701308757696561188) (lf 663569)) (node (lf 105015777091763) (lf 8043699252721969889338) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853197) (lf 138004279803930) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 5534689831825006821388) (lf 3195163) (lf 3195163))) (node (node (lf 85231410240267290920763402) (lf 13690830888) (lf 936853188446388286) (lf 85231410240267290920763402)) (node (lf 1153027620096901280) (lf 8486457149184428113996) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1099008066820260004) (lf 1130534359494672422) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178821) (lf 5903633724897170210836) (lf 3178821) (lf 3178821))) (node (node (lf 1335331) (lf 8412724198492798189612) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 138001997799494) (lf 58829979607107) (lf 58829979607107)) (node (lf 958563) (lf 1130517868967493702) (lf 958563) (lf 958563)) (node (lf 3506539) (lf 8781343815899115896854) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074183301) (lf 1008892084880834588) (lf 8781559990880253329434) (lf 11074183301)) (node (lf 1062944631225090188) (lf 7379562420672666271798) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623812) (lf 134702523645972) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249018049) (lf 828752500516749320) (lf 17249018049) (lf 17249018049))) (node (node (lf 29139004465171) (lf 1008900880973791272) (lf 7453250308979743342630) (lf 29139004465171)) (node (lf 136352328261814) (lf 126456320278586) (lf 136352328261814) (lf 136352328261814)) (node (lf 15034212570) (lf 1130517866417356832) (lf 15034212570) (lf 15034212570)) (node (lf 3195173) (lf 6124994649384040972300) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 15301640232) (lf 1071971072872398928) (lf 18143888236557)) (node (lf 55530236715075) (lf 13691076684) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805189808295) (lf 138001461477438) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457357) (lf 7010483405318030360596) (lf 3457357) (lf 3457357))) (node (node (lf 15235113123) (lf 981884780365135924) (lf 15235113123) (lf 15235113123)) (node (lf 59928551710733) (lf 1103472077786349576) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007219) (lf 138002668650576) (lf 2007219) (lf 2007219)) (node (lf 3473785) (lf 747680007421476886) (lf 3473785) (lf 3473785)))) (node (node (node (lf 352267) (lf 7822257242551085383708) (lf 909828290536620064) (lf 352267)) (node (lf 368657) (lf 112162400469046) (lf 368657) (lf 368657)) (node (lf 135254830104726) (lf 1130493676490096662) (lf 135254830104726) (lf 135254830104726)) (node (lf 3547567) (lf 891813890416492552) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 837769590141796392) (lf 8781505954281794551846) (lf 1237015)) (node (lf 9224218816401005428890) (lf 981890278997311552) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345375905) (lf 134701180813348) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178801) (lf 7453223273088327909388) (lf 3178801) (lf 3178801))) (node (node (lf 8117414157133615939732) (lf 9150404810258172526636) (lf 127556100227134) (lf 8117414157133615939732)) (node (lf 98531217785703672605851654) (lf 126458065109076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801099) (lf 134706147819630) (lf 61030076801099) (lf 61030076801099)) (node (lf 3277145) (lf 1044928581970771988) (lf 3277145) (lf 3277145))) (node (node (lf 125355869642914) (lf 1026926274868150324) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854109071898132620) (lf 1130514566271811592) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958517) (lf 5682227753418909384712) (lf 958517) (lf 958517)) (node (lf 1008892084880637959) (lf 8191210135125922136086) (lf 1008892084880637959) (lf 1008892084880637959))))) (node (node (node (node (lf 548875) (lf 15301640203) (lf 7453223280784909303834) (lf 548875)) (node (lf 32438613270563) (lf 1035944469373550644) (lf 32438613270563) (lf 32438613270563)) (node (lf 6510223437) (lf 1103472078054785036) (lf 6510223437) (lf 6510223437)) (node (lf 141303956185273) (lf 5682272789415183171592) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 253963) (lf 9150503880653881835548) (lf 828753601907441700) (lf 253963)) (node (lf 1387172460461588500) (lf 7379562422871689527354) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610379350219) (lf 134702523695130) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178773) (lf 1044943974328483848) (lf 3178773) (lf 3178773))) (node (node (lf 828750302433935496) (lf 1026926274868150312) (lf 855777393594843178) (lf 828750302433935496)) (node (lf 1581121) (lf 9150539933640156676168) (lf 1581121) (lf 1581121)) (node (lf 1035953273856082082) (lf 1130512369261789222) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162431) (lf 909804095509397516) (lf 3162431) (lf 3162431))) (node (node (lf 53330676293649) (lf 8265060173910305767468) (lf 999910174259609674) (lf 53330676293649)) (node (lf 114912455614601) (lf 15033253984) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307430383788) (lf 114357464334404) (lf 130307430383788) (lf 130307430383788)) (node (lf 3424613) (lf 1044949472692011028) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630585349) (lf 85769020833820) (lf 101165405241370) (lf 4630585349)) (node (lf 7315234853) (lf 15435874356) (lf 7315234853) (lf 7315234853)) (node (lf 14698586323) (lf 134705744805900) (lf 14698586323) (lf 14698586323)) (node (lf 2105589) (lf 693629115311538184) (lf 2105589) (lf 2105589))) (node (node (lf 1812127763) (lf 9150611967044938924060) (lf 909817289648930852) (lf 1812127763)) (node (lf 101717107859607) (lf 954865382698156090) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 1130494776672829472) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 6124985642184786214924) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 116555346772008) (lf 12348751940) (lf 85232590957989897410068490)) (node (lf 5570601027) (lf 8486484170782192386124) (lf 5570601027) (lf 5570601027)) (node (lf 65428391780423) (lf 1103490771766001706) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342661) (lf 675621312529612820) (lf 3342661) (lf 3342661))) (node (node (lf 6644080675) (lf 1026915280154820652) (lf 6644080675) (lf 6644080675)) (node (lf 99740291233317385788735498) (lf 1103458883646619656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 134705745281094) (lf 974899) (lf 974899)) (node (lf 3441009) (lf 720658409657204758) (lf 3441009) (lf 3441009)))) (node (node (node (lf 319495) (lf 7379517370382741323804) (lf 127553684307994) (lf 319495)) (node (lf 1400999) (lf 105565330604086) (lf 1400999) (lf 1400999)) (node (lf 134155184283858) (lf 1130514567077117972) (lf 134155184283858) (lf 134155184283858)) (node (lf 3187075) (lf 1044925282630533128) (lf 3187075) (lf 3187075))) (node (node (lf 46732801187861) (lf 1116987273641295912) (lf 101166210383910) (lf 46732801187861)) (node (lf 32439015923739) (lf 109964048269376) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332689952801) (lf 1103503965234642976) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 675616915825278988) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635340) (lf 819749693805723692) (lf 104459510775870) (lf 1279039888305635340)) (node (lf 55530505183301) (lf 8486484175180238897236) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 111063023394890) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 7453223277486374420500) (lf 3244369) (lf 3244369))) (node (node (lf 55528894275619) (lf 100062672109620) (lf 55528894275619) (lf 55528894275619)) (node (lf 12249124497688531386436) (lf 1130496974085505032) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023603) (lf 1103512764549021776) (lf 2023603) (lf 2023603)) (node (lf 3219847) (lf 7674611229068567592982) (lf 3219847) (lf 3219847)))) (node (node (node (lf 80999653353768227677749252) (lf 9150422815860589019164) (lf 7674701306558673305632) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 8486457137089800208438) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 138001058545686) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 127555697967112) (lf 3227913) (lf 3227913))) (node (node (lf 1252030385236402182) (lf 981884780365135912) (lf 1071947978161815590) (lf 1252030385236402182)) (node (lf 12953559213) (lf 8486511185782886891584) (lf 12953559213) (lf 12953559213)) (node (lf 9445746397716005126304) (lf 909817292937314340) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309873) (lf 7453232280287582666764) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 7527109346167288709164) (lf 936857579513495620) (lf 2214846491)) (node (lf 13490512067) (lf 8486511200076538052698) (lf 13490512067) (lf 13490512067)) (node (lf 109412288176133265261609002) (lf 1130512370872401982) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3440987) (lf 101165002588180) (lf 3440987) (lf 3440987))) (node (node (lf 1368103) (lf 12885426228) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 134699301928968) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 7010393326728413020168) (lf 2023543) (lf 2023543)) (node (lf 327691) (lf 936831191234412566) (lf 327691) (lf 327691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981323) (lf 6272640667264605274138) (lf 77978150488493595035746308)) (node (lf 10994736873683535806474) (lf 1026940568519524404) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 123159329734856) (lf 1130496974353940492) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056315) (lf 6272568599774962565128) (lf 2056315) (lf 2056315))) (node (node (lf 2214731789) (lf 8486457122796149047324) (lf 765702101170208804) (lf 2214731789)) (node (lf 30239992635415) (lf 8265006138411358617658) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 1130512368456482842) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326229) (lf 8781559980984648679432) (lf 3326229) (lf 3326229))) (node (node (lf 101165808402568) (lf 918844280247222312) (lf 1044946175633473578) (lf 101165808402568)) (node (lf 106115691389089) (lf 9150593976835685220424) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134604257418382426148) (lf 936839990213214246) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3309887) (lf 909804096448970764) (lf 3309887) (lf 3309887))) (node (node (lf 87046201075363972919820304) (lf 112161729380396) (lf 1071971067906162768) (lf 87046201075363972919820304)) (node (lf 1044949476249747592) (lf 1117018059967381604) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449927759) (lf 134705073340484) (lf 7449927759) (lf 7449927759)) (node (lf 3359079) (lf 1071938082557329428) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483200005) (lf 6862963500321660567580) (lf 1044939577489866778) (lf 2483200005)) (node (lf 95119232770189) (lf 7084387493895012302902) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 1103464382010146836) (lf 1728707) (lf 1728707)) (node (lf 2007277) (lf 828750301493461000) (lf 2007277) (lf 2007277))) (node (node (lf 12013707411) (lf 126454307012636) (lf 7674755351953225105444) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 981886980462428218) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1130507970812559392) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 666609715228344332) (lf 3522845) (lf 3522845))) (node (node (lf 120409073868947) (lf 1026940568519524392) (lf 936859785516154954) (lf 120409073868947)) (node (lf 13624729795) (lf 9150593979034708475980) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 909820591472197674) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260743) (lf 1044917586854330388) (lf 3260743) (lf 3260743))) (node (node (lf 87650737709102135901454371) (lf 126455380754476) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14631403723) (lf 675614718748180488) (lf 14631403723) (lf 14631403723)) (node (lf 811091) (lf 936859781422514250) (lf 811091) (lf 811091)) (node (lf 3391859) (lf 7453223278585886048278) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205138888510980100) (lf 8412535038512355262492) (lf 7674584212968361459744) (lf 9740205138888510980100)) (node (lf 1958055) (lf 900819988146356278) (lf 1958055) (lf 1958055)) (node (lf 134155184283796) (lf 1130525562193559572) (lf 134155184283796) (lf 134155184283796)) (node (lf 3260675) (lf 7453232278088559411208) (lf 3260675) (lf 3260675))) (node (node (lf 10182981059645083369476) (lf 105557411659816) (lf 101166210547750) (lf 10182981059645083369476)) (node (lf 105016045559987) (lf 8265096213702441074752) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401457250336) (lf 1130534359092019232) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457321) (lf 7453178237092054122508) (lf 3457321) (lf 3457321))) (node (node (lf 88521223397517) (lf 1008900880973856812) (lf 7674755366246876266558) (lf 88521223397517)) (node (lf 97926090784102505085681668) (lf 8486511196778003169364) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835899593) (lf 134704134553680) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391829) (lf 828753600833699860) (lf 3391829) (lf 3391829))) (node (node (lf 55528894308389) (lf 981886979388424244) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510062301387) (lf 1130507969201946632) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859795) (lf 134706147213400) (lf 1859795) (lf 1859795)) (node (lf 3441021) (lf 936849887629803542) (lf 3441021) (lf 3441021)))) (node (node (node (lf 81000834017453136196747268) (lf 8265006121918684200988) (lf 909815090625675296) (lf 81000834017453136196747268)) (node (lf 3557187603) (lf 8265123229802647207990) (lf 3557187603) (lf 3557187603)) (node (lf 1549291054346960968) (lf 909809595953266710) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3178765) (lf 7674701293364533772296) (lf 3178765) (lf 3178765))) (node (node (lf 1499287) (lf 12214255656) (lf 1044946175365038118) (lf 1499287)) (node (lf 1564735) (lf 8486529200181396406336) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 1103512761596231716) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 7453250294686092181516) (lf 3473717) (lf 3473717))) (node (node (lf 2080595991) (lf 8043645201829859950636) (lf 127556905418820) (lf 2080595991)) (node (lf 1646665) (lf 1026940568922259546) (lf 1646665) (lf 1646665)) (node (lf 7315742821) (lf 1130514569895690302) (lf 7315742821) (lf 7315742821)) (node (lf 3211615) (lf 8781505944386189901844) (lf 3211615) (lf 3211615))) (node (node (lf 10847144912192706764806) (lf 1008916274136809524) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6375989323) (lf 138004279656456) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 630578720528236552) (lf 16712130791) (lf 16712130791)) (node (lf 12214255623) (lf 909809594007109654) (lf 12214255623) (lf 12214255623)))))) (node (node (node (node (node (lf 286725) (lf 13690830859) (lf 127553415872534) (lf 286725)) (node (lf 126456052375714) (lf 1008918473160097844) (lf 126456052375714) (lf 126456052375714)) (node (lf 1712209) (lf 666609718919331852) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 5903624711100845686792) (lf 2023607) (lf 2023607))) (node (node (lf 94568470126724) (lf 105563585773596) (lf 7674755349754201849888) (lf 94568470126724)) (node (lf 12550824099) (lf 9150593966940080570422) (lf 12550824099) (lf 12550824099)) (node (lf 52232909905947) (lf 134705744887830) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326221) (lf 936823494653018120) (lf 3326221) (lf 3326221))) (node (node (lf 10805764233) (lf 1035930175722176552) (lf 8781587019075087368230) (lf 10805764233)) (node (lf 1432179870104207390) (lf 1116998268758081600) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 7181459523) (lf 101166210834470) (lf 7181459523) (lf 7181459523)) (node (lf 3424567) (lf 936849886958714892) (lf 3424567) (lf 3424567))) (node (node (lf 6375858207) (lf 7822320301741961707564) (lf 130849266401348) (lf 6375858207)) (node (lf 44535120453641) (lf 136354072559706) (lf 44535120453641) (lf 44535120453641)) (node (lf 892973) (lf 138004280098878) (lf 892973) (lf 892973)) (node (lf 3408225) (lf 7674737328758622568468) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597587) (lf 864776894657396764) (lf 8781397861293667696666) (lf 1597587)) (node (lf 102266125508770) (lf 1026943867054456884) (lf 102266125508770) (lf 102266125508770)) (node (lf 1728595) (lf 909804098395127820) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 6051225685288554807304) (lf 2056379) (lf 2056379))) (node (node (lf 5435957257) (lf 981870487788011548) (lf 101166076330020) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 105565599039546) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956382669815962) (lf 137999044771866) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293463) (lf 999873890375893000) (lf 3293463) (lf 3293463))) (node (node (lf 50029725442067) (lf 1008918473160097832) (lf 127554758049834) (lf 50029725442067)) (node (lf 9445602264933595545760) (lf 1117002666804592712) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099008067021611234) (lf 134705745018918) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3506497) (lf 1071933684510818316) (lf 3506497) (lf 3506497))) (node (node (lf 123708011454621) (lf 116559775957036) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829174317131) (lf 16643981418) (lf 58829174317131) (lf 58829174317131)) (node (lf 909393) (lf 138004682096708) (lf 909393) (lf 909393)) (node (lf 3391851) (lf 7453178242589612261398) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074084997) (lf 819740897712701468) (lf 7674755346455666966554) (lf 11074084997)) (node (lf 130303739076749) (lf 837769593363054646) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369477) (lf 1103473178103300116) (lf 48933972369477) (lf 48933972369477)) (node (lf 1810621) (lf 720650713075810312) (lf 1810621) (lf 1810621))) (node (node (lf 14161240211) (lf 864785690750451752) (lf 999889283538681892) (lf 14161240211)) (node (lf 12953526455) (lf 123157785346106) (lf 12953526455) (lf 12953526455)) (node (lf 1576312652513787934) (lf 909815093914058784) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3293473) (lf 8191020978444014092300) (lf 3293473) (lf 3293473))) (node (node (lf 119859250946194) (lf 15033172008) (lf 114361558040656) (lf 119859250946194)) (node (lf 1017928978064261315) (lf 1035940071595622476) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 128108608413863) (lf 134705745051690) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244363) (lf 693635712381304852) (lf 3244363) (lf 3244363))) (node (node (lf 12013854883) (lf 900819985864507444) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 1130488177992351752) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 1130534361910591562) (lf 2056437) (lf 2056437)) (node (lf 3408249) (lf 828753600967917590) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13422895236) (lf 7084387479601361141788) (lf 1044926383752790048) (lf 13422895236)) (node (lf 368681) (lf 8265060179407863906358) (lf 368681) (lf 368681)) (node (lf 16577519767) (lf 1103469879702585366) (lf 16577519767) (lf 16577519767)) (node (lf 3449251) (lf 765686709349597192) (lf 3449251) (lf 3449251))) (node (node (lf 14295474325) (lf 123151745187880) (lf 7674701309857208188966) (lf 14295474325)) (node (lf 9224227824150620029098) (lf 116561118134336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025113761) (lf 134702523777060) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 7453205258689818394636) (lf 3309867) (lf 3309867))) (node (node (lf 121506840682637) (lf 7822239236948668891180) (lf 8191291221909447508030) (lf 121506840682637)) (node (lf 1630279) (lf 9150611997831264501844) (lf 1630279) (lf 1630279)) (node (lf 61030211084363) (lf 138003608961118) (lf 61030211084363) (lf 61030211084363)) (node (lf 3178841) (lf 7453250299084138692628) (lf 3178841) (lf 3178841))) (node (node (lf 125905692565667) (lf 954868679756480564) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970472298815690) (lf 909801899371872264) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 991349) (lf 138004683096174) (lf 991349) (lf 991349)) (node (lf 85764591550471) (lf 7453340372176197894166) (lf 85764591550471) (lf 85764591550471))))) (node (node (node (node (lf 548871) (lf 15033171979) (lf 720660608680460314) (lf 548871)) (node (lf 2751766537) (lf 13690830900) (lf 2751766537) (lf 2751766537)) (node (lf 6510223439) (lf 693631316683603980) (lf 6510223439) (lf 6510223439)) (node (lf 1693419988264583256) (lf 666607517547266056) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 918828892453707908) (lf 109961632350236) (lf 1044949473497317408) (lf 918828892453707908)) (node (lf 1387172460461703204) (lf 126456051843126) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12765696389844703002650) (lf 1130493676758532122) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260687) (lf 1071931485487398920) (lf 3260687) (lf 3260687))) (node (node (lf 12416458901) (lf 954868679756480552) (lf 909828291207708714) (lf 12416458901)) (node (lf 12953575607) (lf 9150503904843137646664) (lf 12953575607) (lf 12953575607)) (node (lf 15369789603) (lf 134701315031078) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 855760900920426508) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293663) (lf 9150485875051465343020) (lf 1071965570348023878) (lf 53330676293663)) (node (lf 48933166948361) (lf 125359358771296) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676941) (lf 134703730999364) (lf 15906676941) (lf 15906676941)) (node (lf 3539297) (lf 8781559987581718446100) (lf 3539297) (lf 3539297)))) (node (node (node (lf 872488965) (lf 1008892084880736284) (lf 765696604954247194) (lf 872488965)) (node (lf 7315234859) (lf 125351439925300) (lf 7315234859) (lf 7315234859)) (node (lf 6107586627) (lf 1130517865075179532) (lf 6107586627) (lf 6107586627)) (node (lf 2056429) (lf 693629113969360904) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 1008892085552283676) (lf 855774095059959844) (lf 1204243)) (node (lf 101717107957927) (lf 918836585679126586) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 1130534358689366042) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 5682263784414951669772) (lf 3244315) (lf 3244315))) (node (node (lf 85232590831888008332066826) (lf 981901273039798312) (lf 104465953390654) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 954875278302806092) (lf 1597507) (lf 1597507)) (node (lf 1099008067021611172) (lf 138001058709546) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3195205) (lf 6124994653782087483412) (lf 3195205) (lf 3195205))) (node (node (lf 2617548835) (lf 1008900881645305900) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 138002266234954) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 134703462678598) (lf 1007735) (lf 1007735)) (node (lf 3285391) (lf 7010483406417541988374) (lf 3285391) (lf 3285391)))) (node (node (node (lf 738671712145571973) (lf 85769020932124) (lf 936833390794637338) (lf 738671712145571973)) (node (lf 1062952877763674252) (lf 7527136373262611120182) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544308436063486623764) (lf 138001058529300) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248821441) (lf 7453223270889304653832) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801122323) (lf 1026915279751708712) (lf 7674611237864660615206) (lf 46732801122323)) (node (lf 1531963) (lf 12483117114) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 87968782680096) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 6272568601973985820684) (lf 3227941) (lf 3227941))) (node (node (lf 15944730714125) (lf 15435874344) (lf 122058139484248) (lf 15944730714125)) (node (lf 46734412128323) (lf 136353133035596) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870068535266394310) (lf 16443179076) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490125) (lf 7453205263087864905748) (lf 3490125) (lf 3490125))) (node (node (lf 8338730055520019054755) (lf 1008906378532012084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928820162629) (lf 1130493675550572552) (lf 59928820162629) (lf 59928820162629)) (node (lf 2056439) (lf 1103503968455868496) (lf 2056439) (lf 2056439)) (node (lf 3506553) (lf 8781397859094644441110) (lf 3506553) (lf 3506553)))) (node (node (node (lf 614411) (lf 8043618171436002656284) (lf 936849888300892192) (lf 614411)) (node (lf 4362412049) (lf 8043735279319965663286) (lf 4362412049) (lf 4362412049)) (node (lf 135254024700054) (lf 1103473178237517846) (lf 135254024700054) (lf 135254024700054)) (node (lf 3383707) (lf 909828288926007304) (lf 3383707) (lf 3383707))) (node (node (lf 10256632915856606773254) (lf 864791188308672552) (lf 909818389160558630) (lf 10256632915856606773254)) (node (lf 12953559227) (lf 9150566950839874437184) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564942032) (lf 1103490771363348516) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211569) (lf 738667310608580620) (lf 3211569) (lf 3211569))) (node (node (lf 8117414157133615939724) (lf 100067101294636) (lf 1071961172301512766) (lf 8117414157133615939724)) (node (lf 12027736542807803314182) (lf 1117009263874359380) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030076801067) (lf 138004682702958) (lf 61030076801067) (lf 61030076801067)) (node (lf 3342681) (lf 8781415872393642328084) (lf 3342681) (lf 3342681))) (node (node (lf 1026915284114751620) (lf 1035933474257109044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097464460) (lf 1103496267042521096) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2040053) (lf 5903588682303826657288) (lf 2040053) (lf 2040053)) (node (lf 1008892084880637963) (lf 1044939577221431318) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 286739) (lf 15435874315) (lf 7674584209669826576410) (lf 286739)) (node (lf 58826892337187) (lf 1117009263874179124) (lf 58826892337187) (lf 58826892337187)) (node (lf 6510223433) (lf 1130493675819008012) (lf 6510223433) (lf 6510223433)) (node (lf 1153058410315284712) (lf 5903633718300100444168) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 647199) (lf 112160655638556) (lf 7453232293481722200100) (lf 647199)) (node (lf 1499191) (lf 7527136375461634375738) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 138001058578458) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195157) (lf 7674755336560062316552) (lf 3195157) (lf 3195157))) (node (node (lf 87970997764232) (lf 1035933474257109032) (lf 909820588183814186) (lf 87970997764232)) (node (lf 4362592289) (lf 116561655005256) (lf 4362592289) (lf 4362592289)) (node (lf 1876069) (lf 1103492970520854566) (lf 1876069) (lf 1876069)) (node (lf 3211583) (lf 127552744620044) (lf 3211583) (lf 3211583))) (node (node (lf 10625612834976808796176) (lf 8412634126500250615852) (lf 127556905533514) (lf 10625612834976808796176)) (node (lf 128106595147913) (lf 136354475212896) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 138002668585028) (lf 1957999) (lf 1957999)) (node (lf 3457381) (lf 8781587009179482718228) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409392645) (lf 1116978477548240924) (lf 7453340374375221149722) (lf 1409392645)) (node (lf 7315234829) (lf 136347495776308) (lf 7315234829) (lf 7315234829)) (node (lf 14295916739) (lf 1103512759985618956) (lf 14295916739) (lf 14295916739)) (node (lf 2105581) (lf 1044919785072312328) (lf 2105581) (lf 2105581))) (node (node (lf 5570256915) (lf 125354795368476) (lf 936838887815807012) (lf 5570256915)) (node (lf 135802102669479) (lf 9150539925943575281722) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804045) (lf 1130496975696117792) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 6272559594774731063308) (lf 3391773) (lf 3391773))) (node (node (lf 102814874558611) (lf 1117009263874179112) (lf 909835988728627270) (lf 102814874558611)) (node (lf 5033746499) (lf 981896876067078220) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780391) (lf 1130512369530224682) (lf 65428391780391) (lf 65428391780391)) (node (lf 3162439) (lf 7453160227091591118868) (lf 3162439) (lf 3162439))) (node (node (lf 2886000675) (lf 9150611975841031946284) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 1130480481410842632) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007715) (lf 1103512763877933126) (lf 1007715) (lf 1007715)) (node (lf 3457393) (lf 1044923084546768918) (lf 3457393) (lf 3457393)))) (node (node (node (lf 581639) (lf 7527091322972686172188) (lf 1071941381092212762) (lf 581639)) (node (lf 1564843) (lf 7822320307239519846454) (lf 1564843) (lf 1564843)) (node (lf 1098999269653364884) (lf 1103496267847827476) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195139) (lf 8781388844198808289288) (lf 3195139) (lf 3195139))) (node (node (lf 46732801122309) (lf 11543085096) (lf 891813892429758502) (lf 46732801122309)) (node (lf 11585104751532957909034) (lf 8265060184905422045248) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332287299617) (lf 1130525562998865952) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 8781325796003048243212) (lf 3260711) (lf 3260711))) (node (node (lf 1279038238836817932) (lf 864785690750517292) (lf 127556100063294) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 981901274113589332) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835916005) (lf 134703731900490) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260753) (lf 7674584206371291693076) (lf 3260753) (lf 3260753))) (node (node (lf 29140078370853) (lf 1116992771199516724) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249124497688531386380) (lf 134702523547656) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056419) (lf 1130534362313244752) (lf 2056419) (lf 2056419)) (node (lf 3375485) (lf 765694405930991638) (lf 3375485) (lf 3375485)))) (node (node (node (lf 81000833945388945089052676) (lf 102265050841116) (lf 855771896036704288) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 954863183674900534) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 1103486372377247766) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 1071957875511640072) (lf 3260681) (lf 3260681))) (node (node (lf 10256632915856606773254) (lf 1008906378532012072) (lf 7453376409769309945894) (lf 10256632915856606773254)) (node (lf 12953559197) (lf 1008911876761583680) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564843680) (lf 1103496268921569316) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375413) (lf 7674593209172499939340) (lf 3375413) (lf 3375413))) (node (node (lf 2214846487) (lf 8043618180232095678508) (lf 108857557303364) (lf 2214846487)) (node (lf 15503794375) (lf 1008926170412744794) (lf 15503794375) (lf 15503794375)) (node (lf 109412288167125515646877738) (lf 909831586185822270) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3473755) (lf 7453340371076686266388) (lf 3473755) (lf 3473755))) (node (node (lf 56628540153895) (lf 918844280247222324) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 137997836812296) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 630578719186059272) (lf 8121147495) (lf 8121147495)) (node (lf 425991) (lf 127553415708694) (lf 425991) (lf 425991))))) (node (node (node (node (lf 1204357) (lf 774704900767809564) (lf 828753601236353050) (lf 1204357)) (node (lf 10994736881380184383498) (lf 1035947767908483124) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 123159329734856) (lf 134702523580428) (lf 123159329734856) (lf 123159329734856)) (node (lf 1007723) (lf 7453160220494521352200) (lf 1007723) (lf 1007723))) (node (node (lf 139277) (lf 954848890023739420) (lf 7453250307880231714852) (lf 139277)) (node (lf 34638307581975) (lf 8412580091001303466042) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 909811794976522266) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162391) (lf 936823495189987336) (lf 3162391) (lf 3162391))) (node (node (lf 101165808386184) (lf 954873077803057192) (lf 8781559999676346351658) (lf 101165808386184)) (node (lf 141300197744825) (lf 123158724870216) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076771388835266596) (lf 1130517866820010022) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 1044946173620207628) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225552) (lf 8265096202707324796972) (lf 1071984268622544976) (lf 10625756967207516225552)) (node (lf 127556839325832) (lf 15301689444) (lf 127556839325832) (lf 127556839325832)) (node (lf 61030076833871) (lf 138003608223812) (lf 61030076833871) (lf 61030076833871)) (node (lf 3408231) (lf 1071984264596013076) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630683653) (lf 7084324429206577840156) (lf 909811792090791962) (lf 4630683653)) (node (lf 130303739125925) (lf 7379535399074901999670) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728659) (lf 675621316220600340) (lf 1728659) (lf 1728659)) (node (lf 2007261) (lf 7010483398720960593928) (lf 2007261) (lf 2007261))) (node (node (lf 14161191059) (lf 1116978477548781596) (lf 909817290588504100) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 9150566947541339553850) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034767) (lf 134700912377888) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178785) (lf 7305577262904345001996) (lf 3178785) (lf 3178785))) (node (node (lf 102265051635858) (lf 119853881704488) (lf 111063023157322) (lf 102265051635858)) (node (lf 14161600707) (lf 123158993305676) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 1130514568553513002) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293511) (lf 8781325800401094754324) (lf 3293511) (lf 3293511))) (node (node (lf 11208532131) (lf 1116987273641803820) (lf 11208532131) (lf 11208532131)) (node (lf 119860459299010) (lf 1103464381204840456) (lf 119860459299010) (lf 119860459299010)) (node (lf 811059) (lf 1130517869235929162) (lf 811059) (lf 811059)) (node (lf 3424627) (lf 7674584207470803320854) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79791760605864921497911300) (lf 8486322014807327686684) (lf 738678305724858400) (lf 79791760605864921497911300)) (node (lf 1958079) (lf 9150485880549023481910) (lf 1958079) (lf 1958079)) (node (lf 14967005383) (lf 134705744871444) (lf 14967005383) (lf 14967005383)) (node (lf 3293443) (lf 7674593206973476683784) (lf 3293443) (lf 3293443))) (node (node (lf 10182981059645553156100) (lf 109955995041832) (lf 999900283486847014) (lf 10182981059645553156100)) (node (lf 105015911276715) (lf 8412670166292385923136) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401054597152) (lf 1103473179177041956) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162411) (lf 693631314334793740) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 94565113954348) (lf 909831584239665214) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 1008922871877861460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080093924) (lf 138002669437008) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424597) (lf 7010510426915794632724) (lf 3424597) (lf 3424597))) (node (node (lf 55528894341157) (lf 1008908577555300404) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323595) (lf 134699301765128) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859763) (lf 138004682096728) (lf 1859763) (lf 1859763)) (node (lf 3473789) (lf 101165136805910) (lf 3473789) (lf 3473789)))) (node (node (node (lf 95118293049477) (lf 8412580074508629049372) (lf 87966836359200) (lf 95118293049477)) (node (lf 3959873587) (lf 119858981978166) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248486494280) (lf 1130514567211335702) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3195149) (lf 855758701897170952) (lf 3195149) (lf 3195149))) (node (node (lf 12282159251) (lf 864793387331960872) (lf 8781559997477323096102) (lf 12282159251)) (node (lf 35738356244535) (lf 1026926275271098432) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 1130534359360454692) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 765688908372852748) (lf 3506485) (lf 3506485))) (node (node (lf 4228112411) (lf 8412580083304722071596) (lf 114355115524164) (lf 4228112411)) (node (lf 44535120453701) (lf 125358956118106) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742797) (lf 1130517868430622782) (lf 7315742797) (lf 7315742797)) (node (lf 3244383) (lf 909808493555908628) (lf 3244383) (lf 3244383))) (node (node (lf 10847144912192639614982) (lf 109958276907060) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449731147) (lf 1103512759717183496) (lf 7449731147) (lf 7449731147)) (node (lf 2040055) (lf 1044912088490803208) (lf 2040055) (lf 2040055)) (node (lf 864793387331960839) (lf 1044946174291296278) (lf 864793387331960839) (lf 864793387331960839)))))) (node (node (node (node (node (lf 548869) (lf 14227767307) (lf 1071984264730230806) (lf 548869)) (node (lf 2751782949) (lf 1026932871938015284) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412365) (lf 1130484879725854732) (lf 53331750412365) (lf 53331750412365)) (node (lf 2039929) (lf 666607516205088776) (lf 2039929) (lf 2039929))) (node (node (lf 112160656171140) (lf 7822320292945868685340) (lf 909815091565248544) (lf 112160656171140)) (node (lf 12550824083) (lf 123157516910646) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 1071939182538899478) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 74772696825864) (lf 3162383) (lf 3162383))) (node (node (lf 12416458903) (lf 102261695397928) (lf 999890383050309670) (lf 12416458903)) (node (lf 1432179320012849182) (lf 12885770304) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 7181459491) (lf 138001058676774) (lf 7181459491) (lf 7181459491)) (node (lf 3522871) (lf 101164465717260) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 8043681230626878980140) (lf 1044946177512521798) (lf 1318945)) (node (lf 48933166964745) (lf 8486529217773582450784) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693645) (lf 1130534361105285182) (lf 7315693645) (lf 7315693645)) (node (lf 3440993) (lf 7674755343157132083220) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597603) (lf 900805692213231644) (lf 765696603612069914) (lf 1597603)) (node (lf 1417261) (lf 1035951066443415604) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 909804098797781004) (lf 6107603027) (lf 6107603027)) (node (lf 1007725) (lf 6125012661583527231496) (lf 1007725) (lf 1007725))) (node (node (lf 270353) (lf 9150566931048665137180) (lf 127555698196516) (lf 270353)) (node (lf 11437512784544503578646) (lf 7527172404258653405242) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 1130525562596212762) (lf 15101305051) (lf 15101305051)) (node (lf 3326231) (lf 127552476348424) (lf 3326231) (lf 3326231))) (node (node (lf 50031738724379) (lf 1026932871938015272) (lf 1071950177185234986) (lf 50031738724379)) (node (lf 1153027620231151776) (lf 13422641224) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9003074085041039229092) (lf 138004279902246) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522881) (lf 1071984264059142156) (lf 3522881) (lf 3522881))) (node (node (lf 15101075617) (lf 981879283881033772) (lf 15101075617) (lf 15101075617)) (node (lf 58829979623499) (lf 137998776573974) (lf 58829979623499) (lf 58829979623499)) (node (lf 893009) (lf 1130514570432561222) (lf 893009) (lf 893009)) (node (lf 3441003) (lf 693636811892932630) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000375941) (lf 864776894657495068) (lf 909811793030365210) (lf 10000375941)) (node (lf 846771849111306380) (lf 9150422830154240180278) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972369429) (lf 1130494775867523092) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445858999802391134396) (lf 1044923083607244808) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 7748434236364146507923) (lf 900814488306286632) (lf 127554355396644) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 1026922976736215098) (lf 16711622839) (lf 16711622839)) (node (lf 1576312102422429726) (lf 1130514567882424352) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3326241) (lf 1044916486805815308) (lf 3326241) (lf 3326241))) (node (node (lf 1286173) (lf 125351439925288) (lf 999913478834339920) (lf 1286173)) (node (lf 42336097181763) (lf 126457528238156) (lf 42336097181763) (lf 42336097181763)) (node (lf 127008828350631) (lf 138004279935018) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293515) (lf 1044919785877618708) (lf 3293515) (lf 3293515))) (node (node (lf 15235080355) (lf 918834384642424884) (lf 15235080355) (lf 15235080355)) (node (lf 59928551710789) (lf 1103469878763061256) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007267) (lf 134704133767248) (lf 2007267) (lf 2007267)) (node (lf 3424633) (lf 7453232285785140805654) (lf 3424633) (lf 3424633)))) (node (node (node (lf 106507) (lf 7379535384781250838556) (lf 7453250305681208459296) (lf 106507)) (node (lf 4362444817) (lf 8412634131997808754742) (lf 4362444817) (lf 4362444817)) (node (lf 135254830104774) (lf 1130491477466808342) (lf 135254830104774) (lf 135254830104774)) (node (lf 3482023) (lf 8781415865796572561416) (lf 3482023) (lf 3482023))) (node (node (lf 14295408773) (lf 136347495333928) (lf 855775194571587622) (lf 14295408773)) (node (lf 9224227824150620029082) (lf 8265123235300205346880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490593) (lf 138001058660388) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326251) (lf 720652912099065868) (lf 3326251) (lf 3326251))) (node (node (lf 103914386137229) (lf 8412535047308448284716) (lf 1044949475510583358) (lf 103914386137229)) (node (lf 56629748359235) (lf 125358553464916) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030211084331) (lf 16443572408) (lf 61030211084331) (lf 61030211084331)) (node (lf 3211609) (lf 7674611227969055965204) (lf 3211609) (lf 3211609))) (node (node (lf 125905692565637) (lf 981890277923356724) (lf 125905692565637) (lf 125905692565637)) (node (lf 990906280989769868) (lf 1103492968507588616) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 958565) (lf 5460866824533992112136) (lf 958565) (lf 958565)) (node (lf 85764591550475) (lf 7674701301061115166742) (lf 85764591550475) (lf 85764591550475))))) (node (node (node (node (lf 155659) (lf 125351439925255) (lf 6125057707475405668378) (lf 155659)) (node (lf 1333088032240467976) (lf 1008922871206674484) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 53331750395977) (lf 1130488178260787212) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307144792) (lf 1044916486537379848) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 253969) (lf 8412634117704157593628) (lf 127554086961184) (lf 253969)) (node (lf 1387172460461703188) (lf 12214681654) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765696389844702937114) (lf 1130494776270176282) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293455) (lf 7674737322161552801800) (lf 3293455) (lf 3293455))) (node (node (lf 12416360585) (lf 981890277923356712) (lf 936849888971980842) (lf 12416360585)) (node (lf 12819325111) (lf 112163608428616) (lf 12819325111) (lf 12819325111)) (node (lf 15504007363) (lf 137999849914406) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 1044939576550342668) (lf 3506491) (lf 3506491))) (node (node (lf 53328528777233) (lf 109962706092076) (lf 8191291228506517274698) (lf 53328528777233)) (node (lf 48933703852041) (lf 1035951066711900256) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 138002265882692) (lf 15906676909) (lf 15906676909)) (node (lf 3375461) (lf 936830092259754004) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1409359877) (lf 1026906483658653724) (lf 909828290133966874) (lf 1409359877)) (node (lf 24741897609229) (lf 1117018059967332404) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586579) (lf 137998105247756) (lf 6107586579) (lf 6107586579)) (node (lf 2056413) (lf 7453178234893030866952) (lf 2056413) (lf 2056413))) (node (node (lf 1543675923) (lf 123155772080156) (lf 8781505953182282924068) (lf 1543675923)) (node (lf 105015777091751) (lf 112162668904506) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 1103472079396962336) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 5903624713299868942348) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897477251082) (lf 1008922871206674472) (lf 111063023042628) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 9150539935839179931724) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1130507971483648042) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 6272568606372032331796) (lf 3227973) (lf 3227973))) (node (node (lf 2885984291) (lf 9150593961442522431532) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 138003608412254) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 138001997561926) (lf 974947) (lf 974947)) (node (lf 3375473) (lf 7453205264187376533526) (lf 3375473) (lf 3375473)))) (node (node (node (lf 73735) (lf 10469408796) (lf 8781587012478017601562) (lf 73735)) (node (lf 8707709974640019669132) (lf 7822284278442500816950) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308434414017740820) (lf 1130507970007253012) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303889002688) (lf 7674584199774221926408) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 29139004465157) (lf 1035922479140667432) (lf 765703202024013862) (lf 29139004465157)) (node (lf 34638576115739) (lf 136351925076026) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690018385) (lf 134700912541728) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 7010438364923710062604) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 868392) (lf 909831583300091966) (lf 18143888187405)) (node (lf 55531042021443) (lf 8265123246295321624660) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394278) (lf 134703463465030) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 7674566191972782178324) (lf 3178833) (lf 3178833))) (node (node (lf 1351717) (lf 1026920777309929524) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1103473177297993736) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 1130525566220091472) (lf 2023651) (lf 2023651)) (node (lf 3539321) (lf 765694404588814358) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1155085) (lf 8264979100320919928860) (lf 101165807894560) (lf 1155085)) (node (lf 532521) (lf 8265096208204882935862) (lf 532521) (lf 532521)) (node (lf 135254830006422) (lf 1130494776001740822) (lf 135254830006422) (lf 135254830006422)) (node (lf 3178761) (lf 936849886690279432) (lf 3178761) (lf 3178761))) (node (node (lf 1252017190627065862) (lf 918834384642424872) (lf 936839987327434790) (lf 1252017190627065862)) (node (lf 12685107373) (lf 119859653066816) (lf 12685107373) (lf 12685107373)) (node (lf 1013431976714698912) (lf 1130512369127571492) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244337) (lf 1044925282898968588) (lf 3244337) (lf 3244337))) (node (node (lf 8117414155484147122316) (lf 7084387488397454164012) (lf 8781650082664010203198) (lf 8117414155484147122316)) (node (lf 12027736546106405347334) (lf 14227947604) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076604459) (lf 138001460527166) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359067) (lf 909828289731313684) (lf 3359067) (lf 3359067))) (node (node (lf 125355399856260) (lf 105560230330420) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472298815628) (lf 936823497538797576) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 2007269) (lf 6124949611188743929864) (lf 2007269) (lf 2007269)) (node (lf 85769020735499) (lf 8781505945485701529622) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 548883) (lf 868363) (lf 738675007189975066) (lf 548883)) (node (lf 58827831877675) (lf 14227767348) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553310987325458780586000) (lf 1103473177566429196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058410315284664) (lf 6051207670890045292552) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9961593097067841011718) (lf 8265096193911231774748) (lf 7674593222366639472676) (lf 9961593097067841011718)) (node (lf 34638307680295) (lf 7822284280641524072506) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245066955) (lf 1130507970409906202) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 909801897425715208) (lf 3227925) (lf 3227925))) (node (node (lf 101165808402580) (lf 105560230330408) (lf 7674755355251759988778) (lf 101165808402580)) (node (lf 175926223028256) (lf 8265123239698251857992) (lf 175926223028256) (lf 175926223028256)) (node (lf 59930162274341) (lf 1130514568285077542) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244351) (lf 7453376395475658784780) (lf 3244351) (lf 3244351))) (node (node (lf 10625756950164884652048) (lf 918828889097732140) (lf 1071967769371279434) (lf 10625756950164884652048)) (node (lf 128107132035209) (lf 1035953265735155812) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960551) (lf 16442392644) (lf 7449960551) (lf 7449960551)) (node (lf 3506533) (lf 999880487445659668) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483134469) (lf 10469310492) (lf 855768597501820954) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 868404) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 8781343808202534502408) (lf 2105565) (lf 2105565))) (node (node (lf 10134659219) (lf 1035913683316555804) (lf 127554355232804) (lf 10134659219)) (node (lf 105015642742935) (lf 116560715481146) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 134702523744288) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 828743704692031500) (lf 3440925) (lf 3440925))) (node (node (lf 120407060603027) (lf 14227767336) (lf 936857586492899398) (lf 120407060603027)) (node (lf 5570617411) (lf 119860458373196) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 909820591069544490) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 7674521155976508391444) (lf 3211591) (lf 3211591))) (node (node (lf 3422871587) (lf 125355869110316) (lf 3422871587) (lf 3422871587)) (node (lf 119860459299010) (lf 1103463281693196296) (lf 119860459299010) (lf 119860459299010)) (node (lf 1007699) (lf 1130534361642156102) (lf 1007699) (lf 1007699)) (node (lf 3482023) (lf 8781370837496880168982) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 8043600157037493141532) (lf 738678304382681120) (lf 1122313)) (node (lf 1958059) (lf 8043681236124437119030) (lf 1958059) (lf 1958059)) (node (lf 134154714497172) (lf 1130517865612050452) (lf 134154714497172) (lf 134154714497172)) (node (lf 3227907) (lf 828753600028393480) (lf 3227907) (lf 3227907))) (node (node (lf 10182836931262867980292) (lf 100059182432296) (lf 909828290939273254) (lf 10182836931262867980292)) (node (lf 11585104751532957909018) (lf 8486421113790339317824) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457315920) (lf 134705744969760) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309863) (lf 6125012663782550487052) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305586188) (lf 918828887084269612) (lf 7453376422963449479230) (lf 1279039888305586188)) (node (lf 55531042086981) (lf 119860995244116) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608659657) (lf 111063023444042) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342673) (lf 738671708655091732) (lf 3342673) (lf 3342673))) (node (node (lf 55528357437477) (lf 12214255668) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124496039062568972) (lf 138001058430984) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056403) (lf 134705073340504) (lf 2056403) (lf 2056403)) (node (lf 3391869) (lf 8781415873493153955862) (lf 3391869) (lf 3391869)))) (node (node (node (lf 81000834017446539126980612) (lf 7379562406379015110684) (lf 1044939577892519968) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 9150539923744552026166) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 1130507970141470742) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 855758700554993672) (lf 3293449) (lf 3293449))) (node (node (lf 12282159251) (lf 100062672109608) (lf 7674755353052736733222) (lf 12282159251)) (node (lf 12684992669) (lf 9150593972437638709312) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214430625952) (lf 134701180977188) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3391797) (lf 747674509863337996) (lf 3391797) (lf 3391797))) (node (node (lf 4228128799) (lf 837764095804915756) (lf 127556636950596) (lf 4228128799)) (node (lf 15503777987) (lf 9150593986731289870426) (lf 15503777987) (lf 15503777987)) (node (lf 1941613) (lf 1103492972131467326) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 7674701299961603538964) (lf 3490139) (lf 3490139))) (node (node (lf 10846928731713944436742) (lf 954873077803057204) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7449747535) (lf 1130525561388253192) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 7453115184498247565320) (lf 8121147447) (lf 8121147447)) (node (lf 918834384642424839) (lf 1071939182068793366) (lf 918834384642424839) (lf 918834384642424839))))) (node (node (node (node (lf 1335429) (lf 85765396955164) (lf 7453232287984164061210) (lf 1335429)) (node (lf 10994736881380117200906) (lf 119853881704500) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14027423944) (lf 1130507969470382092) (lf 14027423944) (lf 14027423944)) (node (lf 1007707) (lf 7674521149379438624776) (lf 1007707) (lf 1007707))) (node (node (lf 5435957261) (lf 9150539909450900865052) (lf 1044928583044513828) (lf 5435957261)) (node (lf 65425170161703) (lf 8486367067296275890234) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224371956933029675162) (lf 909811795379175450) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211543) (lf 8191291192222633558024) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 1026930672914726952) (lf 936842186887659562) (lf 1269787)) (node (lf 141300197744801) (lf 9150611991234194735176) (lf 141300197744801) (lf 141300197744801)) (node (lf 13134604257418382180388) (lf 134701315194918) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375425) (lf 936825694213242892) (lf 3375425) (lf 3375425))) (node (node (lf 10625756967207516209168) (lf 8412670155297269645356) (lf 1071978764487606360) (lf 10625756967207516209168)) (node (lf 127557309112456) (lf 136354743648356) (lf 127557309112456) (lf 127557309112456)) (node (lf 1958118) (lf 16443572292) (lf 1958118) (lf 1958118)) (node (lf 3424615) (lf 5903651740395191353366) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630814725) (lf 7379472334386467536924) (lf 936833390257668122) (lf 4630814725)) (node (lf 103915460059277) (lf 8043618185729653817398) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569923) (lf 1130485979774369812) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 720650711733633032) (lf 2007229) (lf 2007229))) (node (node (lf 10403111059) (lf 10469851164) (lf 936838888352776228) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 119859250413626) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034719) (lf 137999447261216) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211553) (lf 7453151215494289850380) (lf 3211553) (lf 3211553))) (node (node (lf 119857237680274) (lf 1117012562409111592) (lf 999910180299456586) (lf 119857237680274)) (node (lf 15235342531) (lf 1026932872340865100) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 1130517867088445482) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342663) (lf 6272586620770541846548) (lf 3342663) (lf 3342663))) (node (node (lf 11476967587) (lf 11543593004) (lf 11476967587) (lf 11476967587)) (node (lf 14631395522) (lf 675614719150833672) (lf 14631395522) (lf 14631395522)) (node (lf 679987) (lf 138002265997386) (lf 679987) (lf 679987)) (node (lf 3539315) (lf 738672808166719510) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9740205152082650513412) (lf 819740901202378780) (lf 828753601639006240) (lf 9740205152082650513412)) (node (lf 130854635782310) (lf 109963377180726) (lf 130854635782310) (lf 130854635782310)) (node (lf 14161600663) (lf 138004279754772) (lf 14161600663) (lf 14161600663)) (node (lf 3318163) (lf 1044926382142177288) (lf 3318163) (lf 3318163))) (node (node (lf 10537312403) (lf 112155286732840) (lf 127555698212902) (lf 10537312403)) (node (lf 105015911276699) (lf 8486457142587358347328) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025212113) (lf 1130494776941264932) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195179) (lf 8781343810401557757964) (lf 3195179) (lf 3195179))) (node (node (lf 121506572230805) (lf 1116987273641361452) (lf 1044946176975650878) (lf 121506572230805)) (node (lf 97926681115941660810297348) (lf 9150593983432754987092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108541542600) (lf 16443179096) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473749) (lf 7453232284685629177876) (lf 3473749) (lf 3473749))) (node (node (lf 55528894275589) (lf 12482723892) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724082829) (lf 137997836648456) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 134705745477726) (lf 1728691) (lf 1728691)) (node (lf 3506557) (lf 1071957876451164182) (lf 3506557) (lf 3506557)))) (node (node (node (lf 112710479093893) (lf 8486367050803601473564) (lf 127554086797344) (lf 112710479093893)) (node (lf 12550856883) (lf 8412724203990356328502) (lf 12550856883) (lf 12550856883)) (node (lf 1549304248956297288) (lf 1130517865746268182) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3244301) (lf 1044939576281907208) (lf 3244301) (lf 3244301))) (node (node (lf 10805764245) (lf 954865381221548072) (lf 936839987864404006) (lf 10805764245)) (node (lf 35738356244511) (lf 125357211287616) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181492323) (lf 1130496976098770982) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 1044928581433901068) (lf 3522869) (lf 3522869))) (node (node (lf 6375596059) (lf 864785693569187884) (lf 999913472794427460) (lf 6375596059)) (node (lf 48933166964805) (lf 126458467762266) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 138001460691006) (lf 7315742765) (lf 7315742765)) (node (lf 3277151) (lf 936830091722784788) (lf 3277151) (lf 3277151))) (node (node (lf 12282290339) (lf 1117002666804314164) (lf 12282290339) (lf 12282290339)) (node (lf 6375989319) (lf 1130534357481406472) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 8781280757807751200776) (lf 16712130743) (lf 16712130743)) (node (lf 105560230330375) (lf 8781559988681230073878) (lf 105560230330375) (lf 105560230330375)))))))
set_option maxRecDepth 524288 in
private def p39329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14492e524180a200c4050923780b248b604b922d0cdd48ae3d686aea44f189410b890a8a7304242364123824614e4318862d24470954124522180a6189404b922f0d160c4c32c83110da60a540fb42b7852a0c42091c259244e0adc0a39263195a49fc29c823b1a9235b40918cdb063648e4644817b2481048e93f853924462ffc051823b1a9234ac0da8053244e0adc0a39263195a0124043806b044e189491b922106220c4c138922b0dd6375432983df0ca21b746d28dc5043200cc1988123003548ce92786cea4470adc0a39263244632b2913c2b7028e498c65682591a56082c5ff92239ada04440878cdb0292318215bd26117fe491c15b820b244634aa15bd27f2466336c9428cad248e0a549308bff009e14e411d8d492506194c34e86cf246a34ac15b8c89244e4a260bd80eca507491c9308bff0146013c9198cdb0bb217343378059250600bc630810d250f096415f528582b6498a923d23319b618949238310a507013c07f8059005e3182930d23319b604446b652598aae07ba919c623246e029c12c8d2b00a6496414a8d6d056232246ee922701da1a7432986bd032e13342689232a4b30964695925917fe014c0539237030e18941889261062604240ca8c890d7a489c92dc6530d3a03ba92cc2591a56189491083110626496a910d27f0a72082c11d8d49036a0a5492c9220a5031f44367527fa4f614e293ec7d30d5549ee318862d24f3095412651c98782188c8fa83df1b6e36946ea805507e60cbc1be92751bc2132c26691c8a4ef1f4439a527587e601540bf809724e71a2c32c92718e720da2937c6ab24db1f4c34445398a7235b2935c65324d31af40cb5267814e49960ca8097245a1af2931c6250c460502930c6310c56189492fc32b062149760599255812e1a2c67ec6590d4203ba29cc53904aa3524318862f0c4a09646958229045633f461b8049010a051c92a831106260c6c66d925b17fe07a408780230cda05aa92dc20b014e48dc02981950d82196433980590066369292ac2551a9214e41148cfd045630dc024808504b234ac0da829505624954644525980a607dc36786530cde028c91b92590006016292ac04903d2008c3368cad02f602cc92a9259021e2ffa92cc053041603b40fb92578d461eb436a5255995a02cc0bd80530c6218bc630816b02222ffc017820b0146494e076805924a31a74927c7d10cdd493635f924b8fa61a5229cc8d50a720964695820703d633f2924c3c10759491e18d8d6ca48b1f8c3dc524387be0eea920d241244f02b40599226a48301443128311052a096407a8d2b0d4a06d40fb923f8cbe1b5a91ec11117fd1e963ec87a4a4771b5c04b865f0d1d07c63128623246107ae0f5801f03e148e631282b106360c4291bc6250c4605cc0ba8cad2462322291ac1b503ed48ce2658de0a44348846445231817e0512917c271012e1bac916c7d10d0d48ae31180ab04e21bac3298687012e0fc41f987b4a44b011c0424de58c460ffc1fd87b59b6e47d46e2453984b234ac46a820b1bca2ffc6b6922b00ca042429c92248ccf199c3da522b8c5a17542e280450a5548a6010802703d1489e3368caca44b48942ad89c08fab1f5431452258c5a17542e28524976318bc2eb85c508a5210e20283e48cdb189431181448a732ec42eb85cd137e210c4c78557137613fc2fa860b0f8619b43cd853906ca11b2421c623135218944bc8ddd0c5e175c2e28477134a115490380e10286210c0938caca4470abc6b65221856235b2383c5f1096a114a335c66b0e0d487e16b87090cda1f0c30551fda3fa1c2290ec5f10c2d486e0e281c70bc119a633487cca43303ec15f52178bea182290ac12702a1484e3e286f78fb21bda905c62909b6482c3eb5211a3b600a238fc66d0e3e0c5a907c71f0e031f8c380520d8eb6482e3ec8784a413064418b52078be210c425b80e508a947f63f186f4a3bb0a3c37cc62923ba1be2331c3170e42198c3eb91fc8f7b1ef42e0475d8f921d72902c7590edf1f8c3b752038d6e48063e486f88ccb0bd4323442f8c521f543ed866d0cca1dbc3cd87930916146428d85b1066600fc29d81ad085d47fe2c683e4885f109c217835b00361cac3e886508f0f1f1c3e48786a3fb160c31451fb838206fc8f851f985ce09548f851f786760eda8fac33b077d47ce3e886ea85d7189417782eaa3e3189417551ef8bfa1862389c7d10e2547b61798646a3d718041bc51e98e76479e3d686a2a3cb0de42a1c53d0a8617828f1c58123c3179c28f91df8c521e4c8eec7c90fb5476e0e081c30bc111a6300837908d147662fe8614a3af12c41f551d58b9e176c23551d38bf618623bcc7d10ef12a8e25883ee930326041778aa2a3a30e5c03251cf8b22191a8e6c4e50845472e3128acca3930da420b87350fa21d3a237c46f0ba211a2275c62b0c5e13da271c4eb09d2191a26fc4e309be191a8e3cbeb090e2fda8e2c4e50995470e1c98378a3830e4c21151bf89720bdc32351bd8972191a8ddc61f074e15f48dcc48b236f18a43b791b58fc61f528d9c5e50c16146c8d8c7c50f231f643c851af8bae17242c891ad8962191a8d5c61f074e12428d4c0bd018a05aa8d3c5e508f2183a306c5e50bee183221bc435086e00a28d2c62104fa0bf416a51a38b060f4a304c5e50c112cee20884151675) (ReplayFast.packedGroup 6 0x18b497782fb0586094c126535f8cda00740119285044e4c84671c1e918291c26426894f039e044c9428709146e07544df47098c6218b412844098812135a089c94f0c4a2b3451b85eb04ee044c106828c8227186c4a7921f109a015c0898625159a0b145838a3704ee07c4318862d0dea1f8c38482d9042209844df824d26320452089c1f119c6044a385c7d90e154d6e02780a102ea06540769359a5361b02620c7ad0dc521364268c4126b2043464a5359a43e2134620829501f6318c96f805101e61a743e8866f26b62f14652935926bb00cc64c535b821e32529a8c073261b1b943c08682909b487c14a894f0192325442681070222318c5e28ca500a200bc9a88c9703024c3434e87d10cde4d66051805b071a32629a8c2af26a12136318862f019205ac645921f192a0b144a7861b0c4a4d64426888110e20c549778c97040e0abc64753598c5e032490f8c95058a253c2e285d708aa09bc4f780d315c14d5e0d0816aa6ab069c27b53538f8e1c8a9a8c20b191d4d3e1c08c98a68f182c997c6290f8a1f643eb4cfd832a33f436046db8f6e1b6a90fd21f26664cbc17d86310c562a3c1939347243e18c4316934f188207c49428c3f180e0a7462382531892093411589bea69f487c9a39333265e18bc2e285d7034222fc51b8455269b034c5b7534b803a01040b88142a6931eb43465347a43e4ccc99782fb0c6218ac191810d064d19a633487608f0f1e1c26c521fa396487c547534584364d0e67e86e08ee31f643b8533d8722107a90fc27d0c364cf45d285e50bee487a99ec27d146e17ac99e8b07129e186c16b87090fc61bd41648d4b04b228dc683820705194d06076933fa5361b8299ec26f129d1c7e38f8708a67706840a047c78f921f1a99cc68f012d4cde64b81f118ed0c9616283248eb71f643ad53358bd609dc147533386264cb48e551f38dba47cc138532f8c4a4cba998d1c525254b3e0da92cf24694cbe550932d951e0bf4583532b843e1b843e086d326534abc993c52f0b3d4c9613b828ca64735ec1fe8d86a6431894112931f804619b298ec0b902894c66311862526314c6e3118625005a00bc60f8c4f263302e40ae81428d2b1a543e986709887310c46a4d69992215bc6504ce7884e46d2621c25d04b2048c6218d07040e082c6738bd71ad24a8494f51c7a38e2f1298bc3ff07f64bda98ac20d19bd338e05c866c9887338c12e8658981f310c98a8c070292303a98ac14f02963102621cc431916053460852ef8bd64bba989c62505920b1c1885311998e05d463e52ef84ee4bba96fd2df18c605cc633530f996a05cc0ba8c9103e231c2986c0ed016602bc620530b84364c2604b926d0dbd4b8e3e886dc99c7189446a8979040e338c4b6831104fa0b244e089610bca17dc9714ce3858a09bc4c14c1599c6305460d530788020ff41fb8c23251e30a46de8393260b010403253038c4634f48fa8d34a44306d49109227129d4c063e086d2a5ff02cc07a52fd814602745da5239840e082c5e64ce3846208ac6714c598b4a332a2cec625056248e4188831304aa167408492e68b3b07c4946859d196a07c4648810902062f4c6248c5925ba493e36086538f8219ca2cec1f10ca604240818bc50b3a310492792dc8ca70424081859d0ca619bc35e8c5917924b746214c598c4606540ce8149099a316426584d118b5167602986870d9e025c1fe840125ea082c957859d129d4bd63118beb23ea2f8a96ec05304164b7232cc12304b2189497c92e925ea19640f882b12472323c1888cb3062605cc084810317a2311c027814924c9196612c92f525d2048c3118c6f0cb205d40c18cb31a4647142d28d1ca5eb01ac12a8cfea5d3029c97a8cb28cb30964637805102464be404b868b0cb21a8497492fb80a203ba97cc62307fa100497bcd1723ea344a07ac05101e94bd605192f382222f42974c0ad01664ba2978c0ab012d4bbe14691fd05ad4bb63f18708a5d7028c04e928b25562ed2974c66d191d308e31191f50776308c1ef8daaa5cf029c0518bc8a5cb17ac971c28d2426182a970c11117a54b7e0ba817b191530561148c14a5bb00bc02c52db9a2e14dc6d3529da53a01da96cc7d30cf94b5e3118c8f194214dc8fa8c9aa36b170431491b50f714b566d584631b9d4916611846318611e3e2e092450f1d4b4e0248084a5a301ac02981b5255e4b3e10d86d1259b1f4c36f52cb80a64aba964c09700ea4b1e34387d10cf54b1602080849597189456552c38c6218bc082810102d54b06318862f0082010c0b7528f87fa10046d346618e7e025c33086908cbf1b3c36b86530cbe19bc39e928ea57f196495ec68b012d4aee04b86870d16194c32c866f0e724a3e947805ca573025c1b5868b256f1f0439c52b58dae1e0439e52b380a6015468952b199aa48e46b252af836a07e2956c53725514aae3119242a4bf18c431586250bb2173415f925ea5530cd41b852a7a3ea36c2952cc9b23ea3282951c059000603b2950c04523a14a7e2d28d5ca53b19f4376c7d30dd94a6694c8096a5371f0435052998d421f0434540f5812e1a2c32c86a101e94a5e2d28bf08de7197c37952958b4a31fa949c5a519454a460bd817f19054a3e003836aa51b01a40358c90a51702ac0518bf0a50701240f4527f82c24892930c7d10d3949760ed8960a48f)) (q (ReplayFast.packedGroup 6 0x96c0be82cf2522118c12b8cff18e24aee10592b1853a494a948c53524eb0fe49f042cf82fa01a402780970d161f0439c82cf0a6a36760be806908c6095c67f8baf853231c229ac2571a690b3e02793e1066a0da41c382571a810a66059829d01e90a5e311927505320a5c8fa8db1059e2ebc2b58d810a6a4a440b992b08a6b378429a840100d2013c0da853727d915ae5d7806902fa15aa5d7c099014a4f722b5cde10c4647d46d88401009e025c34387d10cf616946e792ab278230c2167d27505323784311829723ea36c420080691a86094c6918537014609546c0817d04a6348c167862323ea36c410592ba859f188c8fa8db10702367214bc0a324ea0a646f08dc1052e360412a8d430ade0b3c29ac2591a450b3e105894e852f49d414c8de1052e094c9e88d42853f087c00a812a852f0a6469192751bc20ff4034817d009e025c34687ad0e3212245d7861b0416168c167830723960a7c14b856b23690b3e2d1806902fa0b3c99585350a6246d29f8c7c10e724ab29f7c53706e14fae137890aa78308ac9e0856ca7d300c402e53e58cb2341a6c3c1231b0d0a662e68623053247d42eb8466a753013c6958db71b4a082c019838100b915b60168076890b165c45d4299890e49d46f2817f00d24ea469e82991af6096405192be8533121c9d48d3d24ea37145d684851bca05fc034804f0c3618941688acd0ace15b405180970d1a1eb438c830706060c546638d590532041c9e753a9a4ea3794034817f009e121c05180970d0e1f4433782531a2e082c6c7803300ba0e346df532b812e1a2c3e086d3247607ec0dc829f0b4646d295fcd170416488293ac069009e188c9d49275257e47d412b8db11a86367401983812656373c9558c310132096c691822b036a082c10c805d278f194c370532b80d2013c05283f304b609746918d81041605f49ef52bfa4ea4ea4034804f1b82096c12e82571a4636046a180a3036a082c0be92bf07524caa95fc04f27d149d6034862302fe121c12d825d04ae49d469793c71af60efc051832d264e4afa93ad275080a095c12d848702fe4ea4034862327d647d41df832d27de028c027859f0a5e4afc9f28d12a57f013c1ff92bf009e1ce4369836b0702343c0da820b03f14fbe243817f00d2013c9ec930319fe34c404c802d07fe082c9f753eb84ae096c0278d3d1a2e4f9610581b50b3e14bc0fc86d30f821b8438b821904d20c0a93ac25b090e05fc034862327ca4fac8fa83bf065a4c9c93a53ef87024f7e9ef8096a4eb05fc03492751a3a36ac6ca820b01460ffc1c092baa4eb05fc034804f014a0fd493a8d13036a4fb6105923aa7d7013c6de8d17014a0fd40da820b27d34c9c91d53e584ae121c9f253e784564e9a9f2d3e526054f161148c42a7534ea49e2825d1b014f1616882571a854ea69e293a904ba4f1a9d4d3c5090e049c0948069009e188c1ff93e9080a09749d493e71af54fa624393c50c5e188c31693e907760efc19683ef00de097493a93a8a7d309746bd53c585a24fa412b93c4a7d30b442438127025201a4027862307fe4f9420282571a7a4f649f3c3bb013200b41e092c8a7cb121c31193e1077e0cb493a93e384ae34fa93ac069014a0e1493a53e184ae34f29efc68b0ca601729eecc312556373a9edcc37255637529d4cd811afa307c24393a8a7b3350c60d8d3f090e4aac69e53d79b6e330494783f70296308a9eac6230c4a4f4e1688abe8d231a4404b53d185a24ed631293b4a79f320c2438c7ca79b32241fe8c7ca7971f0435093bea7934c0c1fe8d488f6b188c3da53c78c4635cc6c091f5090e35ea9e2d303090e350a9e1c3811a61130e26984c2a7830f041dd53bf809e03ba9dec0b701d14eee0898d699ad232b21d9c56f07654ee6311848711514ede329875290cf052c43353b58ade2b321d5c2d1002e006409983ab043d4aee02792baa7670b4455253b186d24d3e1c08da485430cb49a7836885330a8414c91b4a5ff4bfc63853af845a46d29d6c26504d22462947d28f1b6e0fe46e253ab8d0e025a9d4d2ab1af54e9e18a82d112dd4e969468c91036a48ea952c62307f60ffc95253a38c460fec1ff8d7b23ea35ca953d2a71b814e8618a8aeea73f121c5774abb8ade2aea91dd23b03f14e1e31183fd08024e1a3ddc7d90f7617029c4c6230c4a4e2417e8abea73b188c577539b800603ba9ccc0b301dd4e5e0278209006201629cac2d106014e4e32986ee99fb051c67e5391a45a018292dd25b0cdd4e3e0198d6ea71b02849c5c20b24a5311e016802f18324c6462353178c464c5a929c04f25461e0436b81f7002a001492952a3809e19dc35292a29bcb100c6f253898c4629f29c3ccc723ea33029c2c147032d4e0e3d68718a7030fec04b537fa5361ab29bed33315414dee19783f324db006c04b926d0ca94de63c086e4a6ef32b41688d48a6e705f403493728e5f1f043975375837e093239fc71d0e7d4dce180812b0e361e0435852c7a58e025a9b8c04904764dbe0df81e8a6db1a2404b526f85a2025c937812aa6d7051c0ca5369a49e06529b3c04f013201cc02d93658ca619fa9b1c0b301d94d861688218a6bf01ac10c46db8db61f2a99fc0ed267e08729a4d349012d1c2633680b902e1044e51b884d02264a143128acd0e1207c490f935f137e18c42ec85cd0c36) (q (ReplayFast.packedGroup 6 0x13c6858d730416118c63b8d7f02f60e3c9c8483f852e0cdc034804f175620fc12d8d8704b210046bf8c23070e05cc63fc0970d0e1a2c3e887c10cde1ce4565c05b120b001c1b4483f97560d9419b829700d2013c31185d50b9a189441f8d870aa6100421787390f821a2c04b817302522b2c8e28cb30a6e082c4824acb8b9a0d942ea85531a3a14dc5654c238c46308a41fc33719de2eac63f83f9052e188c2658337023e18c4317862d04ba095c6be8d7b1a5e4aac8e283bb183e09340b68cbb0832052c115883e98ff0cdc63f8cef870e09746bf4c7f975601a40278c7f012e1a1c34587d10f8219bc39c8369065a001c19a866100ba082c68b4c7f866e0a5c311817304ba308e6be91c519752eae19b8bab04b629125d5c33710ce29162d28d8690cf0e141f9804f04ba095c6978d0b036a082c41d8369065a0cd43308d7a90771cf43c086d7264e07e2217c40106ca013c217832d066a198496d8cef06dd198631183be885f10045224337814618c431686250cc20844168833707424ec4433842f0c36308c037822b049a25e230dc3f704b61ed2217c623052e0efc8fa8d8b17560cb41dd83c10742084425d8069023e18c4317861b0c5a18946898c7f0b2a10bc6118dab00de08ac8e2824d198205b40a5883a885f082c0da8033009e0e2c02e866f0ce21f443e986cf0dba1cb40fc821f04320d7427f857f085d31fe31191f50742047c318862f0c4a1ed41fb8c231b5601bc8e293d702da21d2433d3b1052e0cdc33082d108020fcc433825b12e3188c1df832d09960eec168821105f618c4315862d0c4a31fc95591c5083209341938d9912e209a45494c7f80d2013c68e8d95036a082c019838100ba19bc3e88651003602c40598c5718fe040c6ae48678c460a5c26583bb00d2047c318862f0c4a36948e493db1baa0e048e2841919b605b443353b18c460a5c19b84cb099a0efc19683bb078247d4330817d00d2013c04b86870d161f443e0867b0e9e1ce49d88d8b00664f24611822b00ed4f261c58416a763013c1b48d99870e0e046cc43378cc20b440be8297009e188c19b84cb099a4a749d88da708c631f405980ef0d3a1f4435e93c904b637141fb8dbd238a331c18a819ca79331f417d85d90b9a189468b82c3053a29229d8c2970cc20cdc94e862309961334168817d00d20ff41f883a92792096c9d88dd50d3a1a8c8e287d10f5a336c35e86e3033a09a410e53c98c46132c17d86310bb2173431586252792118c16193331542069c19353c985f618c4311862b0c4a36ac8e28cc1064e4e6618a8aa0a53b188c26584cd02fa013c1b283f907e64a3c6778dbd238a331c12d8d1704160c54030924f03390cde330817d052e01a402780970d161f043508337253a4f446d38463273231f294ec33700d205f402780970d161f0435082972762096c94e53b1809e4e64375529d852e1984034817d009e025c34587c10d422e9c0da82990dd634865d6859e9a1f4b5463f4bad809e14bc9f646eb9b6e118c644429982fa01a414c43378cc201a40be804f012e1a2c3e087390d121f4c16882970976186c37593d1175a33bc19b836899df0e1c6df43378dbe01a400c8337043e159c8dc46eb8dd633bc12d8dc499df1984034817d009e025c34587c10e721a243e986df0d560eac12d93b08dd7198416886250dd6345c105890a8dd71984034817d009e025c34587c10e721a243e986df0d56084417d83ab04be4c9c1b8466182fa0a5c03486230c4a1bac1d091f507760efc1e080270cc22ebc1298257044a089c67787b51a26362c1fb820b0066308c94e93dc99df188c8fa840107e636949ed93a900664d9403b4baf8c46132c1dd83a105f6047c318862f0c564c0c69883f3070234fc95591c50832306c0b68cb5064e052c18a88768cc3188c1df832d23ea013c330825304ae025c343868b0fa21f043378739275229146778d12948b013c1b48371070214dc68746618c460efc19683a1009e4c0c3308bae8dd705f414b8623059e29143758401251e0fdc1fe93c908c636f412993cd238a4be414e938d198d1bae0be829700d2013c04b868b0f821ce435086eb04a634f4690932b9a6a118c9cc8c709a43094c19a8baf809e4f0c1b446eb948a01a40be804f012e1a2c3e086a1052e2ebc6908ba70dd6369c231829918f91bae14b817d00d2013c04b868b0f821a845d384890dd52e9e0278d1308c64e6463746eb809e025c34587c10da61a1c3e886eb05f617642e6861b0c4a33bc23182c304164f84112822704e24ccc2cb923b03f606dc14e8ba726554f8634587c10da61a1c3e8866f009e009c0d581bf03f207dc297829d06f231ac1bd93e899df1a1c3e886eb0cde189410593dd044e08940df939719dd4f763118271062a169466091c51b553486034817d009e025c34587c10da61ce41b28d211a2e4b6c10581f900320dc2690c069009e025c34587c10e720cd49a78369070e34829a7c335009e025c34587c10e724fba5d7c06902fa013c04b868b0f821ce469e8cff269e34d42318baea69f013c9564a45852e0b3c17d86230bb217343128d491b8a094c695934f251e0fc41d484631baa0b0c64491c5266602cc14e8cdb148a049c9ad534f9a92094c695817d00d2013c04b868b0f821ce49a78db708c60a64644534f866a4d3c0278368859f) (ReplayFast.packedGroup 6 0x188c14b82cf05a2348c105890091130ecc98b820b059e0b4431282970c4624023a1c59d059e0ecc1d58297023e18c4317862307f20ffc3a18d811af6132c61191c525560eec20c816d183e36640a588888e870ecc1ff83f907560a5c168874312e24a723a1c2110c62188c31686251b824aac1268c31045625d22cec2cf07660eac14b86230bb217343128d7d04b60b4468e859d1b5647d46de83fb1a1e4b5414e82c3147d16761d9825b07560fe41ff8dbd12e2373a217d38927390b3e1d983ab052e18c4311862b059e3794217856b08020ff42ce91c51b160c9c9c391f51af6196618a939c8b3b188c953456b8c62188c3158d871a92378412991c51a560c9c66d820b062a243a217c3b31bca0eac3118dd51b9e10041fe8d8b23ea36f2167c3b304ae34bc217930307420fec1678d42885f0ffc93a8baf1a850ece14b83b3085e09642ce8623128110be12e83b387560a5c034804f0c462b2c04b86890fa61aac36f87430cb210bc2b593d51b0e35cc8fa8d7b0ade0ecc1d8801700320f04096821b028e089c115808b183d15ae217865907562b2c034804f012e1a243e987430d0e1f4433d82970c4615ac6be8d8725b635ec95593c1183d15ae217829727a910be32c83ab159601a4027842f04a6025c34687ad0efe1a2c3e086a11a5e34b42b582972656131c55d456b885e094c1d58d3f1a5e19645658069009e025c34687ad0efe1a243e98743052e18c4311862b120a4e249ce8327238a15aa482c25300d20a5415992fe8ad7131c2b5465984b610be21783ab159601a402780970d1a1eb43bf868b0f821a8414b8905174e1962482c2970f6b188c1058940885f0eac3da8acb00d2013c04b868b0f821ce4482842f1a5524161d587b5159617342ea83650aa60a5c3118d5106ca01a402780970d0e1f4433793a88f6b0eac56580690f6a29144828d0a948b01a402780970d121f4c36f86ab052e0b44099812f002a051c10c8227045608a46908cde8f6b1ed41d58acb148a095c9818cff27ae0dec034804f012e1a243e98743052e167c5d6841f00324922565c17d02e6308c8e44a45948a0a5c034804f012e1a243e986ab0dbe2b2c68582d1026604bc00a81470432089c115822919bf30649698cde95971a2c3e086d3009e082c9944a4584ae34bc0be93c327ad219e1e0841e8f6b4f8c1d5c2970c4617642e6862507560fcc1fb83f115961ed430d825d148a47d42318d7b1a2e219c1674a4587ee0fcc1f887b515960a5c31186251a2635cc6d3820b04ae4e445d74867858631f429ac2d1053a28fa1d5c53510ce0eaa2cec20b27c90eae2d285351a8e094c034804f052e1674522817d012e1a243e987430dbe1aac34387d10cde047c1d54d478a6a16746db92f702fa05ec6a391c8a5ef14d452285a50a6a01a402780970d0e1f44337859d0f6a34ac10592f700ba0e3c6ee52f780d2013c04b86890fa61d0c35582970056001c0018005005a0eb409692f7186e0f040a3822701194bde034804f012e1a2c3e086d3052e082c91781f7052a4e221d5c7b51a924ddc1d593b108220eb26dbc5a51b6d14d612e825b0b3a14d40be817b239235cc6a3c46318ed14d603485351a16095c4828d2e8a6b01a4027859d012e1a243e987430dbe1aac34387d10cde0a5c311859f0a6a0b449d88133002e00542088bad075a4bda29ac59d0b3e095c29a853f1a8d24160da8d2090cf1694091459d90ce4f44433859d04a64e6a2cec86700d2013c2ce93d1012d167634587c10e721672433c25d04b624140be8866920b0e14034804f27b6025c34386890d161f443e987c10cde1aac36f873927620b44685820b120a01729edc38504ae4f5e0348cff04164c9c41f53d182fa29129cdc38500d2013c04b86870d121f443e9866f0d561b7c9cd93b105a229129d8c29700d2013c0998003002a01741328218a73716946a4473580ba19bc3e8873506d14e461688900a657013c9954abb8c4618946d88d431bc247d41688abb1b8115ae14b80691bc2350c2b592db1b814b7e9ac819ca5b70cd41d951c982fa05fc6c04daf800a01626c5c62309960a5c08f86310c5e4a3c6d583bb2556471420c816d1b164f5c6d7838d111136560a593b89aa314dc5bf4cef8e6e2eae3e987428b3b013c1c2859c9597188c1fa83f1254d20fe02780970d0e1f44337805d000a48ea32cc4c71a4516761b2836906de0cb419a866125b6371219bc04f15950a5e051829704b20a5c41f83370c4635cc8fa825b264633ba14bcbab107e188c14b84cb099a12ec08f86251b2a16548e49391238a16748fa846325be497c32c8d51270e4f34059938d277e0a5434e83110fa20c4c910c6bd03393546034804f012e1a1c34587d10f8219bc35082550416488402c939b18e116762e685d71a26330423681730b3a35429c8c0690c4634746d58d0f041647d40bd8dbd07fa488412a8d3ea39336542ca883f066e188c6b98cef23ea4c8a6cac3371b0e097414b83370c46132c5d5883f099a01a46858d73184647d4231825702e635ec63b8d2f19de0ea405981b5277e1a7435187d10f5a1af43718197024e087a5d5c3371756096c6c383f704b233ba5d5c33717562912677c83f052e0cdc034804f1ae6118c63b80b302f649525d5c337107e188c12e8d73175647d41f88d7a975720fc14b833700d2)))) (q (q (ReplayFast.packedGroup 6 0x33546e7814b078a21a241fc62b0c5e13cc04986230c4a471c5fb8bf11792134c55c483b821e05aa39ac39500c9186e1e28b368ad74b1c03b4535890e4f3c14e8d22875717642e682c30126188c3128bd117822f6c8e385348543121c9ea42979ad22132089c093179202a45f84093812609643118625054220ec0498297022609546484113852e323c1058623054247d464d83a10756025404780930226013c2ea85cd0c36048c2a992d7244e233c957927b0cbe4aac1c28ca28543024c12a86230c4a0a840a2801d004607c4049861b024615ac942927b19c6310a34cc7ad0d3115ae1d5829702264c3c2b793108757024c05182590756188c312883b0756188c8fa8093052e013c6478c9b041615ac09184010a6e09549d243ab8126096405183ab01260a5c089861b0b32048a30dc25d01250eae0498255075601ac0368d3c87570a5c08980930542095412e8123009e025c34387d10cde31242b792be8543024c12a825d1575024e14b86230c4a024c64b8145004a351c14b809302260a8468582531a5e15bc12d8d86854301b414b8093266e325c3118625028a02e46279263028e028c98d92dd0ce21f4c33e82a1030605d46c08cbb18464a1460f83c500e90a860498297266e325c3118625028a02e462780a325ba19bc3e8869d015a4efa049c2970c46024c8fa861b04a6096c15081770756132c68e81f1195a322c27292928543188c8fa82970c4a337c311862510760a5c027928d195a028c20080970d161f0439c82a10cc1186e311809323ea0a5c027861b011e02543308d1d065a07c464c8c9b191e3664019820b0e69186e311809323ea0a5c30d8c9b1a26028c0f8820b18f1186e04986230c4a186c41dc1450e8700941df461b8ad60e8414b804f195a323c96b84010146082c64c8381107e197c00881f88ad7188c8fa8297009e095c33080250cda326464d8c8f192200cc1c080a30416017433787d10d9e4ca2049c2970226024c2b58253157607c448280930ad6094c55d86230c4a051405c80ad014607c43a1804f00ae25c463e8d3d00d620ec04b861b1bca36f451f8dc092e3024c2b582531576188c3128145017202b405181f1009e015c0368971012e0fec1fe83f11bc2375451fd1c5022925c614b811304a628fa41dd3cb0d1515ae3a18093052e188c41d81f10ad606040bb83ab1912319c8e292948ad7024c3a1883b014607c46a880930e8620ec0f885d90b9a0b0c14b8113174e08444b883fb07fa0ea41f8856b1ba925c6990822700da188c3128145015a498c0a380a303e2013c04b86870d161f443e0867b0cde1a844b88baf188e01cc60c805904764c525d7c06d009e025c34587c10da61a1c3e8867b044e0a5c089820b245e165c9c4923b03f60e9c00281ad053a01dc635823b18112e9e3118625028a02e40569263028e07c45d38bae90770a5c6568ca11936323c03683fd107606041d5846318c520ee051804f012e1a1c3e8866f0416028c14b804f26ba01623a1c093052e044c3a18253157607c4051890510752eb618a819490772aec3118625028a02b40f88365251e0a5c089804f107601b404b8a3f8d161f0435093bf11132224644483b809e34f463e806b24a91d0e04987430b9a07c41b28ca48e870d9494782970c4632b46508c8f0e8605dc1d5933119151d0e03680a3269d024e12d883b052e188c3128ca703e2498c0a281470172095c3a18093030206140bb83ab187e31c4633802f250a47146408c091a1e08ac1c793668e8720ec65381f10146188c31281450172095c056804f190628fc67f8c6f1a2e01ac077869d0d461f443d6866f0d1a1d0c04b4a3f8b3e188c641883b194e07c40518625028a02e412b80ad009e14bc1058d8b255e01ac0da86d7175a1e0433b86a5147e1d0e2ec85cd05860a5c08986310c4618ac1f883a90e8610bc8e28326990720ec6418d130b3e14fc6934c839076329c0f880a304ae082c6c5859f19064ac463e4c79a56231e2641c1b500d6013c2978bad255e0fec36b8c830f020a749514d8ba56231c2653c2971942326c64780a30416329c2318c631a4306049584ca7852e095c64881b500da028c1d58ca7254a348241dc365107607c468e4d519a2e4aec63e4d1d8b9a32962eb846c9893188c31281450172312496e8cfe90770a5c650825b066a0fe414b8c8f0416095c64881b5194a013c1c3883b06d11d0e3a18d1d25ba315a6a3c3bf1af5337e1df8c9b004a0512630c4491b1d2ebe6448c61030200bc4b88ddd0d3a1f4434980d9089236925d3c6230c4a051405681f1052e044c027806d07fa15bc67f8c71053a03b435187ad0d1a025c0508099196a4a1460d4abb852e4eea522c06b01e928fe3da8c7c92e3013c64487b51a5524160c08c8918fa22262b78c708f6b0a740764743852e028404c80a5199630b49428ca2876749dc33743ab8302061464181f1194d0a5e0518296859f041c1614297852e0ecc16783ab024609643da92f887570974167c2970c46189416793d30755167618a8a9887570ecc2ce8de50756188c9918d871b0247d42008d8a8b3b096c1d98095009e1d0c2ce93a31a1636046b9820b08c631dc05993bf0d3a1f44337938f00b116763a1859d059e0a5c31886230bb21734315862505a222248e28327085e2a64161831508c63302444c8890c4a) (q (ReplayFast.packedGroup 6 0x66c0be80690126188c14c8beb1a2e37146638053062a029c3758dc112e201bc265868f0d861eb43469307012d25c666386310c5e30a40b689728dd7331c0be80690c4618946f2809715de2a9434381270fa21af40ca42998c5618c4193819b012618bc311897105321bac5e480411972132c27b83ab01262f242e685d70a711bae0be80690c460c5405386eb1a564be4265868f0d861eb4346809700a24acc2318c6e8dd7029c18a817d00d2188c02986eb07fa086610c80968fd31a3c26546eb80a6029c18a817d00d2188c265868f0d821b0c3e087ad0d421a3404b83f90dd61ed605987b48d1f13340ce4299897605f403486310c5e188c0b684cb099a1a3c6598cdb270e3044029809d012e0a643458c670f82118c39c92ad19811a3e0be8069062a029c54a8c1902961fa43474a9582fa01a4029868f029630dc1fe8299012e302434593f124891a3e311868e92e318ac3188327033625c45d78c2d15562a546914c2d8c5618c419385d90b9a30b466a4aab808218ac3188327185e05f403480a700a60ff404b868b0f821ce43158631064e2a5461883ab155530c61fe8053255a36c2617cde1090e19625d7c0930c462f248e393a092e318ac31883270c5e05b44b88baf0c6218bc0b6897119aa121c9dc8c43021e303a5d7c315152a25cc6184aab8c5618c4193862f09e62aac62c8cda95570c545558a950b4a373a555c6231baa2aac6f0497181262f244b88bf6952b17642e68c2c92eb066c12f49738296221241fc0930c4a2ffc5e98bc90ade0b449cc461b8c362faa0cdc25703350eae1c980648337024c0cd8beb0756186e0888d58875734f416886310c560c9c6638315075514d62ea85cd07260e5c61743ab8c4a2a920cdc61b033614d41d58c470c46471424387fd8222359238cc6310c56044419143ab8c46471404983ab238e041c62145358c4647146a184871886024c970419b82fa01a431886230c561894193819b19fe32cc1688315014e1ff45508a990752121c04b8d2304331a1c26587d1099a48820cdc62b0c620c9c30d86230c4a014c29a84cb099a1c640cd82d112ea010441f8baf19a225cc10c8a9504da242a54ac62515420e9c54a8419197e167c549837f19b214fc66049738bb2173431283f9075225cc6604219836a0b44029817d00d2025c14c86890432319a5d7c625062a2a841d38a95083201924bac0930c4618945e48bf525ce0c545508a99074e0ea454a829908322f045ef8a9308c60dfc5f149739542118c161933284331f4c36f8219044e2eba0cdc623099613343158631064e189465a8d41062a029c41f819b15420e9c1d48a951b3a106469a8d3106fe2a4a41fc5d90b9a10bc07d82c2833705f403485d90b9a049c0cd86c30f5a1a3404b83a925224cb423182c28e33014c0be80690c6218bc3168625049a05b438c82d1036a20fc4b98c11045602744bb821907524c224b9c97305a220fc318862f02da189418a80a7274e2a84432822b0752303c14c8101181125ce049862517924f9c5da471982fa01a43118c1b196a052c04e83150d1f066c44088790d860ea49a4459d8d1a025a29ac0530c5618c4193817d00d218942ce868f12e60b444ba848719aa0c540538aa10752025c34687ad0e324e5429a81091ac925d63158631064e17642e68974985b121c4bacc43120a10ba4b9c06f0c5618c41938405196a4f6432c490582120b0a347c6310c5e18b4312824d02da1a3c168883f090e33549f38c30907f188c3128a9912ea0c541158c108d1f188c60d8cb51a86052c18a848710f1167604986230c4a2f4c5e491c705a2167230dc83f0c361a3c0888d068d1f186c67f82d10c6218bc311862b0c4a0c9c65983151532121c55d8d228c3720fc0be80690c46014c482861b099625cc61682d1036a30fc113821902221b943c0868f1846357261fc1a3258930be2a8859e985b05f40348d3f1a8202ac62749738c4612ec02986310c5e18b4312824d07d6316c1688c2f185a08ac4bb8975074e25ca617c05302fa01a41f88c3f185e02ac04b82990d1630243e08c49248930fe1688c3e98b705f40348c1b1a7e350404e8c4f87e2025c6ce868b1a6a1f04624c335070649c230dc05302fa186c62782d1036a31246e783f100d202ac04b86890fa61aac36f8219044e4b1493f814718b602c40954c4f9892350a30dc6310c5e188c3168625049a0fac30d82d1189e30fc6e7822b090e25d2627cc311893121c623c111188718c42ec85cd0c560aec191842e987f18941e2822b12e5186e3118c1b1a8634fc243861a920b20fc318862f0c4618ac19389051576014c0be8069174e0b440da8c3f0d121f4c35586df0432089c9628baf028e04bc09580b3279d30fe6118ccb1b9e029c9c04c2387e24bc25d7d2c325892e9e315862f09e6188c65a8d431a7e0c54555c48709a62b9a482c62b0c620c9c31786230c5a0fac0b68abb0c6218b4126862f0c4618ac31284f3174e0b44482848710da2aac55c8a9912ea01c40c88c10974f18ac31784f3183632d46a18d3f078a0c542698ad4907f05f4034809317a22fc45e9805301560fc416881b5012e1a243e986ab0dbe0864113822b04522ed45e68049107e49fc5dc80850162051c095483f85a218bc311862b107e2aee27b84ca947f15bc9be49719b2a2ed2482c6251862) (ReplayFast.packedGroup 6 0x18ac3188323085e188c942862f0c5a175c14b82a107d64714235442f833603bc0f886230c4a051405c81168433019c04e8231006e01ca077c19b012603bc0888beb17b601b49318159028e4a140f880930c462f0497e8bb5177201440c08035043201cc33e87d30d12308c04b8bf107f647145fb42198126089c115932117a503be10c80ef1afe066c08f93371976029c6bd806d01262f6c29a817500a2498c0a384551afa01941c9837b0d1e35bc6b98097066249ca077c19b012603bc5f58cc7021e029c18a81f118fa314c0578051198e4c442e240ef8432066c3158631064e094c21786870302014429a86230c4a0514056806506f61a3c34580ef0d461eb4346873b12e20e4c65f8cc106620da2347c25b0d1e0e4c947468b8336498c0a386870302014403680a7062a4992343c06d0c5618c4193819b03e2319c18a8687107e096c9e6468784a61ffc12d8888885f07c404992e717822f240c08315085e2ee4057809303e22f0402885c599fa498a217c09317a618c43169319176a093411589828433066c0f8811f012610bc99b8bdb1af614d493185d71afe32ec0498bdb02ea08642e6814700ca11542618d7c88ab029c0368c2309aa49ac343442f833607c42ec85cd058618ac3188327012618bc2e285d7085e2fac68b8cc718fa043c14e831518a611546df8c61149d10be0cd81f10bb21734161862b0c620c9c217811f243e0ea438c85350b8a019434583970c2a0b2a345c1f1043201b441f818112e207c410c86230c4a498c0a28147015a1a2a4b8c06d1846025c0538cca8d170604343868b0fa21f0435e86a101da0a7465992e9175920fe0f88c6702ee029c18a80970d0e1f4435e8195028e498a38cc42f023e487c1d4806d03e2086404986230c4a2f449738bc117920a740c08315012e1a1c34587d10f821af435086eb177202e49b581428dd702bc07642a1854210ba14bc29718e51b5e0498bd68cb334b42b78d6c8a6b010c318862f0c4618949a544c3872611b2167c73508d90a861d38a6a852f0a74683421980a2014c637419b8432066c129825b052d08661508d4b0542130c10c42a1854208640cd85d90b9a14d432c8111020a0af412d82cf1ad9196610c87190a6b08640cd825304b6024c3118bff147e25d2167c9711ab10a860cd82190126094c5e981111a5908660cd8253012618c4316821917b635ec697825b1b0e15bc15082cf00ca010c02280412582092460a8c0f10810b3e0498bdb072e3612150c2190336096c16742198c5618c4193819b04a6189410c8cc71a7a0c549d942198c5618c4193819b0a6a1b5c150821905a219641d5819b0c5618c419385350dae0a8410c82d10cb21bac29a82d10cb2094c318862f0b8a17542e6862d0bae01941cb85250ffa0924962816b1077040423647fd837a07ba39cc0f7018d1bae31882530c5a093416885c50baa01941cb85250dd64ed4318862d049a189466d8c15274d1bae0de81ec843318ac318832704a6352465a831504320e4c9828739196908661298cb5062a1bac6a180a707fa05f494686231a6a015410c47398c6218bc0b6897318351bae311939e8d1f0fc41fe8dd48543066c3158631064e094c36b82a10c5e188c55d42a1974e0a841688cd5062a1a3a36bc25b0335196631786230c5a189402180412582303c1f6886d10e20e9c434453584a6096c41f429986ea11b2112c0970d1a1eb43bf84c0833708940cd8c95012604445e242258336323c0298ca100da325c42686310c5618941938c8b02ee0c540538535052e32b41fe8659053248bc1138597044a06ac91d4659a52632b229acc97191e213429a83a90cb114d6053817700a601b404b868b0f821ce42cf8cab0a5e14fc9548c9a8533024c5e28207191a4a84655419b83360a646a584c3812604445ed4299833635ec0348cbb02e60a649918d851a9632ec0538d0b00a6025c34487d30dbe361c0498bdb059e14d42618d2e8a6b024c5ed86310c5e06d42b7821b044e08ac60f883b2589130e318862d0c4a0e5c9508065003e01041288224859f361c2d28d7c853332ec685809317b60a6416785350dd61fa467481ad09860fe436b8d728987095c26146d782e6014c2cf852f08c607e463b86d701661e0435280ee898734bc053817300a601a426180968fd3011403246eb81262f6c1038065008a33a2261c68b0f821b4c34387d10d7a029c0b9862309861fa2167c62f0c4618ac55d4299997605cc3158631064e01a46c083fb090e0a6412b80a700a6025c34587c10da634bc16784c380a609bc99442cf9a5e024c5ed86310c4618b43128a9915d6085c4bd82492542361214cccbb02e601a405380531b020fec04b868d0f5a1dfc24384c31af9066e0cd862305320b3c8e286eb253e066c14c8623059e47143fe4a3fa38a186a4b8c62505a228fa375c6eb1ad91ff63fe86ea891312248da47fd8222186e0499296859f0a6416780930c350b3e4b8829901260b3c3fe8bf6859f17642e6848718860b3c217497581262f4c8e393d492e30a6404986310c560c8c4b8811117d525c6315863106460a640cd809312ea4bcc375805312e2044404991c70c4625049b8923892e30ff40be80690222024c8e38bf725fa025c34687ad0efe131a375c09324791a3e311862515322a84243856f1bc10a663158631064e))) (q (ReplayFast.packedGroup 6 0x44446bc8d75111239e42168f75020644a2354d1f3043510b610580a702e606d403480530162052401792dd0cde1f4432886a90d9e1b7400d842d174d222608491288e37041c894442d825a4abc91a821b0a0210b416985f9275d1a3e2c6864686cf1714444871b15760d9c80f8e2f1db640a4805820b00ce08ac0da821b0dda1ed21b3c17d0d1e014c1b38e611df6419c051820b005a0c540a58c09a6d201624bace4112ea37da347c0692196396c8308ef305a2028c0a5802d04561a3a55dcaeb01fe01ac55d8f41203e38bc76d81b50456086c339c6e10f8219cc54a4abb80d603fc0be82d1177206d410f86e10f82041c55d4bd79c1205346fb4bb980d63bcc7af822b0162053410e865902552e9e03480b1029204aa38dc8890b8a1c6c81490cb1cc205f45759067062a2e9c5d7cf65020644325d3c0a302924da496e4aeb820e4432527c64f0c8d1ba63db86e88e3722242e28a4f15d60d9c717900b0da63d0436fc103205d0d9e0da806b02fa0b441b3821f0dbe1f4c38a8ba702061c6c8354ba785a205f438d8f4c95d7396c80f9061014605f41688315053e3d7c08190d68da70c540bb80a3036a01ac96e866f0ce61f443e086dd0d82086c0ca82270452051c969901286cf01ac0da82d1043e1b843e086d30ce6195c02980b10d12052472080a3041600bc957801b00ba14bc196836706f60de4840429f82920a7c0ca4a4f80d622242e28a4f036a041c07f8abb0f821b8410f82d1205d2aee3398e6d15573dbc54ac0a325b9138e1f184e2949f171451fc10721ad22262e286ab111225ee084910c911304144444975813a08ac0a586e48f031e040a581491d7d1e06772814d1e991b9603582d1043e1b943c086830d12000c0394889911225ce084902e911306d44448689016204240808f6e91130424080906b02923dba3dac0a7062a09c2344c06b02fa0b44344812a8d57042486b429f80d61b0c35f87ad0fa61b8c355829e8ddb1bb436f468fa6a208722e2c5c50d1e438c81a91111fca01a40da869d20e2029c3da8f090456052c10d86e50f021a0c03980351eea043c89447b5a25240d434e80b302f601a43da80411aee089c11492c5011242a425c87e9021e05ac32182f5059607a40f5850d0ab614923dac1b500a64d1234ec11122511a3e04b869d0d1e40a47e88efb013a25d4833831502961a1e0be868726b20652347c06b036a1a3c7d28ed102fa0b4404e822b043e1b943c086830d623f640888faf029601cc001812a8d1f06d40358181053a1a3c76d822b043625cc37046a18dc21f0435086868d472224347c29d030206d4035805305a21a3a34ed0cb203e3f1c779806b02fa0b44059822b043a1b943c086b10256052c0a6906102163d7a346d0f7072643d204bc4550f6a40a47e8817d00d2014c02086870d3a1a8c3e887ad0d7a1a344ba9067014e0c5404b819d081a019488d8397222d25d6088910c8f6b1ed47d2888912ea029c8054975853a06040da888920160c544ba89738f8225cc817497580d61b0437081950436051c11392c492e7014c35086eb12e3043c7a04889822240ba3dac1b500d6014c0be82d1043e1b8436f87c10fa61a8436986bf0e2a1ed40538889053a48d4136939491133f640888fae8f6b05f43438fd902223ebc18a81950292043c79a468782fa014c3da4455a196407c7e3817d0d0e213405390611f8e02cc168806b043a1c5c133814726e6044422a484d81661d2602893428d0f3f1c059805102fa432c1688687028e1d22343cfc7016601440be82d100d604ac35686ab0f821f4c35086bf26c611540888bad20c117162e290e3206a39e47f2820b00a61a1c41fc0b302f619bc3e8869d277d1a1e05186868fff02cc357c17b0146014c92d92dc8d0f0164019914e8b8b171434390cb1cb6407c7e3806b05a205f405986af0256051c0278749a6861c5e035821f043a06bc11392d321291abe168806b0d5e1eb4371821f043a06ac0d7822725064252345c17d0146013c168806b26c61a7435186a10fa21eb43e0866f0d161b8c38b821d04c24e52345c04f00d64a8c3c086e51b5e087a343c68708aa0a747d28e1d1fa201a40be82d1036a087c37086df0f821f4c33987150d163ebc38dc31506051a2e051810d25ba3cd2343c6871c5e3e94051820b085d17161a3868b08aa17148658e5b203e3bcc03582d1014600b4115821d0dca1e043418073029605348308719821a3d7a2e2c29d0b8a3e92345c68b068e01a40be86872196396c7e38ef305a2013c059822b267d1a3e0599341043d1a1e029817d00d21a1c16881b5043e1b843e086a10da648d410593631c391a1e0be8fd11cc2082c3434347a1c640d48888e791fca3c240298069036a082c05180b3005a08ac10d86e10dca1f043c086570ce61a0c00d805d00ee0d1c8a7468ba03e38bc76d902900a6082c033822b259d1a2632c821e8d0f028c929467d899610e4251465998821aba2e2c06900a60a7470e8fd11da2082c05182d1036a00b410f86e10f8219cc02c45358f021c6a194c20b1cd90c8619486390641115686b829d1fb110be0c09252854321343118b832396049c45f42978e3a1d220cdc7d10d5103be0778d59033603bc6a5419b833607c4077811f0bb2173415e921f052e094c12d8658852f066c08f85d90b9a07c407782bd243e) (q (ReplayFast.packedGroup 6 0x11541609111068e4432343c7d70f12135a1a3cefb20ce0c54814814b02fa0d1c730820b005a30221a3cefb20ce40a41a3836782123f421a3c14b013a0c5434342c188aa087404b8367052a06d416086e327060d1c81a900b062a05dc182469d872a1fa21a3c21d06ce0a540da809705821b8498081f704161b8c9c18455068e1b94084906b0d3a44a2372c9751cf10d1e10e8367052a06d404b82c10dc24c040fb820b0dc64e0c94d845505721b944ba83468dcb1c543728bfb1fc91b9604e822b0dca043c3c047159dca3c2434ec31518210b0610d82c104563b6a22ac367043a115481480971df62bac34e46d38e9a1f5a351c42706a2112a34ed11105723f440888e6104160a5404e817d0222494c7304455843a025c1b38295036a115434e8edb0456086c370930103ee082c81781111c5d1a760da82c10dc21b8c980938303ee082c34e81051cf11a7610581b51822098413681051bee0ca4372810d17ad115610e81b5012e0d9c14a82b908aa40d476d8fa504561a8c10d8e2f0dc2082c9808bfe88ab06d416086e125364c040fb820b08aa1a7473c4455841605f408884551c390b0610f821b05a208ac7844097812e08741b38295058240a48888e610da6419c18a87c1181e2ebc7e846df828e0212369c0a304162bac888817d052a494c7e846898c0a0b0a160c21d012e0d9c14a82c10d1239e483887c101f63f92344c1b5052a1a241058e411c5e0c541688c11043e4b3438a4689836a0a545ff86d1259a087c1688e2f20161b4c3e08f410dbe3e92160c1b5052a0b0473c820b17fe1b4491f92cd0cee086c113927f152a3dd2160c29505821a2408383288d1306d45ff86d1247e4b3433b821f04360b441138e2f24fe2a547a042c1836a0b041058e2f1c3a0b440be80b3043e1b8494d80ec858306d45ff86d1247e4b3410f82d11c5e3e9405181812545025e160821d012e25ec4b981b5020204247b7906b225205240588688812f0874160804100a60d9c14a80971fca444481a907102f602cc03580a70e2e081c03290a922be4a841ca80ed22b6455c8f383f30b391c5e5ff86d523ce2fea160c3670222041415cc2b90ba60b02180d2b506d508761b38295203e438c86582d102fa0c047798bb904560874371938318220c5483086ab821a435a22ac0b301d90c0680f90e302fa432c1688367052a115472d86ab20c20c541808715259a087c00a9373028e1c5a355d01f0d1628fc7e34455a1c61aac22a429f82e60a7a2b5c0670ad51f86029923a8cbf015432f47df82ea4902234c46908d51f7603593608fb702949e447d980ce4d9a3e9c5ed23dd1f4631291f88dd705d437547c982ea4efa3e0c175271915b6033856c8f7f188497747bd809607a202ec04f00b90166027805880bf013c02f405b809e016a030c04f00c115d630e85748ae718742b945718c3a15c2247c61f091d122e30f848a8a3b179c28e412b80d204aa0fbc05303ed01de033807680f7019c03d421b80d6086a096c069025904ce034813286db01541b6436b80aa0daa039c06700e50ebe03683ae86d301541b4437180aa0dc21b7c05506dd04be034812e83fb014c0fe41f980a607e20fdc05303f503c602880f081e7014407940ed80a203b21d6c06d07590ec603683b080eb019c03a407980ce01e23dbc41323450a462f58290851f17ac14742938bd60a4a228c5e908a1113e2f4844e889b17a4226428d8bd60a3210fc06b043d182e2f2860a85ab188416a44918c3e1242246c61f09190b6631082d885af188416b460f8bca183a225c5e908950876035821c826301a4098451f8bce147a28cc5e70a31146e2f3851a8f5b17b48ec47a98f921ef20ddc7c903751e7e3e4879e8e0b1f2438247938f921e4a3c5c7d90f7d1ad63ec86b48caf1f0432b47698f821da2366c7c10d991a5e3e086968e831f449d546518fa21942394c7d10e811c9e39487268e231ca438846ff8e521bfa35dc7290d751e263c587888eef1e2c3bb47618f161d823a6c78b0e991ae63c586b88f471edc3d447a18f6e1e823a5c7b70e951e563db87948cbb1f8c32e479b8fc61e8a3c1c7e30f351c7638e87828edb1c743b647578e3a1d5a399c71d0e651dfe3d6877e8ed71eb43b546c38f5a1b0a32ac7d30ca91cb63e9872c8d971f4c36546298fc218a23ebc7df0c511efe3eb86288f731f7431446c98fb618a22e0c7bf0b8119763dc85c083771b240dd401b8cba006a32dc65b0035195e32b801a8cab195400d46518ca2006a604c0a1009e3022608c2d102fa0c02607c04f02e6028c105802f029230225ffc05324692fee059805125112e9e0b98ba697ef17ac9924bf58bfa48725f8c5ed23a5149e2f7852685cf189417346158bda185224fc623093d128631184a08947188c251449d8c461272292c5ef0a4914b62f7852c8a5317bc294452b8bde14aa22dc5f108b5115e2f8845688a717c422944598be2116230cc5ed0c31185e2f6861685d3189417442e58c4a0b92252c62309492fae04992f497c7024c5ff4bdf81262fda5edc09317e92f4e0498bf097a3024c5f54bcd81262f8a5e4c09317bd2f160498bd29783024c5e84bb581262f3255dc093179122260498bc08e37024c5da46dd81262f12367c09317b51a360498bfa8b8b097487e83f708021a321b3c5c506ce438c38d9071206a) (ReplayFast.packedGroup 6 0x1ffc76846e5836a086c3708653187d138e0da8f031ede08ac54a93c704350b4e271821305a641ac05181031f5e02cc0bd907b00661b9260fc0b302f60e3c555c45500c11aae3238c1f059a19660958659043d0b4e2718213183641640248cc51986002c0da805300d63d340588a95005e19bc338928125c6194492581f72596086c10f85010bf20b4a271c2130016028c0da8c410092058c3558aab24fe05841138c3104360c4c370865300c2024c6aa913d09c60e3c89d4aab8d56310c91f86771555310e3558c410092306c0da81f7259617e40da805300d6354c6ab8f6f01622a54017866f0ce21944971924b0a02086c10f82d3844e0b4c042814712eb035c4ba80d88d573104024810d020e1aac91f8677187d1aae60d81b500a601ac0fb92cb0bf230fc337867125c6492c10d821f044e18841698085028e310c058802f01ae194406c85eb17ee14043554c43a4c230dc79a4c419836428460d810d020e3d4c3ff8fba987f028c54a805900663df260dc0a30452306a339c1b500a601ac33982291ea633c467980b1152a00bc337867125024b8c328924b03ee4b2c10f850101ae03642fc82d312eb2fdc355c4290cba1bd2339c0a3036a306c10d86731ea50b060da805300d608a4355803b25a2086c37086cd2602195c0f181e103ee14042c082750bf20c5c39087910f760ccc28c4213842602741608ee512ea37da614c32f06d525d604e81111e050b0610980ab011e002c4ba8e41210a0b0482c92a121110b060da822904361b84835929b021e04247a682c11f5d25d6055800b012e30a45e88be71d2a25d40248163187e089c133927f010a02240b283e30c8e0c7c7418e091d2e116c2248ae0987f002c614808f036a086c370929b187e39b2271c08709c606a261fc10d1c1202c461f4975836a31044ba8e0898833934114821b0dc24a6c04780b11cda30fe08392fb1c3930a6085826b001606d410d86e12536023c08281111ede3f64160c0b125f5084e00581b504260b047728e410456086c9bc86831852092e772878104963d32160c1b5058237dc115821b0dc24de494d8683182203fc70e8c3782f630b605992fa982337dc5eb824b1c110b060858111020a3c0c11581b504361b8494d82c0849700d403942478496190c1234213842630447208c29821e41aa608c10b12eb043473642138016025c10989751c81303e25c816b0c862ee60f481eb0386149495083e492eb06d41a785c5036a014c03592d104364de44ba933902f63ebc084906a92eb166c12e908a8f1f16043c5401b836a08a4968801b04350d3e020806b06261aa411392c5011212e417a816a8427002c04b834f042639b23a7c74f082d058e024824302c60212109ce0901622fa45f281b500a601ac17d831b0426089c1148e4d009202140a38165020e387474b871705460a6c741845b007a112406c8ae10d260c5c94086510e424b2c28083330f751c668f392fa842702c40da821b0dc24a6c08382131c39006e0da86e1260207dc2fc86cd0d2e4de4029806b00350d3e1a78227258a06842e2c269122d0d3e00581b504361b8494d81111ede02c408282131fb1006e01d801b03c2078c06c8501051616041a7851908521e3a1a4c25d22850b067b78fd90162084e0bd92fa8017025c160906112ea171472d90d7014e084c779800b0456052c016810300e63f1c33f831d8166303a109c5c51cb643ec86b820d212a029c68b8d1500922ee4113826104263d7c0818fc703d602cc2918085028e059c0b4935b0c8e0a5414fc31d0e31084e027817300d60524058802f053e065410986c10d7a1944329869700b603641a490ec9773435c5dc8f5f02063f1c87c8c290cde25cc616805a977342545dc90f912e600bc058805b0ce2492c06c844921d92ee686b814702923d7c0818fc7016643e4614866f1772001410d86e1181f4a6c3e44bb99772016c1c790f69773012468b8d15010a021c122824307c243b4323838d063a184c02d82cb0cde0a549308bfa8017029c779822b0296303c0b9806b1ebe2ee4058803500e619fc33d86810d2e066c97186c301b2035c096821b032e109c5fb800b0dea1d043b784bd091525d61609061012e304472d897521ad30c603582710d521bbc0028c2f8ca601624bac0a712ea3d7c0818fc7185219bc02c8c2d806643b2614c0b3184749843e44c1f863a0c4260dc1af0062306610d93c700b125d60538173029200bc02c8c090cde0c4c930819b12ea2e9c60ac2cd0621304616090610b8a025a607c037035e2ebe0398aeba61a086a2e2d0d7014e05cc03581091f8e01440598aeb212a1fa42e2925495d708a40d78a3f8e92086a355c06b045206bc35442c18d563bcc115809d0582396c01690d7020e04347e38f5f02f602cc0a680730cfe25ee94d92fa92eb0a541588bfb1f8d1c563148727062d1aae04b87150d563d7c86b8295056204447e38e5b014600bc5fd91e70cea016c87c8973871a43b23f1c05924a22fea38ac0971a2e34541608e5b0e2a083484a90d721f60c6c086897302c605943f190f91ebe0914876845b04ca11244d049738636012404280870352091412184b10fc7191c38cc61305951c5686b82c11cb6028c38c81071f8e00bc058817b0dcb016422ac66f068f498497d42c18222435a10ec10b021a0ca204bc097043a))))) (q (q (q (ReplayFast.packedGroup 6 0x11548148edb201606d4115809d04361b8432981110ce738bc10585c5805a016222ac00b0426087477d906702223984105809d08aa041c7e84455805a20fa194c66f24c230da005d01f0016432a18ec4d5032d0a7e97d925703f9092e8f3865a84270ca45e880970426432c69c90291cc2014c10580a304963d9402381031fa205ec059810d20ce1f0414a831d222e0f8422a909d22360a7c27181eb010a148c0b3864688ab11549cb431d82063f44814817b00d230b43a0866f00b200cc88a424b814640a4034805305f602c4017824b20ce05cc0a48a950cde19c433a819b0e82492c3618ba7025a035c06c819704ee0b5421384bd0e1e1ddc245424ba05202c408386af1fa1084e1948097186206d418e8213040e082c7268e2f1d32012410e80a704960f84132821b1c5e040c70e804917ce2f44370929b17f60a5414f84e3010a1ef40a3816723f60d3a271c2450486191a1f0c16907c2021a125ce2f1c1205240b980b10cb20b3405385c51c3a0ac412584e28b8b05240b980b10cb20b34053834f043609843a48194869f1b84125929b052a2fea109cc31036a0ca404b82fb0426029c1a78c9d193e38bc6208f4102063e943e0829b0dca08b481e803300b219bc9718c19043d0d3e18e821318620ca45e88097069e1714081804702e619cc3728227010a02240a3816702d20f8c3e48ff1006609a460447c9814e1f0414a8be91b1a0a7c32346e5814e06d410d86e10ca64a6c02c800300661f247f8467382063ff40538be922f517160c3867300921b94113808501120f840b582f50b89306616b92ed0fa92fa6019883f907e016236fcc230cdd1a463a086910cde1cfc61f431d986206d40298329012e0c74103820b1c9a38bc74a8049043a05cc05586df1d2d0c7661881b500a60ca404b82fb0426029c18e8e2f208a31047a0804702063e948238175071e13542058061044e19d404286c327090c761098c31069e0c7402380490ce50c765f48103063a089c042808902d230648ff81ea9833306c0538fbb2176307c85e431d82e6029c0da80530436102c370831d1ff12fa60b980a7030e06d40298c1917d2102a60ccdb91b7610b47c34213986206d4194809705f6084c717900b1836043408390131e823e943728049005e2a5405782270cde19c404292e32496051c60c4c41836a00bc54a8c1b0cde19c4809928125c6492c02481f72596086c10f85f9044e1efc13e808505ae051c38680d70e0a02bc153440b80d6086c37092cd0ca64db42058060987f017400383688ce7306c33981491ea5306610f87bf01ad0ca619490290222419c0b9810f02123d9488c8fd1029202c41a34c0f89a2065c3a4d35925f50d1e1a39114865330c40da83290222402c08781091e82303c7d280af043605d43a44329986206d4029806b1832010410e8065021e0e5c1c98f8b232a45ec8c38149065130c6005901e9833025c60c90cb2052445c0298069015630b4088810f20ce3d9488c8173029213543a09268985b0fdc12e911c9833010460c901f208a014c0da80650222043c084900b1f4a05d46168c0f8082089c11480850112303c8094c2d815601ac10d92cd26da41241f98395208530660358041012e002c10e8053036a061c053810f021230645f4821a983305cc37086e3259a4a6c3618c1926d9304622480d897d3089c0428089097205ac32183e4881b10340cb4663a3f607a21a7c097001608741a78047014e05cc0da8053021e3a5c36f86631d291aae26f867c8cc7198c0818e1d01662f9c5e88047036a2f9411380850112051c0b3816907c61aaa5f2c1b5147d1b7e0358be509aa4ce43a093790d7a086c0cb82270dbd2f961fb825d1d350d3e0538173030e06d41a78be517d2382433181490162196400d82cd1c9a0124125821b044e021404484b902d60bd433181b51c1202c40b98149182a19624bac1970d821a5c9808657259614044ba4bb9a5f64dfc096424b82e61b8c361824b03290d3e0538187036a01041a781091822086c10f822704520b340428089097205ac3218bb91f760adc38b4347807a112406c83470d253046053817300a601ac37086e3259a4a6c366922b0d864db460c8c2d029202c45d3862118224bec7dd92a11ff930b66168f34983305cc35481490162065c12e8c1907ee13548cb4c19a5f63fe2608c1b5045200ec00d85eb03c11aa67c383f704ba3e32331c29505621c5c70e4329807a112405882d3865e036434c865a84970c4c188421d801606d4109820b05a608747728e4120d608ac04e821b26f21a0c087824a843b082c10381b5043a0ca47818f6f045602740a68035175d0ca6331821b26f21a0c35480ab013a0ca46fb8eeb25423c72354c1111821198e11581111bed0ca60888e9485a7082c10381b500a601ac1698e4120b241ac844804100ca043c08492a1072a3d347d7908520f64204058817b0cc50b4e1698207036a014c035832921424504020810b020a01949508f6f1fb20e5489d912f016205ec89a8663815600f49bd42d3821a082c0da8111020e387470480b105a6138e132821a85a705ec3a44213801606d4035809705f6084c05182d309c6330c6628ee50456086c35493790d06198c2b644e385a6084c051800b036a138c0868f030fff08ac0168c1889c70b4c109800b09c6041c372822b1d7e) (ReplayFast.packedGroup 6 0xac0248cc50dc2194c66c816509ca337c5dd8bbf1c26386470b80b1040e0b0266fca9500b63f241c78fca998b087c65d81b51f7119f62e985df08da11ac2e585d919b205940d184e709ca1384323867d010e022c0158049044e337c70e8fbb1f8e06bc6624cdf80d6337a33ec06b0b220214015867d19bf15bc7118fcd1f563fdc0278a95036a02c466dc3310caa19c233ecfff0b4a3fe20b2c1a902ca19f266cc33b23ea0ee401484c900fe06a2249cde91daa3b347658a95036a19bc971821f0ade3b448fa8493099205bc0d44cd59d6a3b247568ec100d605ec0598cd187ee331a665c56f23ea3b6a663c05124a9331654a93c726bd330e2d29054998302bc0a6897b82f625ec356812a845f06bc117935e8ddb09c4376935e997f14ac2c6858f011932ee0d78229043532e60ba929901e532d6900872299670c2413f82e4995b12e40418170995713ec28d4ca7896613c2652c4af08a5328e05c813c9943156c3d64c819902114a64fc43308a532762f487b899370cec1bc4c998bd61ee264bc2750dfe0a3264ac7610fad3246254843308b1323e3ad87910a3216ec2254c8d827205ba645c60505793226218845699071ee43d185749903176c2924c7d8e1a480499a4c73895a31ca63cc6b90fad31de30280fb08d531ce09c849e98e31d843e6860898df1dcc635c75d0899319e3e2860898c71f1c22685b10c113186209858307a9316e286850b0051316623a844d019205c41f78187080a1372629c139189f10e424f4c4985de191a623d353062d310e07284589883034c0aa4c3f8f461ee2618c6290b5a1822616c7d504ee4bb416c47758e961dd2613c27705b130969978608984706440a94c1f89fa15d260cc4270921303e03683fd0e812fa600e81e897cf190c32283e497cb12ac2514baf95460eea51fc04b03dd25d651f817b12e928fe51f8fa3030640e251fc18102fa06147d4497582fe05f47f5497186d60ecc02e46eb806a014404d89710dd6498433d4971829e01ca426c5ef03dd20fe25981708fff00cc1c0836b0f930ecc02d47bd8082021a3c0c0bf027913d62c883ec89df13d431b84ee803701cc00d81968e930c540bb8c088537082c60d81b5009e01ac0178a95015e19bc338865125024b8c9258bff2596087c2fc829b053a14043df82d701b61c3421487a88e2f028c10581b50ffd1c3e21c84a709921272372c0b902b204f2371c09f00720f3c03b46df80620172357c33f067a1782355c06b24dd19660a386588d0710c42294673884e122a2cdc1ad272e48cc0fb445587ea1d02216c05b081b4d9403a440ba4c249a2203c3c100e90d9e27281a8869f0b440be812a869310c438342d589aa105a10ec32f06d1025e0cb807500374b6435f400b8036002c88640798d2e19fa005c01b205e002c0da8079003608743728039225d01e600d902f00363c0c10e800b0036025c03c8e6d02e60b541058047014e06d40358053069e44ec1a48085028e44bc01980590cde19d43a086c304ba065c8a09143099a1004211839122690d260da806b00a6089c10d92d1259a4db42cd8348869f011c053840b044e02140a3913d071e13540308347a49e065a16acd531aae10b47b74213a32e100c8c94079842601e4001821d030e002c00d80970202497c16a804102e6029c0358053227a2f9411392c50112051c0b3816906cd01e600d8079007a44ba109c01b069e0b541a7801b001608741098227258a05a40b3804101120d1c0b980b3030e025c075925f014e01ac029913d06cf303c89f92551aaa09748a183f722760f8c355434f808208740b980a7001606d40358053003601e4058806522820e5c1ca913b225e4dec89a4347843a002c00d814702924b14113807904260b560808fd8842705cc0da884d043501e67b7801b8426025c0058455014e006c8148edb036a08ac10d86e10ca619cc8148edb036a25c4053814f006a1aba00dc01b00f23bec016814b1a6e34ec1058173014e0bec60480590cde19c40cd92d9249601cc11a86290e220b547b281031fa202cc3e091a502550b560588ba701ae0b4e13b82d480f306d403c802d0dc901e610580a7184a309c2168ebf02063b44059807900663c4a03cc6df00b1006e00d8e6100f20d9a151c3cf00e901e600d8efb029639840878f65223202cc0b98346803706d40b98069014e014c00d8207054600ac16987bd081a08ac0a5803504361b8c96693790d864db4341819700f2101c0878f8723a23e2a169c1b5040e0a8c0018173069e0b4c1158a3e85a7043c16942a3814e1b946fb8f1d1dd610349508f1902e6061c0598f1b09aa1d240878781032d006e0da805300361c5c3de870f05451ef66fb8e1d006a040c70442a3821e0a8c01a840c8e2f006c0da86e51bee10360848ed0803706d400d834f081a1c3e087802b23a20b4c01a8f8a85a70b4c75f434f816605cc0538df70456052c10d8659059a0d3a206c10f036a014c151803505a700f478942a3830e1e040b98069014e3afc7c3822b04361b8c96686c3081a4db200dc0b3036a01a40c380530dca30946138df7021e1e041518ebf00363bac3f483931e263c6c78b844905a51b96053814b0d5d0a8e38b82a3053602cc0da817300d2029c0c380530f02196431086af184a3c6475f801b1e3613544ba46af84562eba22ac00b0426)) (q (ReplayFast.packedGroup 6 0x1bc0b291f5016a00347178e031c5238dc01a856f0266096471381b5013a08ac575807682670f24716400d8222043408385df0ba611ac23682950636097416f813100de05948fa80b5001a05ec05992fb0d3e49f40998267006a09ac704426782f602cc97d869f25b201bc12a825d04ce0d2c7048e6117ae330403d821704b2002a1a5c17b01664bec34f92d904d6053404e807484d705ec05980671c220ff404e8cc684cf09541338e090792381a133c0b302f6019c0a682671cc202741d18cc684cf4bec34f92d9013a08ac0394163836a086a006c2551c3a38047118e1b1c2600d40a6800d238a387a006c3fd0ade027c1e280750cf64b8c39483af0762003400c8c0f0252087a05ac107052a0954086813102c6099c135825d016a16947eb40b5880a097413982fb04b208ac04c802d06963cf4796820b01690d2e04c802d029a0b6c66f426b852a04c40b182670636177c2e9810708d611b408682df00de059413542c1884e46ea135c31b04ba09548fa8107021a09cc17d825906960d9c0a3826b1e6a3f441608fc686973cdc7e98fc9029a0b02135c099005a051c135867f0ca6016402d820b06f647347e4426b813200b403a8073079208ac7e742678ba6177c083846d063611ac12a810d05be01bc0b291f504ce041c18d82df04ba16947d541638262026401685d30bbe041c236846b052a0c6c16f825d021a058c135834b078a0fc412c83a90ce219e496c875700ea051c0d484cd082e0e3c66143a980b2016c1c7820b20450d2e0b1831b04ba0b7c037816523ea1694825426b852a04342ef85d3020e11ac236813102c60c6c12a82df00de05948fa826784ce09aa16dd36500e509ae12e8367208a40ac827856f04b21c5c81042678346132a131c7890fad0596264834b06220bc40d44163813200b412a831b02f602cc97d869f23ce49f496c86750266016c241837b23ea058c04c802d016605ec97d91e70cea016c0338165071e098c15b8f8884c700b404c80b302f64bec8f3867500b2082c34f92d9029a01cc1158259219d05960168099016605ec97d91e70cea0164105869f25b205940a6807304560964866416584b23d820b1c099005a0d9c272841d028e101a098c5d30bbe041c236846b04aa0a5418d82df04ba0434088813102ca01a40bd80b325f61a7c966927d04d604cc0b18263056e099c0518cc707fa0ea47b68f951976124c7ac4267a5f6479c33a8a9504cd0ade05283f1198d099e12c92fb0d4e1db434f924b04ba0adc16d826721e50b6e0178449071a036423d8147099a06a215bd10b04cf028c1fe8cc684c7058c2e985df020e11b414a831b08d609540b2813102f602cc97d869f24fa04cc241810d02220b7c135831123ea0964059817b25f6479c33a806905b60a1c14284e1238a00ac0518cc70d522a5487c80a3152a25cc02d4163852a0c6c2ef85d3020e11ac236825502ca04c40bd80b325f61a7c93e8133090647d4086811105be09ac12c92cd2536098c7308e5b036a0c44166935f02c608a47264133982a04ca131c17b00d2014414a825904aa0c6c12e8111056e4af405591c51cba398c75181b50ade086c1318267122d0ade12a825d07fa0ea41f88ea31cce32ec2498e54853700f4608426b816605ec97d869f24fa4b3494d806900a2097415b8147025a120c12c829b0b8237fc6f78df1036a47d46fb856f07fa086c13592bc8b8302cc0bd92fb23ce19d42e08659806600bc75d45c18146016c1bd91cc856f09741b3825905374bec8f38675053637fc6fc80ab19a10a6e0518cd5005e2a5402d8ef7071e3bd20b2c1310636177c2e9810708d611b4086811104b20adc16d82dd052a0b7c12e816505360d2e26481a9095a05ba0b2c285050e0b6c16e82cd05be09742ec816309c200ac0b280511c0638a47198e271c5a3894057806b036a1124103822926be1b8434b86cd0ed2195c06c81e3028e0d2c0d484cd08f505960518cd902ca133427285c104160164337867525c61dac32c81b526be08a480a85a52031196679f902d204e0e34328c44908f5170680d9025203e403c2b7820d183514c61c684490a62016a14dced91d5a37ac76f8c0d18163b5c665829a85bf0b7c18845318d2a0362249c36702b6058e0b180490b9617642ef85d323b60c4414384e082630a5418d810704ba0434088827305f6096412a81311e5a3cbc7008f3d0416028c18882df1e52124c05ac059016a19c2249c0331e6502d603581b500a630e461e80590cde4a0496585f90a620a9c38187bb016a19541998f3282630a5418d813106210ce60618144858300bc027820b152a06d4337867125c64a0492592cb0bf20a9c381866b0dee1c2c1608c1b043e2fdc06b80b105ad0b06035861d09fe47d4160856f190e3eac2e080b106721942160cc7b1f4a3fec2e080b1088e0362098c10d020e177c2e9846b08da095412c831b04ba044416682db05be0a1c14281310926023c05580a31c3e386c7098e1906ce19f405881b50cb104c6142828705be0b6c16e82cd0ba6177c083846d08d60434088831b05f6096424982c11fae386c7d08fc301622eec54a81a9099619bc0a38483033604c25ddc4e50b4a3f4a160c5df0ba611ac23684e10cfa0b02270c5cb0bb200a419d81650346139c2708085239e021a160c5d30bbe11b423585d9030e) (q (ReplayFast.packedGroup 6 0x2e40744ccf999e133c26a8cd29fcb18742bd8fe49fe311347f5c5bf051d30b63108c2c9fcb13f46414fd98b022e6a7ebd32f0c1d375e2fb89d6999f333c2698dd69fa711cc23a89fe9f97187451b4a2d8b0215e4516434781420d1a00dc09b00351aae0be86aa98ff00f463f440b8142102a74dc09b1d350cde05283369b030cc46c04133813a04ca6abc5811aad3ea605081969d9b16047d44e7981623b3271bc0371cf138be7178e369acb15ec6b24d6f8be235ba653c1a3194d0a8e04f82a292f702cc4bd47d9805a1f627d2c4ad1f9507160e28fa49e670fc47994ed1806a3b426f0c4b91bc10ea62bd83a89a8715e46a1467d814619f2629c4ad18a515b604c856c9fa3192457547c985921f221f0c04707c13f3e0448fcd80420ee200cc53700313f2e09c84a09f8f04e424f8fc38bbe47c27ddc41309ad3ee60d384f0846f077411b4faf8bd630fa7d5c27f05753ea60ed851a98ff112406d42df804600740f7400198fe000400982de9f4b0ab41024fa1837a08127c6c5810a313dd605180189edf177c15f465f865e0db200cc0190cbd3db60da81fc9ecb012c0744f5f8af2160c2c08b3e9dd716144d046cd9dd61b348064f59895e11627a9cb230b2e2c9a48dc35706aa246a24cc0c509313d3692b80f29e8301048e841ed837e07b279fc433093d3cf604f83f70ad53cd628880289e670cc41e183ac97f714fc1bc440b82f6102c5fd4f2f805e028c02c4f2d8c021532795c5870a313ca629b81f89e3b12e40b84f1b82b6021a78cc15b027d3c5e213844a9d3700d474d41f78da207da77dc0c919d1098e13184dc9de7126c09f4ee582ea3b9234ad35f26f21a52775c14f02923b72772c0a7198d3b7e0ba8edb815e4bea76cc18325f53b5e1058d209dab16043144ed1829e026c03a4ecd806a053406c4ecb8d2e1ab274dc14f012d3a662ed84589d270a743e04347868e016273cc23100ed39b628485249ccf1f2c3074e6189821c743534e5f835a07da334c6690c1d396e37f82929c9b4bec353871d098939063059213051d38de8bb838d231538be1c0838723051f860da87e09c5b33fc28f4e29870a45f22cdc2090b35389e1c1837f1d09388e749837f1d1538765f0837f17b9386e2188ca49c331c5c67e4e13807208ac2b54e11a78a2f12704ce95079237e232ec37b0ac506e62d9828e836f06e40db865c9c0f1cec95b91e7257a003c97d4e0389fa15ec28d4dff8a12149a6f8c5db0b9e11b26f7c2071cbd37b62b185610a1214aa6f5c49b099537a637b829280f3053c03c4de5886212d422c4de18b22020c1f74ddd866a0eb26eac17b248d373e3e28dc58dee0a324b8c1dd0b12147a03cc07500f2036200cc019000a25c26d7c2f11b5d3706019805b06ba1cb43384dbf8cde49dc1b44dbd8b1e191a3ffc32f0ffd36ee2e08db999fe0a326dbc439099536c6396835a995b0bdc6564daf895a04e40b54dab895a191a6d3cc392669369601983810fb136762848550866f19d439d8385066d36668e186050d5d365692880f28cbf197c0fc4d8fa41e0c5a6c6c5db0bbe07326c5c32f06fe0da26c2c1ad03f136061f883c3075a0d6c6bfc72f0e8935f610590649af702c40a6812c893312640a246b185a208ac358812b0006005409946b18d6248ac9bc86810fba00140394d7985e246f26bbc43b068617826bac49b23ed35ce623860e8ae31ee43d1857099670bb46594d6f886235b630285e09ad319348f64d6586aa356627e851898d716c42d98c6a89e712cc2794d579aae1e5428d85af0b7a182c90982909aaf1bec3e582911aab16cc3054d5384ba048a2ddc58103b60a4437d86fd0f2a1d8428d85bb089935462c0847306aa323a6a5c6430c8205b40b58d49808e0222698c5091a61351e3dc874b07b11ede30284668da71b4c3db4d438b2e13fc2b84d4185ee1644041824c9a7f073c671c5eb19c534f672b90d30702435269dd0c921ae15bc8704d398a120dd42a84d378d9248041464d358976136a698c5570a4934be2fc84ff236934b627d85e7236934ae13184d89a4f069c1954d23883213da68ec7610895345e0c381169a2b061c0a84d13851e1bfc3e786089a1f03246314d0b8a3633fe3ca86fa99fb09d414742998c020a62679c1d519e309d49724ce9895e116a671c6f917ed337e3e286f717ed33662fb8cd58bca4d1a668c7c70c15332e27e851a98c7179423a87d70d921d846314cc58c3e18a2661c3a70ae133061d3848a9957109c2264c879e523aac0a58f2a98f70e9c2ba4c6b889a30f61478c398dfe1d8a60dc7b90cce16a260ac7b90f2a1462608c5090bc1303e310878a8e2f1bfc38b4c0d8f9a1832605c27723b92f5e21c84a2977f00b402d93650ad92eee25981a302d92bae2fe861692e731ac3644923992a112a48ec61f0f151f262fe864b0c2d1c5e3e7860a8d9b053477346a99ee640cc0a68f06839724c44918353123907260e481cb0bc11a5603593388cfb02740538dec8cd70f0c1e78f088b831604655451d86aa4782270c4270919124e28f91b10c15101e21d8461067e17821d4c4fd0a390e8e1e283c31d750d2e997860c85bf1f241b4426b88fe099e3b6867882cb121c1d64133845601cc986935e826315bc1d740b5a4561a0403a400d8ba6177c18d829502220434083846b08da097416f82550262) (ReplayFast.packedGroup 6 0x26442c5857d13412646596857f132125768db84e085c3481c17089f7050a41648078957143e09fc31287d70f161ddc3e28a0912ba2882504c2f12622280e08f87d092bb280c4fc8351242e248c97b8a1c92af255c504895ca6233064506930f874e28da984c35123f541669038a1685c30a1482c82e0a6070b1498142e1a40e2dc413f82f12612094c17087d0a61b02240b742e184fe0b84344c0fb0d114c264cc85eb25861f5c3bb827f23e2047c5c2930798322d341d38ba4a60732cc12992a386124a8a97fc4272355433630f861d16e941661429207219a416297bc425182141662f59058982317bc6085059a51e265c58a8b610f1611e482c50cd8bd6265c947878b163a1f14866528f8c3a4a3a58ecb1d16f24bdc23b91fa986330c437f828d0b7216cc61252fda5fa15f42bf8992a5fb2ce42c589aca5f316e414652f7967a0d4458e52f58ac214926aacd5505192d5630f861d16a94bce292852d0a1a07a2142c2f1050a465c25c858d0a56198c03f804b02dd0a1609c92e105094b3e9678524a5c312e42c6802100fe4afa142d2e1259e0a12977d2ef16c24bc623c8b149dd715e477542858b1a0bc4295936f03d20a141724a85950a11cc52e52ef88ea11dc58e52e984ea17dc15252cf8a1a142c96752e18616193c94b4fd38bea28ca4fbc9f713fe28a42398a1493ef4b847e9847913ed4b864fd8477141d4b76537847714b14b6e96382e4885f0a74051842e951b17dc2fa8a8c93eb104c20a89f4a5af17943c54a1f8c3e187450f52d58bee48f2969c4130b5144462f29110a5a317947eb4a098b162822967c2f1258e00a409a87d0a58f0a141438028856f01b415b52c58a1a07328eec5eb23b94b0e30f861d170130c63e78c30a57f0efc1f652bb81b249340cb52b58faa1dbc8d5468788261a1a93ac57924e94abe2d88490a55b2d1c88552a99fd612324ccd2a90afa15fc4cc52a9937a162c5a452a78aaa18624cbc579132d4a962c28968a54718147d5520581ca4812492c275124a4a7e0ea828ca53b465c29252998b1a34c294bc5ef0b1a35e261fcc3f1a854a560648de4a527476c0f45291823e1242947c61f17054a36064818702d54a260649356a50b07548af52838bee442a8fdc61f23f549fe0c8925702ad49ee89a88bea4eb16144df5273a46a05aa938c5df0fa149be2c6852aa4d708c414949978b0616144cb52698bee2a3a809d0130b5a16e46894dc5a3661f142de8dc492e307742c2849312e249962d98db89bd337a43074c9783ba325a92fc19109b1496e4df85891739495e2f586b70d76480431485b9051d48ee312923a919707740ed88caa4ab0774910524983ba076c469524784a60b92922c61d0d91404e2f29012a48343641058e6ea47b1794612523b84fe35ba8d8d1b10c1148e62548c9ea46b032467e5013a2161b242d99012a45f442c2fa88ba968f17d45a3522783aa250a685cd0b052510ce254843300961162910c5eb192d487e2f58b672396269290ec57f0f1524c60ee8930a42716243c54d1d9ab21e5e68e8796918b07740ed88c4a41f477c6ac5205834205c2631c0d318c547b637f91eca3fb11cc1aa844a9af318946bc51fb884e248a8fcc2750f76319a8f9c1d7236547be90091ed8b660a328ecc7371b15474e0388156a39f11d453f51cb83ba43ea498c1d51261307e1088c1e987b30f422851c783b623528dec7830f8546d60ed88c8a34733fc14951978bba1f423dbc4390f6d30463028c10924717a44915195815e3b926e7cdcf0c19345635c8d14a31718041ba8466a30f17d4305408d809202328bdc475221545de0ee915f84ea0a328abc44907513f1e25682f11f8d396e72d8628a29f44d45c6514383ba0a4a4cac57b1329255e2bf857d12ad325e64b8628a2830bb413f830905cd44fe89f85890b0e265a89fc9b30b162cfa4cac57f0afa265289ac4752253034c635511d8092021a88dc1910e29445e0ed89509fe311d4635cc6b1fe144562df844ea223187450689d70afa0d2a886c06f04a116de37e86ff0ec218a42db844ea21717ac6124c95992a114287ec33b0771123e08f848ea1f7187427e857b23be146a6e7c2751b9d15c630e84fd0af615c287bc6010bc131263128c4894874cd41478275148543d66f6852ca1e7047c61350ed88ea438e2c08fd698b311d462c860ea19b11d43074cd199a21e9a865c0c9051d42ee20a85a8a15309d414850a18bda19243234c1f8af6307a84ec0fb08dd316625c87c50f9a1d6c3c48c58a12b1804233508b8c02154a830c61d09fe17d43dd9060a1131884605c5eb181542163b08796a103176c2e78466a0f702fc09f4ff18c121f1437b875b1fe141c60e7852aa0d7373c3075067883213b2830c7c50c1541663e2860ea09f1e2c36487c5240206e4305504b9aee0efa817c5550a1240ba824c19102ad411627d85811829410e06982929cdb1554736503d992a113a81cc7b10b5140d62fe8466a05f17ec2a6502ba4020a4a814c26f106d37a66f487c4a04f10f42f05025884e3064902844a8e73176c39c5021804207ba80fc5c30c8d406e61391fd17ed40662cb8b6a988f311c306501583ce14aa809d201051d403e2f285e91429402e9008cfc9973014465c4c838c3a320a7ffc47308ea2c7a7fec5e71fc93fe60c881509fef0e442a9855c99a7)))) (q (q (ReplayFast.packedGroup 6 0x5b407f846ca10b12b482cc13905e210e45f283b50fa23f0c9635039858e185a812c61d241d3f0e071807f02dd3cb68af8cff19953c7e30f861d134d32d665a83169a9709d469bc1dd1a1f36e46654cd19aa240e265accb5051d325e27f85f90b2e31c60fa853a983f040c083816a94b7113c8428d5893fb077469b43d3874e0f4a4c5ca5b1316325c4fe4a1f86aa47ea4cac3a706ae3c5c812875f023e1e8c60f91f087ab265489f4285899611aa0dbc3d5050a06dc94b864b133506de0db828505e204e48cb84ad143d28d62fa8cd11a85210e1d088428a0f10ec1b98344836f06dc1ea8a22836f141c51a92e10b1a06dc2ad92ce946b06dc1ea9207142e141c2ad8997251e0f5417885e90faa1dbc98887ad023e18d494e45078a0e06da50ec43b0bc1280e92587368a0f0f549038a030c964a5c50b8a2b132e288c50085071419280e1ea899b92c2255e13489f28f631dbc246450788e64bc21eac3d50f920a1417885070f6204e43e885d3146a4a723d8c507050a255c3d847fb83aa25023d8ca03251e17ac9038c71132e1f543cd87b1143a266c4cb84270ff628264dd826916051fee2f587d50f36282413a87fa94131f543cd8d2f0ff7282453547b1a40e0bc43fd811f0f6114162ff85048f631ec44cdc9a904d22bba3d8d28f132e1f5c3bb82e10f624bfc134899a98e34b842c6850725e53036226928d1a5528d631a8614944316342924a1f8fa2177c2e984a30772008498686630a5618d46a5810d0c2d28765988b5716d628261d38d428f632b6497f8aee8a0f0a1450185550ab6141c2bc861d0bd61e2c3d88a1d131e28244dd4a1d8c3a17ac3c587b104d22b4c5818a098b2e42ea501c9bf04d22c1a3d7c53b0f061eba4fdc5971721186613486188a0f0a143e4850692af39b431a87ac8c3309944884505858e1862142c3d51472141490382f1036e04e414283d5201e12b462984bb1f96265c50b89fb12ad274e31a832a92af3f2c50b87a988ea34aa282ca2b07ab0a140db8c53097614145ca89250bd6265c1788139095a1f5c3a68b4d0826482c0c3816d087201bc25183a107a914160db850518a612ec14287a905e204e48a085eb132e12b4903895708ea274c30e8d2b13f7061c687816a93a711d41788139228212b49348a8f04ea4a2468949578bd62cc45b7861d0d924804209920b14f2061c93947a9836e04e414289970a0a45042f58b930c3a1e2c3e28a870f0f17dc30545058bd614143d48285036e314c49285ef05e21894256864f0c8e04e425d8999169a104c3c3920a924b18745d2480b85e204e43fdc27f0fa11ea62828b948f0f061c6a54505836e314c25d82f1027212b4282850708ea31ac064816b030e1e1c307460d8c3a1e2a283caf904d226c2282d20705c326941348ae4836f06dc1708a22897f1f2c3d0853a85c306dc1708a38869714243d442e1850a06dc9038a2b146e285c23a82e104fe4442170d207050a06dc8078957142e287c3eb8777141106de14282e1036e0d2c5c2444b84b63cb21acc27523b90d2e1a585eb258626643eb84270eee0bc45d29307023e1834139827f169a46ec25d8a911a5e14145d1434ba40e2dc20dbc285036e2de410a899708ea17ac9478fd6842b481c5ab41b7850a0b8422581b7069506ee2848528836f11d4213861f0bd60bc40a382cd1016274c3eb87d50d924a0c8fd89250ec21ddc1ac834d089a03344fd811f00d21834139896d0ff62a3c8dd84bb097e04ac35685050cae2a340e88507042a06dc0dd49fb884e46ac54749d38c3e46da492c4750c3e4a0c535480b88ea202c4cb827f084e187c2f585ef0c4a1f5c8fd87610eee1134064860d023e306427083c9078612ec13180fb030e11bc08a837500c636640448f1e9017265c13f861f0bd61f5c3bb860d023e11d430f84e1255a12ec1ba909c8f530dd47964505a32e155c1ba86010aa2119c1298fc286972e4c97e861f0a0a1ea42f5861f0fae1ddc21391ab00d21b2490087d50e02051c166897b10162a1c13a85f705520a348ee81b700760d2a3d4c5eb25fa1b249008993124a2992282c27f0c3e17ac97e87d70eee2e4c21385051679183617887d0891f056408d444ba40e264430f85eb0896269453c82750d92480414681d5126d112e22592071322187c2f582f104fe2dbc1d387d70eee14142128c770fa212ec247450585e2280c8d5444ba40e2cc21a5c61f23761ea48d5817f0a0a02c482c42e1850a28744ab920713ee0b844fd834b141627fc50a8a21146a109c1d3844a86972874142920705c227ec4ab89f7143e403c30689d30696272a4e9c957143e403c63889d3069627124e9c42706a2112c78b83a70ec230344e952f1884e4c3c2254c7192ae0d2c4e3460d943a0a1490382e112ae27dc50f900f265e18344e449fb93ee28144fd89cd1452283c6388a18943b0b841428a1c88970d44207844b07a61d2c3af52178c3a4a0a8dbc577242e17dc9784c7186a22c762fb8c70943b481c50e8b1d236e26645c28b4d165211cc98451b7932e46da90bd2170b1615f44b452f1884e17ac13a86090f8a1bdc3dd828d09f241c290bca690afe258a8dbc475251e4a0c53e8475250647ec535835114bd2c769038a1d25fa2c72638cc711e2d2c7658e8b94a0b304ac915865a943b2d844c88b7125e24a3c9418a789323) (q (ReplayFast.packedGroup 6 0x1474405928f232e255c4b082690bce27bc0ee86c923c2480497849618c0a06dc4ca8b6c92af147427989f912ae26940db84770c0a202c13f86250966263c0d184191a4618d4319896093f313f428e919710164a3c2f381b712ae27e44dec605132b192481c49578bce472c4ab4965975e475a4b0d04b07c91476903851d232e25944de89bf0bce187427e89a512c225b44d485f719cd259628e84f3232e25944ca928f25a9265650a899508ee28046a58a5e942b0bc40db81a30966106427784bb12ca265450a811f0fa205ac7e185df0ba64b1c1b9883b0731285630e85e712ba29f46a58a228a3b465c28e89c1124a179c50a4965836e12cc82c451da40e14748cb89bf036e295c4b285e71a6e263a4b2c95912ca09d4629451da40e06dc8cb84f3164a4a3c52b8d1d1c5a28dc59381dd0a3938b60db8a5723e6179c5008d3786aa409268ec99516dd332e300854e943f38b414649fd836e12cc34144f3a40e13ca099c03902650c960db864d034a0bc4184832489e726f4279928f1ccd26f659281b6931718745b7475f86ae34da279c75f131626f42e581b709660bc431284f30b26191c4fe8b71170a47ec1ab8b4c93fb06dc2ef84b305e204e463984a309ce0ee40b68021011113ce0db8b25258626f413f85cb0bce12cc178862513fa2e1421391fb0fae0d543b08777089a03240d1816b1e3a047c2468c1909760e84279863507ca106459444f38966191c1f184f2942b18a437f930e93fb4b0c4de89a3142a495453b498b836e12cc17886252142164c0db82f109661894850857704fe2c944fe928f14ae262c5b749fd836e09fc59282f109661894850857704e6295c6298ccb143e109c4fe8d1d06aa263a50fca1f1351332e51184271a3a0d545004c53942e343c5c0c1dd2369262e5c184271315295e25981a32109287e0ee92b503ba18749108a56932b485c50b475f8bce06dc3af8a1f164a314c961899516922e041ab8f170eba0f5436449958ebe287c62981b7164a0bc44ca4c538ebe287c5b84b258992314a50fc1b709660bc4312859321411d7e0db875f137a09849848fa516da2e046658419143e2c927d2c261261226f40db8b71199610645c2842721f62ca2665c1b715c319340d284b309ed27e64af87b90f2a4c1a3afc7c9036e3f441638ae126124a3c0db86490bfa18547e8862505e212cc8cb90a10bda1d7c4fc841907c6068c2788f1d02064bcc212898b8bce248c1aa898a93f306dc4c3c4b30c921ec60d184f68ebf2b8498481b70c9217f430a862505e212cc8cb8fd1214217b40d1908509e213dc25d83e30fa23c7408f80c902064bcc212875f1a3a11341aa87590f62261a3afc0c91a3a11341aa875f0eb21e543b78ccb091a07744fc4ae19f4a2b8413489a09f4b26942f38fa4a5e7178423684070a7a0de295ac355075126565c289951699483e3d887d484c309844e0475197561d42871c5fb21c543ee1aa8d1ca1c719242ac8614a10b19246914d3786aa2c32606c59721f506de60681b7171a06dc6068b9d240e421460681b721c634dc2f28a31136e30c40ea894aa1c715fc4db4d3788ea2d9a606d2b5172630342ef8c4321c634dc95a8c0d04fe483c95a89b0a41f15ec30e920f24aa29ba95acc0d0bbe4ad4621c4b718854ad695a908525e611d45b752f3981a4ad484292f304fe26fc0ee8dcf151d4bce51b92b5a40e438c8428c0d04fe34dc23a89a50af6485e30e925514f134de8719085181a09fc1398d37242e25b269bc57b1a6d438e4b08c0d04fe275c84285f721c623a290bc57b242d27f630e827313f9499623a8a1693fb179c4fe4c0da40e303292dc61d2569455e932851aa1db18042f08f358a1e3cd2606cc0d172642148768c0d22ad483e2bd91f38c3a179c0ee86c924021e4c97951578af618742f38b6113621b24900879322ad43b66068a2aa1c713f42bd91f29ccf179c8714db99cce146a1d4cdb9075130369039085036e3034876920f26124c0c947925b137e4b565479255146d496e94784750bca13f492d91cb25aa275a92dc9a9084e496a984c2f12621496e2f2896123f225b2907c57b24b543b60db920e981b42142f28c0d251e43b47f2c5e5134a2dbc7d2d1cb142d303684285e5036e0b8423a8c0d137e496c9848a36981b4214170847505e204e48f88211095a179430e857b0d923f943ae83a109463e9421284bb1819421684281b7173e421498689c0a62304e43e8530da61a42144de85e7124a28e40ee86290dfe06848af8a9106120b14190530da10a4c344e0530f947245dc548530da10a0986584826112a126f62c4857b1379455e2f3858903ba450c8ab8c309faf11d42f38fd6a613077461853079d9a234a97fc76f09c1399e3ca8e66a1f716242f387d521f61e6c1149110a5ef06d434a4ce784ea339a8fcc5f723f14bce1d492f188920a4a967c0c908b501fe03f8f1ca10b1f2484251c783ba471a956c11f02d54a7667f8ecca51b15643d651c7a38e2582944c5e91a5549ce1aa8b30a43f104c1315085a10a06dc8dbcaff04d226da842c5e7036e465c842928f236e09a44df896109fa1ee43ca8ecd11a9483e50b921f16dd46de2f38983160e472c4f951978af2496a89fd36d17563cca888c4fd0ae542ee0ed8f2ca10b0bc409c84ad210a17f421c84a321fa0ee4010930d0112) (ReplayFast.packedGroup 6 0x13dc9fc93fb19ae4a8465753fba7f61fa4982806519ca304c01581090136053c95d8c68a7f318f431984f7099a17bc2f6803b27f24fec98285631ace30cc084809b029e4aec64253fb86f60e5c23d8d670eca04249308edf19094fe62f785ed19ae0e5c2b1499f83b6267a9fbc1d712b14fd62f785f116b224bc0ed8a0ea7e704e48a053f186ea157297cc1db23c7160428f87990dfe4be48f14dc58b0237129f7c3df083d3a6e2c48c8e9b9b06942784ccf82f23a6a664cccf1b9a33229f6c76d0d8d4fa693b872a9b9b134426a8dcca7cf0e446cf53e583023b6a9f1c0a5265d40962bd90249fff41ec3e84b8b8bda17c44fb85ef131a07745b28fff17154d2601e9348860b14d418246038c060b0a9f0c277042e0b629efcccb21160dd42b14c718bf231c23c1c7830de94f7605c8ef2892f4cc48d243418682125c1df4c8f83ba3712633cc8f18cd4f6e11182eaa7b3076c6e250998c3e1b22729c58f0a4d309661280289bdf42646f78e52a133082c1069098a7af028c9eb427984f20a3a5dac6310c5a09245da53d7814e02ac72153d5809e028c2ce53d3804e007c17892daa7a306f451f53cfa73608349c953cd88624f2e3028960a79317c431184a90c8d4aee057817525754f1e3208645049935fe19883af1afe0d72044c04101114f160248088a787040c22d51b1886231da58ec475163935966b2847723614f0616380fb02314efe2c6852c9a930f7c6a453bb8c7e18f40b54019880200629dcc09900b94cce2fc81f526654ed62f4878aa767008403253b19d863d140a58f50a75f13241dd48d39292239c0ee88d2a75707540eb8a2ea753049c4ae5293808a4a4a77cc20b1df14e6e018939a8de31b0c37853a784164cb29d2c02d00e54e8e8ed8a3ea74302cc096539f85ea05b29cec483027d4e4e9c982709f4705dc7d1539b841a01629ccd2630db94e5e33a876b08f54e5619a83f906d54e46016805aa71f12bc27b52df84fa0b5a376c1af04521bb2076c17525be03b2342c7330d094e3602281ef03d24e262c78524a70f192427b431d81520c7216ac38305a94e1620183f709ad0aa6028805305510a9615482a500a2092a8abc0fb023537166e285af22ad37166e2860aa3f317ac8fc53818c921eb29bfc0f908d94df62ed84a306860ee2152c2a50552060497d537b8bbe174c2355377898204b493e877aa6e70b140d08320a22313f43ca87a32222146a9b7c3df08414db605180ab1c614dae2bc858312514da6198803f0cb54d9e0ae813ea6c7013c9ef5361a43608129aec1831db54d6e1ff8d8aa6af0fcc6c5535387f20cd41b45351816205cc096442d871a0f24216534f89a205e47d4534b817e3bca298cfcd010d0c7e017853086330c7c18c8646a6930cbc1bf934588920d6a9a1c3df010e00841db533fa67e1c8279fc4a91e7d334620a858119a11b4e2c186d2a6830bf499b533f8e164cda99cc0d319f94cde13b82d69cd7395c29b8e6aa66709f417e82a4a22344440e793318422092219bc3f3066d27f604189fca22315ec88852f18b2240526acc57b1ab138de04e8e36994f192465348df894e237a703c58f25e134be30e8d2e87d301447034079806a01e21f3c3e90c820f9a794c44906bd0c0629b83011e514cbe1c5803300b54cb636a86752657016400281f89bab01a46ea5329808a4842935c2350d92480493552138bce484a64ac5e919294c960699334a64708841745203a4064cd25a4c5790b062d22990ce33202e40dc8118fa704124ac298dce2f1d4d4c6607e8df0a62f03f498ac37908d930964d18c24a62303ec63b930f8bbe322a986c5d10ba6031a358c09d0d614c262ee85cf05794c1e17a81a5107d4bce213844e94ef180c2a84a5594aa29da1dec3bd01dd4bc628681e50a4d4b7609b80df02dd297652e8b08a5ab09fc6294a1d8c0a287246fc4c9189d237647088dd06a2237a961c6210c3a2b3295ac61f0c422afa92ac43508b1409e30090269c23188c92a4bb581de38445da5255934635b621c8d6c8e13191c384816c854700e415152198bba14925f4c02317d1485e87c820b1d2d47ce285852a9c23095470851d78ade086a330c66101dd472e1a083b694ab4b7423c8a54a36b39c410590daa32b46ec5d0500f8bd6403a87dc0fb18a6096464550e982b6057408e508f862a4032842d08f1d4e40143e0910894bb2b3c17e8a9094b301b41fe919494ab295452c847514b941862c5892aa0b3180c4d185e09483290446d5039805e016a725c8fb12160bf448c4d579aae392c10590929f8707545fb4c258c0a409a4c2c98908ea26124d7c5e5151a30924d1c2811f8526364c689af08e6268a7e9c5e520c13f0e14180289f4b39fc10590e89e2f09740774e67a24a45ac16890529c5b103c26e459b814a166a6abc20d040e395a6a5ce730416437a68ec605087a0a0c2f04ce7828a05ba5d7d2ef175d314e3029218985b03ec15c4a858bd630b253bca8514ed2ebe5948b7108e62e525b6c1a309dd000602a800094af12cc8504a4197ee23f250ac0bb017a17824fec4b909e90d1621d834493f309dc13a8a4089b7169c26d49ef84ee11d4835499584de23a24b8c477142d258607d846c92af3f4c305451d8b063352192c957064a14724abc9fd12ae26fc279895712c22dbc51b81dd12e211246ab496189e6))) (q (ReplayFast.packedGroup 6 0xb349af540d88c63af40848de7281a503e12e8ec8a81b100429b940d0ffe3aeaa06c0a12817041c757540980424742a03c1091d6d501629b832f08020dc263ec1af045207849af8c7d266d38a6a028e291d0d50161be83811d3950060ea8a30a7fb2a2c57f82fd1591486e22e846124354fde5728af908ea2c224d2c9c1136211d44d24195814206529facae31106034c4f84c8b9346322a9f8c60508d50e8e1d18f7ea7774eec7c383c91d814eee1e783c31d7d4ec60809227a44e357a3fec5ef0ff94e4e0108378a6cb1a7c96687dca4f3058492d4bbf81322efa92dc04701d1489e03c8c4aa43301e46ec51bf97e6445603c8bb6a1ef17b41658d66a14f331c1f48ef9802e0da2739d0a721be08247394dfd9df237f26becd7d1c8d31be90c81ea8917109c637848a9ec7383c1058f62a1d3030c09e501594f22adc17e8ae49d33236c46289129b37034c88a91dc9ab315f492d4cf183224852672c43121ed332620984dc997b034c8ee46cd8d9a4ec2657c6410d05324e2f38570991f16448df4c1d8296065a5d4c027004a0a225c5c4b51d3249ba517c61d0afa1e2a514c57b21752846012843f027a2f924d5c58f2029267e28681e524dd09ee30e85792479032e13d80cb051d256e1ab8d5881b32fe406c8dd092634d942b640dd8716367a06cc3851b6501e606485c30b92037406c80790232359c32ec39508d901e603c80d901ba17bc2e185ed0b924fc4236407980f2044432e80dd0bda2fe4642802f015e028c49840d980f2178c08882cf17f200bc03c80dd0bda03642f1865d190a02bc2118dd1014a24c602d866f24c24f940788d83052a0c6c165465d81b201e41bd85e3022219745fc838f084637422f1c5ef0bda158c6b340dd80f2041c6b3865d01b90d7e231839881bb01e408385e300f20374083810517aa00bc2f785f106be07ac672893111c24fdc508435f862618fc3198227064609640518d0300b6082c9c940dd92b601e408381051ace2f5432e899f1a9a028c0a38079020e04145ea802f063e016c00b80b10ce219d4649872d24961dac874835b06be037423e8c1d0b0e323c3ec465d8bde17b432e499f80f2041c2f1495b80f203640d445e38892353206cc5ef0be2178c5b380d90bc6256c6e285e327e9256e2f785f112b6076c5b3495b8be224da2f1c0d900f2068c2f780d30bc6232e45a81db106d178e03c81a301b2034c22485ef23c622d2249c5f719e1036624985ed147217c406c85f1142e170c2e4846d08ee28045d4837512ae1f142f785e3145a1e2a249c079020e17c46a680d98892285a03cc0c90c7a18cc2f68079023a04546578449092613c407d80d90595124e0648079022a03ec65788cb0926256c2f681cf019201e408e863f0c6618ec1659223064d256e2f785ed12b611d451788e703ae257a4adc5ef11ca28940eb895a892732bc22480c900f204542f780fb135632bc22480c900f2045408e863d0c6617b4165849309e2036623180d9059e367a06cc6330c7e0364193449380f217b44658caf089217bc4cf8a29144a27342fb8492933f03242f6811d0596112431f86330c7611d44cf9279064d267e2f688e70bde2f74675804903de06f491348cb995e11240648079022a047431e863f0bda034c06a940705960c4c4cf8171277650044658b8b00fa332423185ef19d6366c65e8bdd03de05e40de8c09244f082c6864cc98bde18fc3198ceb197a2f746c481ef01420c9c0de838704ba34349fe8da2971717bc4d5c1eb19d5232e08a863f0bda04741658633064e073c2e1863f0c761724a028467244617bc465847519924f9c5c548cb9196489c4d5540588c6096412e8cbd1a1a368c5ee8d8901420e1c1048018a80302fc2f682cb0c7a18cc278940509920c2c0a2499fa80e500403c8caf01a6267c2f688c0933f032408a8275133d124e2c08492a80f032403c80fb0229500665780790bda032408e82cb0c7e18cca008326a80b18cc31f85ed064e0b2aa00c5ed280211d454854038b7a0a32a00c0c9023a034c2f682cb022a0c4c06a863d0c662a1c278846301b20b3c66b8bf91b6602841c393ff80b6493c0cf40d98c6618f427b837b04ba036412c8cd717f236cc6928de301424ff61058018a7f3076c3df4caf819201e408a8caf01f617c453c4caf8be2285c65793f58bda17c45b84caf84ea032403c8115052a267e2f6811d059603ac31f86330bee182c3e18701054e0bec1934931926217bc2f8899f119131a62f785ed0ab924c62f785f11261304e1c885628a734e5c02d44c38142016a06cc63f0c660c9c2f785c70b8617b412e82591fed01e603c84491b3e01e422485c30b920b3c1ca85391a9901e62f785c30bda172403c8cb719ae042423683950ac501e69fc80d927ea135403c81091ace356c1cb82ce80f34fd426a85c30b9211b42619305059e30cc6e88c850136107405783c100f1130e1ca83931ba10b3e2f785ed0ac5036616784c319f233940848c69015e3b7c34f86a724961db46579305182600d40a780d8995f0dec1cb847b09aa33d2261c5c30b921fa41bd8caf1ace04246428edf0d4e1db423d84d509863742657c7e9008a4a8439a837b195e04246a68d5b1a9e13541f9847b1b164fee93b8764995f170c2e4846c859f170c2e48cb719ae32bc0848045059d4fe631e8633099a) (q (ReplayFast.packedGroup 6 0x1b5475994370602379c10586911d265052348c0191d7a118c76283f50806300476040198602379c99786911d821b5475983011bce082ca1b8019180308b476446918daa3acc1808de7283a3b2498686d51d660c046f3941d1d921a44a0a4495892a04fa348c6d51d6601ac1f983011bce0e141059437009e1a442a5c1810a951b5612d8ec9284e096475c82531d6a096c76494370602379c36a837b17f63ac47638eb707223af47618ebb288230025fdc06b009e00c41068229035e0174337867725c61bcc65d935f04e20bfc2cc87408dab3b1c1298eb504b63b246038c030daa3af42a2837919360cfc75f856f17f63e8450e81c51d6d2fee75a83011bce3ac4123820d19711b561808de71d760e045fd82531d6a3abc7d086d51d613abe1808de71d760e040198bfb04b63b2420082531d6a01ac12c8eb91d5e08347588c011d6d3abea1b83011bce50ac9b14bfb84b62fec7644cb9845223425fdc3011bce3aeca208ec2918f107c3f084230b2235a22a5d40b1d550c061808ec687d34e4c03243018a963b241808ebd072a4ecc5fd4301a80e3aac1808ec128463abca1a8ec300270fcc0ba838307d2004c853454b8602509a1f4c3831e990c061f4822d1d92501c1cb8065004250bc18043e9a86e08b47648397280e3aaca118eaf118e3b1420181751d7a474400f83e91d7650141978eb306e214bc2a58cb89e9b05d4a1e4c2987e60df46144ead871a3b0a749ceab03024ac2600c4011d8650dc1c38c011d6a01ac7498eb3283e0062749cec3070e09647d08eb905663aac0c090a6980350dc600825328850c061808eb2980b10041bf832f287930061c380191e9908b67618ec71d6e3db49d38de71d263abca1b84051d5a018433b86f30b2a3004602825d04ae3ae475a87b5045a306a9d3d1d1072e00840848bfb118e11ba7b6c25b1d66082ca198de69d27508c6f38e9304164e9a749cec3286e095c7b68eb50cde3a4c9d3c25b1d653db6a118de700c23ab61c68eba9d274a045ff81071d560a74a0a47e1883e12c4211473d828a3ab2062c02501f23aac0628ebd0fc23ab439e840107fe0fe41f98ec91d8a3afc760849b076e47146f58eaf0832096c12e8eb31d72231c7498de68e7b3db475980c51d7a03e47559437274e3b2429b80111d72095475a941f25961b6439f873ca74f3db475980f91d5602b412e82571d723ad40c0829d14893db61298eb500d650dc07c8eab04b23ae40c08f6ca65f0e0475d530d84ae3ad27b6c0ad198d1f8607c811f261a031421e846c818b50c46f393a70a5e4cbc07c8eab004a301c6018f6d1d660a7475c87e1011e05ec75680c3018a095475a81b5041607e4940866f00c20dec8f28ec68fc303e4755932f1eda3acc14e8eb92862379ca0b93a70a5e095475a943704161f827b6cf6d274d50c69d38375003a0192a0bd431282e3ae2a18d3a7265e03e4755829d1d66152438c5417a74e097438c53a7804a0de49d394451d814e9e07c8eab274e0604a0b53a781f24e9c6f394351d5602b497d91e70cea50ea9d3c02506f20e54763532f803a4cbc9d380651bcd4e9ea1b8025265e0de4297944723ce4e9ca18532fa88e479c33a932f1bce5114760943728754cbea2386a728460e4c7578ec1265e3b0aa23c0f91d5602b4078544587223b1a2a5c2950409151e2a3854b0bc1505ea148eb8a81b082c02f532f8e7e3aec99793571d794cbe763941309aa061ca1a83951bce3aec99786750d86505c12e940d0339510ea0f8eb2a88300cc197840106fe14bc1b5873f0cf250fe051805a9e9b094c75948c79d863b1c9508f4d1d7a3aec197837f1d6e508c75780a71d6204247558175287a1004764825b04ae3acc75a8247040e231aa1ec3e906d1231e11488c6a767008439a4f4da7660de47a694319d663db62a28ec69e9b508c7578f6d1d8250f4a1883790a5e118c75581751e9a3ae4a1a87e104aa3ad2a1ecf6d1d820fdc7648bfb1d8d3d3614e8f4d03f53db6a118eaf08c63aac0ba83790a5e0c04764825d1d720a7407982570d4a3ad491f8f6c8603508c7578eab02ea50cc180543ba65e3aeaa1ac0a5015250d2a1cc37d043950de05380a3286b3abca118de6a737028c9cd5409808a07bc284938c997332e403582531d69470e0c0942c98fb0cc41d7429f87e61d4c95b8d8a83fb0e4c9d991c2802b1b6439f865e80230604028829d00224af407a9301002a07f2008c00f00220a7a38ccec907ee100420183fd1d823af47628ebf06ea47d426484228dab091c114820d118d0c0618087191d7a1b54a1a852f2386502476346d58da21b5496686cb23ce03cc97d829d000602cc75c87e904aa3ac463e8eb4a86b36143f48eb08e3314dc38c873da80a3aea38cc73b0e7a479c91f92fb002a07e2180c37b07263af475d832f08025014180873b002a1c62a19d431072e3b1aa18c7e9040e3ac2a17c3950a8a0de2a16c06b257948ce91981faa857060475b82b31d5550a62d2940ea84f16947605425814a0172a11c1111d6d5086200836e8fc301ac3f0541f840e082c7638eb11bce16949508ec0a83b02ac10583850031506e24d91f4a8333aac2318ec4a82f3abc0bb941584ba3ae2958d2b11d553c761788f1ca817502c75b540d862a3ae2a05d40d2815504e2d28ec8a81b05e40bb8ec51d72503412c8eb2a823) (ReplayFast.packedGroup 6 0x504ca0b8643278e0bf483884c9196b15e465a54198af222fa838cc4f023e1e043df91d520e1505e2bc8a36a82b09bc475541385e6294c13788faa81f15e442f540b876a1324276841908d1501e43880d3156550161f880f4996b28dc5c988bf159a2a3c5b782750322034c17e8cb4a7f71e0423553d5966222545068aaf14d6034c13a82fd051e1bd437b92ed0e424d0418b811f0322237c59e53c78b0215e45ce4c9f8c8a327a9e2c5fd17ea4f0c23644698872313c3c08468a773174c236514fa25221925cdcb67229e22d20a1c8b1146e2e245cd913516c5030e0618142a0cf03840738028983b05cc60e424594420912672c4b120cd33460198cd0802702a40094a118be233921dac3b5142106560ba8194a76701ac9ea43258a2a0c92279c51509e51ac60be86b09bbb0fe46ee4dcd8c9a37329d3c3f328714e4604c9390a74b00b49dc535182924d429c9c1591d693c5e2e685d50b3e154431191f51e2d3fde7fb8562a4230bcc1284d0f8af6343a618c5eb18613f5e30f8fd68b6f17a42db4f2d8af63cb211bc589046d35b63118d6c9a4712c4691517583d607bc0df93c69af735ec7658e78a2e7012c9084c1d81363072888c205052a03d215ac2ad056a1aba7b7c4b109ee18d41f24e8f84564e9224ac0b902be1252714c49b077d389e2e88f6e92bb257471483871c4d25764ae9111071a0e247475111a2e60e3c740495d92ba45d2606c4b10b1a10641f245718ab6252c2f385970af2187460690250ae2306c3dc88d507420f0c202892b0b222f9c88842458a52149412293c498cf0d5c23a8c66949f188c2568a4e9af306dc2c88d78a6cf14542ae532f81ce115a969c58325a54c6610081cc8657193417a832aa41f049c90752ad81924ab2986c3750c0210c42334dcd89663732351c4770d454c2e2c88c48a31316143644dbd8bde36f24aec95d23114ac62ac8bf0a53b0964923445181a61142927c0d302a133fe28d8cff1fd549365c28127118148de5d1859717494786255858d076a0fb28d1c60108d9456e57280d311090a262c0887c8183030414450a780d64c2a84fcbe91ec92ea65d486ae9fd709dc1484fcf8dfe3faa2e0d1a30b813db60ed91a31d990af694382bc9dff160c90f4eb189f63ac24b9c5e912e53bbe77f8eee9d8f076c7634eff9dfe3d3613788d49dff1f244c1479f8f3e31c2777c4cd13491a1601c835b0d0a01d2763c5eb0f7218a43ca86ff1d8d3b262c481dd0f221bdc763d4030a352b8e5718ec5858e2baa761c7ad059534de0ba8196981305d46044a1f84ee287a493c57b1a6d247e2f792f11c2104a61fe812892373a141e28e828397246c0e58926868f05d41a341cb8396246c1a8891e9237246c0e54ec1879e0f248ad4ebf88f61d943b492770d820da404a8091032d3af61ff84d106d24fec23d4ebb85fa2b4a376c0a7062a0b443764749841a1d226a8c3fb09a21302668c38d269e493c2614a5b863a493414d46a181620c7a0b2c3fb02c914660b6804702d510ae025804902dd10a60da86a10fb9077e36485b50a31064e1ab8a5a831b11cc2f5841506aa16046a88cd123c2248c1318785270a074c0ef84290856064c0c6926c9d73161c2be8b9c9d6f328c5eb4c7998f2485275ac0b9027d342e02380868db7076c68540b58072026c0a580b50259083e30586db041d3ace98c8c5a9d630d5c7954eaf8b6a46ca756c2f702d53aae4a081db253a0a32749c43b06ee11b2748c04b008a04626f3cb790373288c4a081b91bce386c5ab4de78bea2dfc2fb8a7d08ee2c641ba80fb1be232e45be8c2f04ca26a265cc58127b130be2ab9388837325042fa8b7f0bee29f42d985af0c1e1f143c886f71d9a4a7c5be89a90a12163c6178b570372032406988a901f6068c08a82f7107e34c49824c2f99d248ec0649335157d301e7af8714980716b4968460384a6180a10fc21f1dde08a477f4c018c6a190c1914bb988322a8a4aece2907163a4239ec591083d1c662cb85a88dab163c29546d181662ee2348c61f0a9717a44ae445587ea06143a043b181724d9a180c0a7257908b617a8326843f08c4115909e83930f7c7e7413181521152094c3310261031626984c48023031475c801128523b02062c54b018a3ad40088ec104ae504a062c0111d821a4436a8eb30602379c1059437009e01ac95e86531d760066019838b2849004611683011bce1b54759820b286e3aec0198011185e1d12008c1c900323af4062852f06f20cb40088ebf1d92300438c82551d6a15bc3488867075d03160088ebf1d92006475e81c918021c6412a8eb50ade1b5475981b50d220c046f3820b018a4b2c36892cd1756087c166841f07820ec424181290e79300636a8eb3286e004475f806d0602379c027869104163aec01992368e333ae40c081852831072600c94451d79004600c8ebd1972006475e852f06ea1b5400c8ebd0e32097c75c833b0d223acca1b80c5180e300c8f580111d56117c0e4802900561c6475c80191d7a1a44a1b86d51d66004475584631d8a06141808de70416013c3f992368e33006475e83011bce1b54759820b04aa3ad47638391193614bc9658ebb250200cc3378ead28191a4600c8ebd0d223b0460087191d920ff475f8cb9a88a326a348c6d51d6650dc1808de704161a447498eb907ee503a38cc7191803)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c3668fb3022a30dc950869f20ba4b6410c4a598206043c7d98e45186e1a7c8f392d90cea29624f1c2cb01f63ecc61b869f23ce49f496c924b0cea278c0878e4514b315b49c883c120fa0f241c0908723ee420a4f1cfb302f602cc666806f023e1b347a8812d1cf200d483e842700f60f441e491b8935f278c4d749f98c0a4a1c64549e385ee089c07c906f029605cc00d802b006a03a47b949af9fba30dc94d86c1183a41ba2e2c0990b89237e2188a110a7a468a2b3c3c50acd1ea68068fa7208e296482a456787e215aa1dac37b00b905460a886b70d6648043b792a88287369c655413d874e278a002c6390c8a0bbc00282f711be1e04264870f281643f423740058c8a10e422982f305de0bdc0028143027a17cc3008605076a28ac4578ac516c227e43108cbc876b30fc80783b50c4241c44ef43b5876a22144f98c6315c90ed61da884f22f622821dac191135e1c5423a9014827b050c17982ef05ee001421c8645027a127c25d8c9f187e403c21c83b51456213c4f989df142e064431087a8876b0ed44578ac50ace2d821dad0710c4234d43c587210f0a1f146318ae5283a497c1da8baf01f60a648c38b6a9a6b21d445086211a1f11d496844d7818e3cd209ec2f705de328c0a1813d13be2b146489070827b34d42f282ef05ee343c09e80ad0936328c25d8781023e050c17980050c421f549768d4713e64cdc4008af9110a17943eb86b90f161e146488ae527ee456c92792831e72135c7c48177031e50126a3c0051a6a179417782f70c421e2c3c28d0f194612ec6a38a2b109e497c23a8c91142d351e310800505de0bdc69a8ce3039e17943ea92ed023e4cdc17d8a85042209dc8748ca30f0210e42368c911a8e22bc22688a108ea507c9174d478bca1f5c35c82f7197a50740a9806f048d34d617b82ef1946047c0a182f3000a23045ca8a3916122b3c0c885eb0c421f5c35c8c91249e2dc2687c2f705de1e0465ac43908d530fe4608a39159e2dc42b3c6210acd302e2f28c0f13bd2b4612a8246948725441378b0893cb026c03b496185fa4b7a226c2fd10c5050e17b82ef028617f421c88df09924fea0a1c2ef05ee050c00282f3089a277c17982ef05ee00140a1844d0c8a1a0c55b844d154a18e4322844d10ea10e44f28ec512c1279606992570b722abc562828f03223fe437e85b702ae047c3c483cf1a6a127a4b0c0d324ae17ac31487d7197a1bfc3b0827513f20a4c6cd8a6b1ff2073c1ab811f284a290a226c6390c8a11322b8cad506a22b42226c683089a213c310899513c627a44f285e90f721e542b889e119424a344f58eb113d915c69da87850bd20d442078473192a13740a78d46889b1a0c226446990ee11cc43d444d8bd6188476287ad089a338c3ea8701110a232c41b88630aaa4ccc45d444d84ee17ac3108cbd0c524774393915b283a0ed680a8316828718e43d682f305de0bdc00281430c8a18e42b88555076a11a4a0584bb089a247e4ca89f28b4709dc0ed8d0e889b4b0c2d1844d04de252a226c44d117e21d446582771a1d1136961844d123e1a0c5b0491f8bd606449058ec7082a24822d1c9191d8e2bfa2b8c6390c8a502c0a183b50bfa10e41bc93c508ce11b425d878117ae4b0c2b889f315ca11344424571a58615c4500884f142e28ac2398191251115c61d085eb258615c4a0e87151d8a40522b8c5eb2586113445f8c3f117511362f580d30fae47743b085bf04ee113455484731589159e0698c0a843717a42f588e0828718e43d6928d028609bc4a785711299050e4f98ca11d8a294c961891915fe42ec0ed8ce31541001631c8cb51d8a508c26482f72472160c0029431169903d62bc8b2c800b0bdc32282ef076a247ca1184c9196a48e4179863f0c86089ca1a81430aba167c708852b12c20f941f78deb047e020426481a906f60a547598c5b08c60e5405680050b4603d410685a71d4503d62bc894e800b001471c8e551c92385c7278e2502e64f5c03583f701e90016051800501e23f042d08fbc800b1a7c8f392cd0cea016c00280332172426c2b3821a92c3181421c839112c1384631f82ef05ee32d41da81e70a4238420a1c63f05e60bbc17b9239196a508c264891f286a19141da8583087218c43218227286e50ec5eb83df028614b40f38ea908c63aca754c59f06f6181423691c10b463aa45df8f26a8770d9c3028781194643a408a8d9908d950de17b923928461324a1b8142a873097412d82c2a86f191431f86310c72190c9df84e307dd50d694c8142993722fc5c9913516dd2f9e322864307220f9248fd42309920bbc17b8cb50c0a48e421c86450c723b1407d846d17ce2f5c19d8c9b0bba0ee448f81429937326c31c8ec5087218c4608814297cf1324302863f0c62126c8748d6d0d5e0de4284842317ce3d7a759ceb31c2150ce04e856aa863509c506542f973628c2a15c57b169550a6515912916c1509e59e8895226a2cc2a12c6450c864df42955423996a10e432282f705de313c3c093f0a83f18fc31885470585050e2c085790285240e481857b120d50765b081911141504e06988aea7ab480c927507190ea2adc89a8ace996b48e42c182f705de0bcc838941327aa18e4322940b1969501e2bc9407146d2b062bc8ac0a82715e4550507185e641c42bc8b06a0e30bbc17b92390c8a) (ReplayFast.packedGroup 6 0x30dc8f382b71c1a04447b940f38c8a18e407684f709da12ec177800505ee0504179831101e63f440868107022233a4090812504963d147068f391f1e30dc8f382b78cea4f8c7c0424b93be21d40698ab6824b049410982fd206e458c7f48e7d186e479c33a93e322a5084e4eb886301a629e2092cf451ef2113417e812714f904860958141152e21944ec8a9901a63d147068f391f1e122c0928121056d03ce31c83110c8a13dc0c384ed097605040798aa51492277c567887504ea311c2fb8d130192084a079c18701e6092c17e8c47249a40da125c18714fa275c4318127206e40cc0a8810d0427034c674901481e703cc0868ce902572bbc4f98ae522b6050a079d033225a11340938aee81db0bbc00282f7028204ac10980fb1f4e0a5426682f3044e40cc12580ed1c66028c9e78381030203cc18286a4870340cc81b82af2046082c47e87bf11b503b6088810f201a3d1405380af01d9092e177800505ee0504095821301f63e9c14a8227049638cc088810f201a423c7a286eb206e3b749a1825d0f51092e177800505ee0504095821301f63e9c14a82f30146092c81b82af20461f04105900d24a60d9c0c1905084970bbc00282f7028204ac10980fb1f4e0144302829505e60bec0c0908f01e60d9c94d905108de4dec16191f504a6411c81683fb2859084e177800505ee050409584cd05e60c4481b90330426423c1b3810d020e0444828846f12ea3d147d38e3323ea3b6c02880a3208e4a6c03683fb2579084e00282f30c72089c1098ec3049638cc084811123a2043c7d3900d005601040c08edd0d9a006a125c2f30596191431f86310c72190c11380a3279e082c80b902309c6096c7d081bd0ab21514817841f03de008495f421384264034086810702223d147d38e331e5e49449f2421382ee1bb2095c6390c8a04ac27884cd000a0bbc179824b0d5211bc1c091f523263fec0bf8c370d4e1c7412e821309891aa607d8310870309541c086b1200605fc1fd86a90efe4ecc4f146b184aa0e040bd8c370d4e479c38e86a90d624ecc752811122991ac61fe825d233d0e068918fd502fe2a52125c6450c7204ac27884cd000a0bdc113824b268608fc121838102fa1ac43788bff14b2448c54a8fd497ff43147df8a95890e0fec7308c3694b306bc3ee86e10ca64a6c9cd8c3713c738840888fdc8de3446485e8ffb035e4d9461b46b1820e041489e817d1ce2013c051914d00d2121c1fd8224870345a48ae911302fe121c1fd84c10efa1dfc94d93b3186e39f40828fe8849718e4322812b09e21334002824b22d205fc1c08fe908de30dc8fa86a722ba1c74354c48707f613021c0c1072259092e31c8645025613c408f800505ee0bbc179824b013a0e0498886b10de23f7407f914d0d52121c226886c8de337541fd914c8d6318e41c08645025613c408f82270de203fc08286b11ce244cc3548da522711ac600286b08de304ac002846f0d6347d489e4381813a05f431c8645025613c42668005021a041c088846f07021ac437891f5242e3fec74b8d2121f11ac68018ea51dae441a1c0c09d02fa094c12d91f507021bc47cb9123029a1ac2378c069090e0fec1128dd5009e38821c0cffb04263752125cf211e0e0434083811100223b4c6fd8c370146479c6ea867508062a54792825b1ded04ae095824b1e0e386c272824b05ee18e44f183808ddb029c13886f103390e0608d811d069f03e492d424b825613940348e1b099a001417b834f009e0e041258ee71ea24d0c11f824324b6421c834905d015a41f40d7803119b64e6a125c4cd09ca04ac1a7838102e60284376824b1da630dc352929b23ce48fc3608675033a0bbc179939b062a3bb4786823904b20c4477e8ef7052a082c5ff424b89ca0d3c02b812b099a0e0437681151c36001417b82ef05e618e43218227268608fc1218d0b24b6348c0568a5904960c4412c82951d8a37b4842424b809e01a47f4915d222642b48a98c37066206bc018824a94b302840b98315033a4f3c3608fbf135f4a6c61b46ed85de0bcc07d8103062200447bc823f04863da47ab820d0dd90e0602b800505ee0bbc17980c9016200bc08a80fb08c60c4452c8149014226bc36086bf0ca649f402d8ba7089a45641c0915294b301a4841907502fa3b9c02782f7268608fc121908720d2417483e833107f206bc051926c935f05cc0a48fa8869f296426684e5025626bc05882ef05e61b0435f929b24fa30dc645814918c603ec08483111bf639f411f834f1cc9318e17b86391c42278c7694a59899a139409589af14b2322c0b9814918c5322e72281091f652966064812b09ca133417b863901d605ec08a89e3023e3b9c3668c6293c71ef46919304935f00144f18c372536479c36089af14b2043c6fd823f048639940d78e5094b3004411f82431ed206bc7ab49af93c605ec059805100d229640878f51135e318e053819694b30bdc6fd934304863a5c72893691d0d26be034811f05ee1b349a182431f123d5c9b48f808257139470d84cd000a0bdc17782f30c72089c4d7812b029605cc60e801b0d8200d4016929b186e278e4f18103021e38824f1cf3902123832095c06f256a139425d811f13c64e04762831120ea05f452c86cd1ea202c401a8c630212391404c80730cf6066c095844d889a2212631c06f09ca)) (q (ReplayFast.packedGroup 6 0x18e40e384f70c7e18c411f811504720aac2ee8df10a123662155c64505de18e427b82390c861b549508525047108fe34581c7097603ec32286390c0a001417b82ef0c7e18c411c8e1b047e090c15783790a12347415542af85ee11b46f8843d05573d9436a4243804a0084074423f8bca13dc20c82c08473242c4ef8acd159215ec9ec41ff8bba1ce20e3c2f30d160bdc1b3818705de04f400292b50976050415b860501f604340888e1b201e071c38a82fb056a08e42ed85dd1be20cfc06381fe84730bec15b82ef000a4ad417b863f0c62090c0108a1d070209cc156837306ee08fc12f82390ac237bc4118937197a2362121c63f0c6234741778005201e1a2c25d81ff85821efc0ff89a301e508fe1bb859e83ff191432183eb0f7e08fc01481ff04bd071e17b82f30d16386c80780fb06ce0bbc25d82b70c0a00143228643038e11b421e843b077e0aac15782c107d61efc121802904aa3632155d00f05de1a2c25d80050f820e02079c25d01e5071e177868b05ee386c15b8111021a03ec002814108ba0aac2ee833f018e403c17982f706ce12ec00282ef0c7e18c41df81c70f831efc160cabf156e2b341608aae838f1774302802921da316c8ed81c7120615746f742ab8d16117417b82f301f60d9c30280050c8a18fc31886431a3a178414087e305561f04014837307ca15842928f5e8497092c14942ab8c0a0aac19d89a301022a8a3f1c63f0d16117431886050bc20bdc00282f301f60d9c1bb89a3056a1f063df89ab1ebd1efe322864301020faa345c2ef000a0bdc0a082b70c0a04f4322863f0c6218e432184ed09e2122c9bd91d508de47d470d818702224fc450e8d1d021a403c95a868b05860bec12a825d0f7e0de4665841f0ac64bc401481e51b191efe20c8691180d1a2e807829504a6096c101837908321a441c88f5f0e2a092c7c58f9d1e763dac7078f470ade1a2a15cc60505710ade30282f701f6386c87d85df050611b43d48125056e04623d4c0fb022e455c02180e88e470de46f8413d9c3604f2378c57923b91bb617989f28d9b1554354cadd121a166e2c08ec68917041c278413d85e62b9417982ef05ee00142458aef0c8a18e4278818709da18fc318813d0bfa4e047e88ec5020e11bc9bd83910d5e0de42aa859b110a144c54e8aa1147628a447e459b8bd228dc4f5892713c104f617982ef05ee0014076848b15de191431c84f1030e089c09e86cd0b3626044f893f5242a1adc90093248b3711dc54989e10a27049c06993d4827b0bcc17782f7000a122c577861f0bd2191431c84f119ca166c07d810701f204143548b09027a462c2ed8c2f1ebe1b243e3878714a504f631c864509da0bcc0028aef0c7e18c4321859f027a176c2ee85cf21021abc1c886eb0a26476c0e38e7312311bae62d81e70a5904f617b82ef05e604f436a82391f42097a348c3910a49166e31c864509da190c23791d50722149409ec61f0bd2191431c84f1030e3d7c3eb86b90eee2a944428127249e306409e8a36891712ec076800505ee0bbc17986390916166c7628885154a2bbc5728b09024e11dc569841915b2160c34846cd910611dc43b459b800a0bbc25d82f705e6166a358c9af0d81166e5298885154a27cc5778ae522b6109c093848d20161dca245c4bb000a0bdc17782f30c8a18e427b81870915151e51d933913b1122e4428aa513e62bbc8ad8151824e05421c0c0fb0c0a18fc3188df108da34742ef843b0d1207fc01442b5868247d423640f384b61a22076c2f705de0bcc31c822701e63b1407682b51302276470d914f152d0ad617982f7000a03b470d812a855747dc8e5846c82432b8c4f88aed27ea050a076c0f30c7203b4177800505ee386c762900f256a190c090823f12ca0aac2a3860f187d0aae3e2878b04de4daa090c0ed0c8a18e427684f7030e03cc76280fb02420bbc00282f71c3604941c081110916117415a82aa8a8f183c5a442ab8c8a18e427b81110282386c07d8295256a0aac12e854705fe1ac41688f691faa399488f859b219d1ac67d38e3320464db49c54547a06e458c7bc8fe91cfa166c87342ab8c721914276845d09ee0444762900f01f60a540c3863f0c62097c17d82ab080e35cc2a38ea72212414c8028f992332166e052802f04161f8a2a3c63f0c6247948fa8be716921c5215ac00505de4ad417b814105e618fc31882ad04b2094c0ff82b50a8e096c063802906f20dec2cd81e70d6235cc52146b18d6241348169055202e38cc0558bfa8d630b44926911f224e1684968448b81e6048407d86391d8a1814177800505ee050431f86311be211b468e85df0876122c344825303fe080c01489ab0b371574733448b81e603ec6f881210702191431c80ed09ee04447628295030e0bec12c825d21160c5c39087230dee1f1c321848b073237b475390c72212166c8cc448b839e2fdc1cc895d12ae27fa1c0c6390c8a03b427b80f31c36049407d860502320adc15cc46d261e096471342b7856e00841b98064856f03ec15b8e9100c601041bc820315a20ae2090c0f30c72191407684f70242386c09242b7934627e2092c10d05ee0adc12a825918a60a0c09242b7821a03ec17b863f0c624c246168d1d04a6049692d8f65048d04860798639000a0bbc32280ed09ee0bdc0a08ce9049603ec7a28f391f1e) (q (ReplayFast.packedGroup 6 0xb667f88b5685af160456e42b585e605540a980d10c8a1a0c7f88ae482ab0b5c0768153047e034400293350dfe1f3c0aa82b5024e2c5c276918716e50ad60a980d1047e4cd437f87cf05ae03b417b888b09da461c455415581da0bdc15a8155115d0ad60a980d1047e09dc00282b482ab054c068823f266a1bd413b86fd0d721dbc31080ed0c8a47740aa806f0d060b641e58c1916c10b660a980d1047e4cd437a82770ede03b417b86450d06509c32284f507424abc72042d781da2e342c08153047e0344844423f82a60bbc076823f000a2ae430f80d115820a0e2f2904e847f0b5c177827d01a2054c11f8475050508fe17b82ef18d608fc43542d784fa0bbc0a980d105e63fc454b423f8322404c30787cd0f120b5a0a9c2ef13be03b4002860701a217943218621047e286413e8a0f02a61d643e187d5195627dc2c08a251a620b620a9c645000a03b406882f302a608fc4f4827d1432283c21381270bca1dbc9768c19091a25841d084bb139a0bfc3e286b5181e055403783cb09ea281217fc56705fe42722b3c60713ee183a17fc37505b3461c513427d8c8a1a0a11fc00514460bcc0688153047e0644376423f8c42179490a8c790d6e1aec35c875d0f1a1c9413e89f3062e0bf411f8a172362275a13ec4751955054e17b884e81a3136c07682d901a2499451540d189b603b416c82f701a250a442540d185b2001451182f305b227cc13e82d909b6285c17b8227109e1fd406881270322183c6b987c50f9a0bfc35a87710f12054c60c84dd013a159a26dc645259d0b66064864508b60b6417b82f322b50b6613e80c90bca03b4002864508b6136c06982d90cfa168419f812716a24f64496468b8b0229c233ec6210cd32d642cd892e85b3136c069864501920b6422d827d0bca168460787c50cd2190c16c827d0c42001432280c908b6168467181cf0b4e136c2f28c0f0f8a034c19f8127230e2d4a334c0ed09da461c5ad45a78aae37fa2d0c4db01a60324322845b0af209bc499454ba14a081c86d44db819203b417b864509b6116c45784751141136e26d860e89db190c69844db85ee09f400288a904ee03243e286f717ee0bdc076864508b622842d088ca85b309f413b80c901da001417b864508b6136c27682d901a6223445484270a9622d42d0c42720d6073c36a850919363f4c45d454b8cd247f21f5c5090da90b6632280c908b60bdc45080050c8a032422d8b5709b609f4276812704ee183c83587c5039e1ad43858c2305b201bc1f544ed81da0bdca0980ed0c8a032422d8b6089b7181c07686450192116c5d7440ba67e0c5a19fc62119c618a454281cf0d760844123806f18450b5e2d384dc856f15e4968427d8192191422d82ef13be0bbc17b827d000a0adc069886d0c3e4b44160c57910e10ade17782f70c8a0bcc0e382ef050509f632282f305de0bdc0e380ed0192116c13e828384de23fa13ec47510de034c4ee423f8976136a109c4ff18e1071e064886513b2034c22d8a96827b0b2c08b40ed81da001417b82ef05e6191431c813d149229f443189d7024e084c99a81c70dfa34542784213819233a410941c78976275c13b886314fa049c99a86f50ede4bb424682d7084e386c80a413d827a001417b81c7132a09f413788371282049c9a0870d24020a3c99280c919d224da0e3c13d02a30bbc9f5414184de23ca076ce1b01d903ce137883481db03b409e82f7205103b60e3800501e6054409386391d8a0bbc17b814101f61884076823f1472285c23b8449088e280414184bb091a152c3b985830b021f1c5068a312532255a141c6450c7213b42378391208108fe079813d01a607f6137893682a32d5c0698a2281e70bbc00282f7028203ec31c8ec5038e03b4266833f097603cc21e8283018e43ec086815103fa2d5c5c28de714461c5c99241fd8c42049c0fe93351472285c23b854b0b0628046918a0c83fb1bd437f876f0f9e12342d884270c162dc20a8c6211182213c156827723ba348c092c583112903ce0e3862105ee03cc4278277081503ce31c864501f6049407984f7022a0014302864302a2177c236839303fa107c9828377257d054631c80fb024a03cc19f8ec50976403c00281c70c0a08fc0a882770c424f1c8ee41518c42285c5118a2d275103ce17982ef067e18e476284bb201e001417b8141038e188409e84cd030e0d9c160902901e6054415b8a23084e049c9078f430b423d22160c2f7000a071c31c8ec5030e188426682730582213c205c6f1117d0b0680782c0855b228423b888c824b049417b925b1eca2b4407d8605055a0b0c1298246855b190c31c8ec505ee3d9432284f705de0e0407d86050bbe11b434582ad01d2010c92d800502820a5409e84cd08160c5433e8def1f6a41946908e4688170bdc92d8f6515a2102c83b468b872237b2205c2f7021e3d9492d8ad11fda39fc81d8f0f0296102a157c25d0d1108fe322863909ee190c245823f1be20abc36a92a10229122e375852487d7084412343818f520a0c87d433f800a0bdc31c8ec5038e04f432284f1030e403c266902905830adc3108a23282e31e215bc277051e1bf435c9215170a0ad66f38e4082a3285c0a88b56838f18e476281c68557122c237423f8c7e18c422e8391080e47920e3c13d05de071c11cc26f1211071e07d82ef0c8a) (ReplayFast.packedGroup 6 0x544090412b81e604ac06984430242064406882f7000a01dc2f582ef249e1adc35986bb24021d743b792ed0282187c31490711fd6062c6134141a64a2af2095c27d01a22dc403bc12101e60bbc3228639044e1a0c0958141028601dc55b863905e60bbc07981210c8a1a0c09581410286089c03b8ec50322049c80a840a80ef064428980d3084e064430f85eb02aa1bf437f86b90ec218a40ab924f1956113c037809d023e11cc01c83d115d601dc5df867f253630dc0c4810d020e044470041898312040c0878e148313321c0848e0482ab034c67e8ec52829050e0a0861f02420bdc31c864501861a0c0798ec5028605540c4882110a63284144415582aa20a20c4c2750c3e109c1378827106232842fc818d105d050e31c8ec50282048409582f70c8a0bbc061868301e6071c41187e7105220c4410827705fa11cc0c485f902861c0c3908785054e033418b8ee5097a10220e3c26f024106260a0842706f618e43d68ec50c3e0bdc17780c301e617ac3c5855f05821bdc2f5827717ee073c36a84f90f76503c2fc8579116d05564438ca10b3622620a0c121000a0bdc11f812b0c8a0bbc0618683024200140a08ab116a624b40c886391d8a0b645364141825604840c880050c720bbc0798ec507964c9437b872102820c5a095c00501da0bdc31c864505de030c341812101e6089c0958b73157224e44518b4f264a1bd438093331d8a29ea095c6450d062b1430f86390256225c455842702aa3b1442c9335105a1bd4380933282ab1fb43f582770bd603540668ec510b217e441693330e061bdc38587bb22be4694281850109fe195c3708cba825718e4093812b16b63b1453793410e1a24bc38293328257049c21380d30a264c940c486f50dfa1dbc35c876118321234620844f07f60f2401c89e5098a1de433d412181e6030c06880ed000a0bdc17782f30c8a18e4321812115362b9c43d8af715e6049c3418adb01a604ac5788ca1264a034c21386f50dfa1dbc35c87611832310422783a100de0fb42b8412b89f624440ed858119fd0486090800505e62bba090c12105e619143418ae48243109c30f80ed05e60bdc07980c305de18e4090847302560cfc0e384691942055219fca9f15263b146508a3b153a0bfe13a85f90319071e0938513264a134497f86f4825703441798b0882430bcc17b8005044e0bbc06884430c8a18e40958ec502422602095c1c7088604aa0e3c865038e151c61c8caa81e70bcc07989f2831b160469640f385de03cc0768005031a18e41378ec511ae239447188d90322049c17f418d85ee063216cc2fd1b1e4cca11cc5e7204903ce0688a38818703440618a3905e6034406180f31611062e2138cab09c230642278473097a15a41e38517007e35fa079c18b01da034400280c301e60bbc11c93350dfa1ae40c781271709063e7fc8b948317034406180f301a6136c5b840c381e6180407682f30c8a18e416c861f0922159c06186150aaa062c0c780c901a6116c334864505e603b407982d90922159c31c80c30316063c064845b01a6180430a8555024e17ac19f82d78b022d9a0c7c12709d9062e30086150aaa049c13b861f03164cd437a86fd0ede1ae490a818f1222166c578418f8c3e13448ee84e10d060b5a0c5c0c901a6116c35440c38ace124407982d90c3e03b400282f705de0bcc322863f0c6218e42d080c30192034c22d86cd0f59030e06187ad04ee15544888af10b761a0c56d40c3824e050c99a86f50dfa4bb435c9337242a0bec0c5818f15ca2bac3d685550c0210c422d93c52786237c08793a30a8a030c99045a185b203cc2b38127092203b42d084ed89da480c7fc44ed8c721eb4093861f0aaa17ac31c8ec5266a1bd490092ed12c213b453f45a185b203cc2b38127092203b432286390192034c22d85a11d8a1eb45378555125e0bf49fc8b588b431914064845b092203cc06982d90ace049c2f58639032216842aa8ec5067e0bfc34545a18c721eb22b3c49105b2187c30082ef05e618e430a855502a22a742cd88fc89230bbc179849113b209bc46c449185b203cc07682f3092227ca276c5810d91124613781270c7223940c882ff1d8a235a17fc2fd0e3e258216cc00505de0bcc31c82d91532279c48786210f5a15542cd8ae885b318e407980ed000a0bbc16c8ec50f5a155417f826f12710bfe17f826f12750bfe2f5858105fe0f2e137890085ff188488d814185fa050216cc63913b628643108ec50f5a272c2aa82fd143616042f3911a81e70bcc00282f701e621e411fc26f105503ce31c82f305ee03b4068823f01e609bc41640f38c720bcc17b80d1047e03cc0c6c26f103d03ce0c682f701a218e417980f3047d0ad62bc88bc831b18e432282f305de0bdc068823f0c3e4a343d6855504de208c13b818c8513166c42d418d904e1f9c3f2882f0b0206348ee92cf105108fe30f884711061eb42aa8155904a0a24763887c82a717dc72040d182aa054c11f82770c4203440768005266a1bd43b792ed056a0b6472085b11bce049c8ee8c27092215a45c942d9a66a1bfc3e791a6856b03b417b88af02a6034411f93350dfe1f3c8d381558c8a1a0c0a980d1047e0ad499a86fd0d72055400282ff19e20b6217fc0d102a6055417b8ff1047e09dc31091dd266a1bfc3e788870b02226427691871135)))) (q (q (ReplayFast.packedGroup 6 0x220e12982489097212c6ce40f58b0603d243ec049009605c243dc02918b62872430c43d10c10a9e06f82a68ccb12cc326866490f3163c6b447b78e1e43f43db48778af216144dc48758af2160c5a240fd887a03f423648719346314a437c61d129d21b62fa89ba90d7418446a4865a5fa11d44c848618c0a4c5a429d11d0499213e4d18d6e857b17742e782bc8e47142c391484b81e20e72344c27f0d11211e25386468d13491c344484385ea481241ac40b023520b62548eb6905722d44db80711685180e13f8309228232cc83d86028577241415d48299d722d0a413c30f0575143e04092be88b712d422984b5086a419c22d44598a22176c287906708b1208e124833f0499207607189a28f6f13243db47fd8b0642623fac2c506550a9e09b82a68fdb080c53b47eb9ac2442a3f3c61d17391f961ba93cc8fc710ec87647c186164b6a3dfc4c919691ec625884f68f530bdc3cbc083097205b23c6cb21140216049ec8920845b19340d2822c8f0b034c720475f8c9a349a195c1a506551bf625c86fc8eb31d643af8a4a8ec300c41a3475f8eb23aec549475995520bf452f47398bce3052398c0c919110f163988739078a0f0c7804739a25e0f3c781468b8d1638241e183cf1bed1cc6782913b079244c2392d15f0e43073c2b346ed85ee1bb238fc7a50f391c6698583248e1b08446a044fb86ae13ec2d785b10f2e3caa382c47518611c0e28b906a8dfb0bdc04189fd02de0e8494846f188924772376c5910106093a276c35709d91bae4c7929f14011b3630e8b268d8b0bc46d546b396261d7c58f46a985e2323221fcfc718e6088c21f469d8c3e46e2345c91b1be919f6197835a8cd3177c9dc46598afa330a2fcc207179d067e2c883b88333067c04781988b7735f40a78dfc8b6f4a04337940c8b4308a48d245718b2e28da2b4c7910dee500c766415384ea054a2b3c2f701061644128454785ee163c52b4521811e016a27dc58718cd12fe27d84be8a2715e438c44ed8bce411226dc41508262a9a248c5b7051e16e42df903c8917156c30a86350c6e3202234c4b708b5113623a89588817010c03243058c9a13c215cc25901dd083e1fb840307fa463a078c04500ca0c1402281bd24b2083c07583051f4203c4087828905710c16078810f041e03ac0de84911f42096426d41ff85de0b92078c0f1037a11a412d82531f4201140f7829504b2083c07587fd03d2163c122869d0726136c9c6848b022207fc8ea80ad2836102c8ce909122e2135418a830488171694846919122ce448405383fd08990916302824481e306f42348fa1041e03ac02287fd0c0a03c4122c46d1be2175c2ef84d681e309142348fa1008a06f40f781e90b1e094c14a8259041e1a741c9848b015a03c494d919907ee102a122c25b048a1a748d04245837a11a4129804503de07a42c78005049a083c07584ed1be24a8412244ed84b60964129919b22da3e6c893918d07e602ac0c080af00d64442270c26f04d2207221bc43708b1135e50e8c2488d306f402292590921083e0de8469041e50240de80451f4203dc0f78c5b2719083e23481bd09ae3e8412c820f021e136a107c46909ae3e8428281bd04b609640e781f300ae136c08882c5271a176c22b9007041e3ed418a8fec841f3fd479d820f15be1124802420f89c2083c2cb8b0489c3165c48b420f8bea083a26dd3092719135e2348490897b015420092b888d311a47d08605097913168338456897b131425e84cd037a11a47d08289008a1ff40f7852109ae0ae40e284410995135e262828908dd131623480fb1f4112f62348fa101f611a47d08045037a12f40f78515052a096c12c8289072e0dec26b84db060a3f9c27084c4860b029c0bb819d060a1b12270c0a70e621b0c0ce85a502ee3fba26dc3151fce16947f744d784b60e5c26b81111f6216947db44d79fb616947ef44c59e623f8c7f48fe1007a0cbc79444bd88d23e841448101021e0ae2234c04508d1110631185e1087f110421f8028892306f4a04448d8bb6135a234c1bd24b1113e2c88bb8889b0604522440b80a244948b580ab2385102602281ee87a3354c07743cb9eca14aa1c2c61f20890cfe02481ee862f188456742d985b205ec0ba818120110b6616c817302fa3eb216ccfa31f3d0b0602e93a50cb10ad62f580d31cb504ee09d82a78882031a144c3950a8a0fa213ec3851ee908fe2268874838f337c304418f88ee11d44c4418d928a06245c6418ba38e23a40c4c1d724b9055618892c70fa105468f48c3682873bbc4ce414191ea23e423a88f08257190431a87b082433774677935281e7020c2c892be81db076c50f40d18b061f52061c7070bb649ba03bc11f0815001617b864501a201dc07680050d06227a002c07705de0bdc06880ed10e618840798121000a22cc7638834800b048403b82ef05ee034407688730c4203cc69f807701da034417b812b1126048400288a7084e03cc177887304ee030c45c85eb0daa22f42ed91bb1a5e12ec63b8860825703cc2f5807701a20bdc07682ef10e6188409087d50f36030c45c86450c8622f42cb8d431086306a090c07701da034417b82b481db03b4068800500ee048407982ef02562b0c32281410d062d7a0a0cb77024e034c99286fd0d72063a095c0d1000a01dc090812b04de24fa095c12b024e) (q (ReplayFast.packedGroup 6 0x9d472083c7069a20cc0698932869b241c51b82750bee39040648ce9069903364838a3704ea17dc0668e4101920f1c1a6884101a6125a1e3c907146e03341a685f7078e182c3e287c30dee1c2c38085a10bee09d472080c9034636bc947927519b10f1e4bf85f70c161f1437b83c6869b0d3448380cd146e17dc30587c50dee1f0c380870b0b4225fc1e3d285122d0d3648380cd069a28dc2fb860b04ea390406487c50dee457c0e781b7078e08cc2bb89ad108244d421f89a0878f241c0668a370bee182c13a8e4101921f1437b81b719b20f1c94283cd0cb6241c0668a370bee182c3e286f704ea39040648cd9078e4a14419465ba67224ca1e6c5f7120e182c3e286f7146e033413a8e41019206dc66c83c7250a187c49e8907146e09d42fb8e41019232421e3c9ad10823c7c89a8c9113410d362fb834d0c161f1437b80cd120e28dc13a8e4101920f1c1e6865b11624ce46748b628cb709d42fb8e410192182c3e286f71d36210499c849799d226821e6c3cd04ea17dc72080c90c161f1437b87c7034636bc4a385e51d360c944d383d521310f1e48380cd069a28dc1e682750bee3904064860b0f8a1bdc1e381b7092e22c499c8de516c5125e74d89ad108244d46f289a0879b17dc30587c50dee1c2c3e187010b410f1e48380cd146e0d341ea83cd036e0f1a1e6c3d5092617dc30587c50e161bdc487888719b10d36483834d15f9077e30587c50f8e1e440ef434d920e03344bf8e9b146d03361a680cd120e17dc51b8275079a116c720934d117d0f364838a3704ea03341a685f70c1639043e286f7092e0f340698994879b22c42fb860b0f8a1bdc1e68a36892f17dc51b8275252a39021e6c99110650d361a68907019a17dc30587c50dee28dc1e68583092d0f362fb860b0f8a1bdc4838a370e6233f21a6c0cd0bee182c3e286f7079a0d3224bc89126722cb21e6c3cd0b1e17dc30587c50dee241c51b8cfd0192124c0e7843f8a56176c22b43cd819a241c7af83c78bee182c3e286f7146e33f40648c89069b236466c40cd920e17dc30587c50dee03343928a36819b241c5a58583019a33649478b25258506ce1a886cc819b241c4f485f70c161f1437b89af0e160bdc3039207019a163c0d98b39165a11d451b849313e2073c313849713ca2ab43628b348367160c0d980cd0c0e33644ed90cc8367481c2fb8a0f08ea17dc4838607146e0b2c3f540cda40e241c4f485f70c161f1437b89af019a2cb40d98a370aee2ce423a8b3f0bee182c3e687890f8a1c2c17b827509261c0c0e78b1d092e27e20d9c907019a2ce49038b2d08ea17dc30587c50dee26bc4ff40cda40e241c2fb860b0f8a1e443e380cd17122d742c3835703bd03364f48907140a17dc30587c50dee26bc90388df146e161c407881108ea189c2bb85f70c161f343c487c50ee21c2c37b82f7092633f406680d5039e125c563843f12ee109c58e91f9069a0f341e381b30cb6137460c922b174d281690385f7140a11d4507c98b19a9281648385f70c161f1437b89af146e27c62fb89f093ff28dc59c8b3f0bee182c3e6878925063f5c31089f992ee10fc55649f18c161f343c4910b25864a3c21f8b9293d3241c58349e7a5a633247dd938502f2499a4f2c475084e47e427c852a8dfb32ac06486fc93c74c1472b41c98e1e13240e48b6c8f0b09d43c249e1a1fa42524eec57925ad276e2c780050bde293a362c58f0bde1b12026c0630099116e4cf845a87af0e9c1eb49d98c3a48724e5c57919a926e62c68ded277d26ce17b808318b126be91a8a36933b15ec4ce49ab84722a2a4cec61d19a9262630e857b19b1241e30e89058af233622d0d15f0b42262494289048b4323442d08906928f251c94289b291bf237c5b1499596c624cc4c8c1db22bd26362f2860d8af218324c4d15f040e4ba2225c55708951b1632786c4930b4ed447049818c3a0ada4aac61d19b123164628e9903ae2552487d177121d25de5ba8b7b09f62cd24bac57f0afa258a216c09908591c8e284872292cf17ac51746c58c4a1b1227dc47509f51c6625c871892cb0264747492d8b5a24b2062c3f501890b5605482d48697155c1a549598a16288200ed2c1003a498c318862f0c4a188c020804319cd24fe2f58c0e927717ac93541df8bce077a0c9c587032510b601c842c927305fc9bb474980621d22496c6271d5d249e0bc8d50826305e409840c582f2031248dc0a3279d0b561f982d492231884671418f831e2632487c5a1158d24262c085791511241617e8976831f26140c784791339143e010850e920745f42d291848d530ddc2a944d9a5864b4221fc4ad1b5e1aa40c3807d09b212ec21f49018c6a18e412448c9919209a448648ff8c9a4d5247ec61d06b123d632681a71a4523ce4e684751391238e93d8b9290b729fc53889cf226a216a44cc10108dd112e1ba85090896226246fc5871659236630e889b13163f2c99c88be91af0bbc012801d04424b6a45ec6210c3a241a45cc427198122ce30e898b08ea2e4a457cb6b08ea2e42453ca8108ea29ca09dc2870275228e42a857d10bd2286543847514f1227e44f89670af625a244fc57f0b122a223e0c2ed0f81226e30e8a8e9133180469c489381f21c8a429c853049122360698c3c905b20b4648488b81a60042443c6210c3a25da442c2f71b79) (ReplayFast.packedGroup 6 0x11c639380290bbe0ddc238460384fe35b430142858862181407d82848553265c26c421f8c0e072410f82a90ac20bd407d81a113a620ca10fc6070f4a087a41cd2c3132e17940c3923d0bea2d1c90f8b90843f181c0e493030552158410f80fb1065087e4cb8c0104aa022c961821f10da48f2419c2bd0a4d1e962c790f48a3b03ec3914455858a1d7a1e3c1a7022f03ec08b42a9858a07261549207039209b422a889b078d115615480cd0bde12cc22a858f0f4911564cb81c91136335422a81bb1519072628e81c90bee179430587c526d61e2c30f861d12791eee2bc8854839320cc15481c9036e14742fb8997117a33520e4c2a90bde12cc0e4858f0f7507260e488388f7703343d2c85d1ad114760a0895304ea17dc15485ef108a163c42c80cd0a3a182c3e2885d0cca1b5427c8509110e17dc2f28475219a22c4452451d908a1b5428484f90bee18243e587a10f8a1e9442c858f05520bdc947851d2662243a28ec5f70c121f142f2895304ea211436a84f90f76142442c84270a3a2cd44538b32914b2dd44538b72910f03d45aa8cd48a3b17dc28e485d8baa1b5242cc84510670aa42fb85e50c161f1c41992c30d92215e2bc8583169521562c18aac908b211441cc839256a265c66c484592a617dc67981c90c0e254c41c89a5132e221c94141c98552254c2fb860b0f8a1bdc0668cfd019207249834839855206dc066830b045920ce256813926fa1b523f7c1f516d51e1623b8a00887f17dc3c242a982820aa421f8a79113609b43f789d70fef034c14147ef913609b42f2885f108a215441087ef10721b2466a81d523dd1fbe06685ef05e6163c4838857074e0fac51a885c887f0aa413681410c0e179421f8a6f14ea2984209861d1836228c968859506962952136c57904d910fe21f82a90fde27347e58d0e8fdf034c89a82830c3a2a0a21fc2a9019a181c42f885510b2208423a84130c1e230c3e582f30b1e199c4cf85130b4e2172154c1410bca17dc30587c7055203d44c586c8855317dc30587c50dee254c99c812512a617dc30587c50dee4ce43e385e50552491441942a992a617dc30587c50dee4ce406682a90c9a1f1c13a85ef0bca4a7c4aa884105e6163c3fb909911490aa62fb8141055203d450742a98bee182c3e286f712a64ce409289530bee182c3e286f7267222544a985f70c161f1437b933904ea1f0c38082a90f9a1e243e586670f8e033418985e5248a22b43f7843e92a728dc2bc85f71f96335221fc47513cd0506657852b028210fa47bc981146d06ee2ab81ba9187265c2f2860f0f8a230c47b899512d2259c4b148f792a6276451b48c39186276447b499f84a2092498282531bda37ba4cac1d5186125fe2c7825092ef375c66a497599b229e2498c5e50f1618745a545c5926217124a3c1d50925245e5aa84770d99243e42380f50ae629d45b48c7112652426453896c8a53158429449078c9a1fda46fc5792549110662d844091b318d429548b1884e1eea451d2d11146335238fc3a70e3d12362ee848c8e3f350c38f8c96914f1e1c8de8c96886f324421b40f3897203ca408c5791fb11ace40886b2914717d42fb88a6913f2b1457c82fd150d211e80c8b6e902320444238b6490b73364545484f86e6119a423c35106aa2d02408c35306aa2cba381cb3b0e05203e2c1858116811fe632486168fef188c42347eba0f2169483947e38b2e2e623ebca8d0c151abe357846c83e305cc0ba86dd03e222223dfc20921fd1ae635c931a8b7716ec7b14727a04e1f8c01443a3a7760e8c7be470f8e1e1c9c1c683891d411c9e745838f23011c9622986410a551c3e8c1919907163a9a381cb0d08262c6a377c259064d1b1605182710dde194c980932a8d7338bc71146b597a62f241be8bcc8cb7181407d87be8b43188c2568dbc8ad7316c4274437971612d42c69255257e012421b899f01090d362fa88ae84db160c53440cf8b0a3352066c0cd151e033430e8579019e1154136844b0699125e20c8de088ab4b4453c847714bd0f36264870f087227821a6c5790c3a2a3466a430788ee44a2136c0cd019e187448489ab25a2275c53c84490505033e70d80ce82af3bec141414181c2039c62d4127a7b20502067c157024e033c066861d0c0e260452a9299114e17d44e54157824e033430e860702ae0f34479857b1d8e05020abc127019e033430e85e50c1e1f1437b878b0aee15ec44f8a7f139e216c53889b30b7e1c8414641278692033e1a6861d019a033c4c085a10afa03342f287b90cce181c52a8cd50bea229c1a581410b2a4b4c1378a50819f0334903861d019e25d409387310bca1f5c35c8283139a271c422849712a5033e066834d019e322430e80c90af2335414185f5139a274423c844b1389049e30e8a4d138615f422b40cf844e0334903861d25a2183c2be88a30f8a1f343e78a4d14ca1fe43fb89c70d6a1e24393819124be482426e84bb07ea23bc0c2826d0b3a11549c1867b02ae033c2b58c23023e3cfc5318127060d055e30787c50d6a37a471b81568b43298423a8a64892f06448e943cda39e29c21a6c0cd069a18741e6849725a2216c47982391d8e0a0c22488f0892f03341a6861d13ae115e21882830192115a1e6c0cd069a187490383c791424b421a6c57b0afa299a066c907146e124c06681d50bee))) (q (ReplayFast.packedGroup 6 0x13ce2e6901e80ff038c03f421f824e0f5410f8d4104aa08b210fc3d5024e145410f8ae108321e3423b8fe4843f049c10f860f0f8a1bdc76484f312f2471c5fb421f87aa14546eb8a37142e359410f43d58a3a0f54044451d8112073c2c08dd7236613f451b44d9804e40821a9d335255a4cda161c1eb0111087e47a878c824f049c0664163a6f2058a0c9d2cf02a5049e09382c30af618744bb8353096a15ec10f4127858613640c9857b0c3a33640934193858618742bd819309b3147416184d910c613f42fb857b0a2a232c8d944d986a6262426c451d8586375c4ce41278af61874303812725a10b0e1a982c3096a28dc5479269259e3862161ca370b020b0a0c9ccd503264b42288ce9b137d13ee42091291341136653c830711ea297a262c7290e9d115e3e284358bce1e3a1a9c51506a6077c1eac1cf1b890d4e0ef81cf07aa022a0efc2f9009a077c5a142f985f210d42c18352886b01340ef8a3085f3160c02681df116a2d9c21a8a3085c3001417c42839a16094210fd2cf0505077e0ef858105c228320efc21f03be161c1a9c7310505077e2c385e503be0d4c500845719aa16c42fa8a3324724c3451184bb237628da22bc61f2472288a10fc21f0b0e4f640ef8357126d087e2c3821f03bd113624191f683bf17940ef85af0b5a30521eac58107a910fe3de8398886b034c141c2830b5a16e472043d58b06281a1c2c02510c109f6105827c850314441404381886a1c1a150d26305410d362c18686861b179c1c242ad8aae212a154c509112509f61f9827c81db160407640b582e602d211cc0a317f505c698e8170832717dc479415784ea09dc47540898326481c0ab8089009a08e41a682a903b60ab459e8b31169611d427e857b1b710ab60ed8eb9055a13f46dc91b30bee4c0c45042ad972613ec5b7423982ae01345a187e7171a2d9c75c8d0e8327055c044804d0472252c495886f03263ae422b4239809a08e415693d91d7250aa156cb430fce2e3475c92d119b2335423c8a8b0bea0ab45904239a84e3ae49ec87e7070222d20abc157240e0f5421f892b126e253c1ab823882af0f540448157061910fe0448cb907a9055e2c093d910de055a186c3d501120c340c9c92b106e24dc4a780d312b6064c7e78798861b0c3444a8b311696034c27e857b0db50f56044804d07aa2d0c75c87e719b21fd454543d5809a2d0c75c87e7116a055c3f383818fee2d9a1a6c34d070224ac55781db12210e06186893709f625121a6c58712562cf45578b3103b627ba186c58727b10b869ec892a85874f6447d8837087e24da156c7e51731087e1ab8a16811301345188a0d011228ac27d8a170b0e087c4ef8fcb2606161c4bb421f8bca188460792d119aa1f1423c8dd712ae1f94500408981123f2c506804d1462161c1798cd508aa375a044c04d0112087c1ea8e9b27b22352045c92d0115087e026808911d2062449683d5011717948ef892d0a3616bc66a4089843e01341ea8a31129626dc0ea808b011228c45b387f50e0a2e32045c04d043e20ac4db8a311296075404582c51dd10aa649b894509f624aa10fc21f009a06ca10fc21f03120134154892d24261f140eb42a9831224b41ea8cd912d9087e0268a311516251c4db41d78c163a6c6eb41c986ae0d4c58a41b391aa252c74d88e8828306340eb81db089904ae3268fb881cb0bdc2d0404d809a142436a804d01ca1424218872481cb01340dd81b3009a265c072814102564b0c2f286c919aa48042d982e108ee1bac490412b8a1206dc295841f025506ce0e48141132e13644cb87b704f5050602681bb039203944cb81b302821edc9774141932e245c66a85b3055a0b8465e8784809b050415482f70b1e087c02681c88553050490382c3028206dc18682a8858707240a0821f05860d349618997043e05040e481a309661edc07d838109762db484e84f123aa18d434843818bca33542d885f5168e46540dc42c38b1e0bdc026c8830daa173c2ee82f70b1e013462d80f70585013603e80e300990d360a081c905e20c3c344421f8392181c10f427ba51e4b420a0c14104f50c2621884c484f709ec18488b3069a215c66a42c3a4460b0a184c1c90f6e215c1c0427b861203d4a0b8875225217d42c1827b11210f1e8ad89f287034a3c66a85f5117628cc3fb8b6a83674b442d685b90c3a3f2c4c581b3111a22fa186c34d10ca22cc66a430998060c220d9c6090f8a48f449881b313150c2691e861d1f96262c89488be843f1474294420184020b0a072c1c901ca0c349b940e581ca087c1e3825d0695087e10f81c9078e0c24961882d132e1e943e28c8901920a0c4ab421f878e20b40e483c7043e0e041a683092586219466a438183920f1c10f8381105b163c179922287030b14184883907011e9696185e50f490f1e0e482c518020f1a3d2c9970f150f1e16280fb261214aa10fce1b0392069e16281a70701039630387a5043e03941e381c901124bba1e3c41f15c103961e380e5039203ec41687232475039610f8607078e2eba044c2c501ca06843938089023920b69e6828521fa20b21e3c1c9058a0f1a393c4b710850f2e50a83ca878f069c07d8835078d180e18482c51f55087e10f85090daa265c30181c90fea13660db84d88c07087c28486d50392087c2f785090c060aa2140c2812631) (q (ReplayFast.packedGroup 6 0xfcc19b8fc50026417c0858e57014a00046ea8181203a43440ac8ca3061606a219bd0db0c12436419b84d5078b03fc82f4337a1b6182486c8383088611ec080876b066e395a1a9c4311886182486f83c521aa0d241bd90d90886342c778835321a5173e61b8fc486a74e9c01c83cf06a50f161a4837b21b2110c1ca8e5721a648e4903803327c647dc685867121ae0f1439685ce8c634f8c1e183311b6219c230dc3931cad18261a484208b9f0cc41ad451b8202146a28ecc372039146e72b838709eb0cd41fc8dbf27211316085905e87cb4e9c86a42bb85761caa19cc3cf0d090c869c9848309363ccc86b42fda1ae120c1f884c51e650afe2318fc4857749dc9d342a18712434a12fc38d21a5093e5df822b845608ee12b90c883e337ac80e41b598be3174323416f82de0844879407785fa01da0b1c7210a35048e12b854e822717ec30a40ef8baa163c292862f0c4603cc1e0858f044e03bc12981130476095412b84f507de0e848fa840525422fac9598bc927321c6c5f1840100722b2ca1941138bb217542e685d70c5903be2ea92f10c6203cc2c780ef197e093a077c6310b1e093431180f30782089c08981b525564a848e280ef17924e645e28bd117be097412c833102ca048c5e087470ade058a0dac11301e6163c3178631044e0f940f88609036a04446a983230cd906d631191f525660e849cc8bc517a62fac9458bc117c60fcc0da825d0d9e0b440be869483e3044c2e785950c4618bc2c783e523ea03cc2ea86310bb2173431285d70aa60a840f8861b02224c140828453057e156c4238311246e1d7c4fd84751ac507c62ca825e822703cc31885d90b9a163c11383210a3a0c9c08981f1260a03c415d92990ab619b40669236822718c4079858f044e0c8428e83270c4618bc1f291f507420ce430492b3022619b62ec85cd0c4a4c1415d92990ab603342cf8a5d1b0d044e9cc8bc50d9e2f4c0898beb17820b441f992f68c13096c0788be286730ce42e7c0f10c35147612e82590672048a0f8c1f115750ce6311862f07ca47d42ea85cd0bae16542a982a10c364c14229855b1a46211c2d2923713f611d46e54321a5564a840779399178a2aec5e8825d02e6029c5f182590ade0ff43928bc081e717bc17b808301e619f46a083210c5603cc65682f70f2e02e404185ef0ace21048f089fd1aee0b8c19c43218b9e1b540798cad05ee1e5c05c8083108247840a282211a8103ce6f083210ace020c25c82f710824b74079432183460c8404184b905ee17bc01289590a16478436a92a10cda182428e864e8cdb1894673810d0dad14762ad849788463782190c1a10a3a32b417b8797017221044fe85ef0cda125c6f5833b195a350412a8321020611ba336c2f70f2e32b405c8de10cda231a28ec2f70b1e068465687970172147462d852a8d771aec886904880ef01dc06493350dea4bb438682d280ef12e404182f7195a05bc0c38076892317a424846dd81424ffa316c5ef0a5618b42f046b5a1fe082c74e468d8ed611fa063c5db0bba031a25fc5f5097e461a25ec4491b010ae615c88d2863721f40f442b985724eac924895e857325249d589b48043008403286d70572008403284bd0636167c78b853f0d1a2f3218dc02100ca12f45e08be300a60ae431286b501de2f44188825506360ff45e28bb515764b9c0da856f245207c411390a68d6b0e845f5868d97920dfc5ed44bd857200840328623004a094c12c8bc50d9e03bc12d92eb074247d433683bb17c62fac35a8bc90dba0f0402a840127de05f4709871a8573008403286310c4618ac312832d004a009c346885504a6081412d82590a8a2f142978be305721b3c5e6806b0b4a4bac3ac866d17a612f437786dd238a472242ac6d70c6218ac31280251782215412e82570d9e2f1433687590dba0c9c1688107147a0a7444448558baa17345f186a91ea5212e30389b90099177e2f285de908b17ec95348438bde21ea2efc62923da3352100c5df0ba20802420c1e703ca00a2060c1c1018120ae4158fa486fb081c72f435d86fa19fc39792b7065e30a41ae852f26cd0f561ea8e9913d607544be466b9d8219ac785483988ba479235cc3790d711dce27e91ab0ee61e4c7c647af8c9a17bc3d748358bd6396a3c1cc970f0633f2182c4c9094e0c12230c46108ba476a3a8c8330ea23cca419c3f107861f6a416d26124ee0ffc77c8ed8905716ec11f47f78c6a184c29647af8b1a46b23d2c5ff0ff11e3e86a83ff21b91c9602987248f0b168436444dd832213723a7c22305011c960da90a68e13028c6e047079c0e00a40f393be8e0b163c0f38081242114362c7850d03ca14aa375d30507cd1b6e9e6837320cd069e19581a68d1f030c0264689983616a42da85ad0f5d1a1e2ad85048cfb12e42c687088c1312e43474557916a155c51845a18b0a15e4468455781a62d9a0d3ce1b034d14a606989348a3b0bd40d0807e8a232d341ab8b7083930724939444f861e235a1eac51511890d4e9f4867c843f03ec1ba82991b6e42720ebc081089d06ce37b870b06a506260a080cc826b04d48f84141824e481c09381a1024e0f540a08515195a35042b381bf147d050610f85110a2a465c303818902821f140eb89a4828314543c88e03031a050423a8936831313f428a8db9031206ca288c511146d) (ReplayFast.packedGroup 6 0x2a489f4151a1a6000426684e5021643643a88e56824300cc26140758002386c00980751de204841a78fc4824303ac090801300ea3bc4912859106ca434c0008d031a0e11bc26480050762137c80e815121b101d61b28013000213340ac90d900ea3f1423784c909ca3ad482f822b203901d6090800102b2436420c90db21a60dfc08080751cae435c04c83f90ffe14bc19b4121a1b6004c6858ef103e2435c090851b1f8904860f890d707f2004c6858ef121a60f2486d837f043a048439d848323ce30dc75a901c83e3004c6858ef102b243641b28001099a01d47e281f10f1e139482f822b27ba4072115c6b1183901d686d90d306fe004c0808e57272219bc93b935b21ba4d2c03a41f18026436c869837f0002133410e873b23ce1dac61b847f203a077c05c8f6482b3436c869837f0026000426683f3031e027c14f8416825f436c1c793910cf21d5c04c8001099a105c1fb824f21c1024605e80bb1a06341c00dd1e521bd004e86d800100263bc409790d3012243640b0905f02ba40740b984cd028e02a40cb86c10d8e1d5c95b838900360f940ac91f7082e0f0c86b401ba1a6024486c80131de2058482f815d203a05cc00084cd028e02a40cb86c10ca64f8c72b86bf24fa120c9d0801a82b30fc487e90d6825f434c04890d900263bc40b0905f02ba40740b98001099a051c05481970d8e1d5c35f927d0782436c7b7838905aa105c86a83f721c2097412b90d121920b44097848323e9024686980131de2058482f815d203a05cc0008147099a024472b80330142065c360865300b603161c690da8123004c778815d203a059c0a3800101220e4c0808fc5083e02cc2668d031a0e0f7c1f190d709be437424383fb127102460098ef102ce00046818d0701220f8c26f8898812310b420f40138026434a00dc1011f89004e00980990136131472b4013a1b6004c7e2801b0cda01d680e8001099a0e349c886750d8630741e2401b80263f140a3815920be006c86a837f00ea0f041e490d70202395c66890dd09360eea03ac039081a19b200dc15920be004c7e28039028e0004266801b078201d434086c3032e05e4190401b82b2417c01c81470002133400d80750cf61a0439486c3032e02540bc817721ba43446ba825504ba435c69d8c7c80370f3c1e490d90122435a009c0010072051c00d873b0d02004c151807521aa43641e083c921ae47dc2418091203a05ec3684091828e35d40ac90dd20be334430d841e8037051c00084cd23ce1b0c61b8d37203a056482f4013865e0dfc01c84cd26ae4d6c1b490d921ba025420084e521c2417c115801a8003004c1bd80c521a60a84000814709820f041ef8ef10072103472b8393020243547e2809100ea19fc33d929b105a30dc0f890dc8123004c062837b0002051c26083c105420f7c77890d30072103472b839321aa436c0808fc50122026c6c5905f0e7605648f3851c881b4e4404c840c8983108406240018542031400083df1a1500060008e5700260314216c39721bd0006778800101724074009837b272219bc93080b70b9d0006062801300023d941bd8ef1272219c496c90930842102e1e08e368643118c86e42a1a1be0c840808e5721ae0314009837b0722435415090d7002603141c890d507f2434c19081011cae00cc027806d06f6102c0b0815d20be407405084c302e648b2205c04700024ef4190d0d7018a004c1bd8fc521be0e441cb90db21aa395c19084f526a63bc439d8d0b23ce0f0461b8121203a120c1d8435f9cae352c02f4321a1a600cc009837b028e10b4778816102ba417c80e832909850a8627a8ef0827f49dc9308369002e4bea062d0d321b64364009837b027e437426783f50642417c0628fc50202395c9f18cd10cf2051c3ab818f0fb503161fa84cf018a02a43bf871d0eaa1b1c20b82a11a6d0c8686c813f21ba0fd486d84cf01fe3f141908183203a4e4c24184c102161df472b865327c50c8686c80ff1f8a30dc8f3867527c60bf60858e56827f04fc82f810b002604fc82f82fd1f8a436472b93e30cde498439483210a3904fe009813f1f8a0bf6080835e827f436486d84d50152004c1bd8609031e102c80e80b91de60bf409f440ba1b2004c2058e5702a2435433ec39521bd18260ba90d921b6051c18e86bf25b20a8c778815d0d624072205c0eb030e0d4e02b811a8543051c0c7415182a24e9a0c7c3c1079e342c77840138026063c2b190de831f000400990db13ee0324000801321b634141a982a10b0a063a150c5770026102c28a90d321b6395c1c690f50b060a84420832d0e110a8600982a105524bd21a9d1dd06b209cc6298a548027004c30390db21a62bac325842321b20e242058e5727c619bc33a927724c21dac9d3847f21aa1354231905f1f8a30dc0d481592039004e30385fd002609ae2058e568027437486d8013099e108c86c4013a1b643748698033071a09ac82f847f01fe1d947e28cb524c2004a135c4d104d6130a19bcf530b3e4382150c0bb1a06341c284902680030d4c72b860921b2436c0008fc50542110c869923927c619bc930867d09aa0cda33ed39727c50d4e1a9840a8cdb040472b40018202395c86d860921b20e3c00090d50886118c86e84cf08f603fc3b2905f0ef2031219bd05f002730dc9c9901c8003436c30490d90706))))) (q (q (q (ReplayFast.packedGroup 6 0x43648698389099e112423d80011eb602c43b387652496498414d935d0292025a007c0351de2023c02090db00023d6c86a801b010e0f041ef90d9001e434a00dc07521ba436c86a80011eb6002480e80b1028e006a047c07521ba0e8472b80a302e501d60008f5b006a3bc486d808f07820f7c86c90d300ea395c9f186710e5a4d2486a809f88c6046203ac08f006a3bc486983df21b20f0486d80011eb601d400790d4812f3f14040c10520bd01d604780351de201d4040873521bd01d60008f5b21b600d4778808f21a6112401e83df21b20e246f283c1001240740588097010a051c14d869b0e660d8c28a81eb000200d4778808f1bca434c7ad8009203a02c41e083df21b2025c042814700ea417c86d829b0d3219d49f18e57007a0e24224869b0e660d6c19983630d26066c25d83a11a02424c28b869d025a04140bd8fc4812f00047ad90db089200f41c480410092395c84993e30ce21cb49258363170231fa047cfcd21a600047ad8009203a02c401a8ef121b6021c0a3829b0d26066c03a905f0776120c096808f02f60c7c7e281051cad01d60008f5b21b6002480e80b105361a5c04f400f85764d22004c00921ba003c0a38182801f01d486c90db0012437486980011eb6003c7e280af05361a4c93b935728364352007c0351de2002486e934b02b6417c869807521b2436c00783c11c520e240008f5b089200f4196833b06b64354397875305a9003e01a8ef121b601d486c800921ba4d2c0ad905f09aa126c869838900023d6c22483b71aea0cb475f90d4801301d486c80351de2436c052809702b6417c86980a9099e05e40cb86c10d2e1af40008f5b053600240078130812f029401a8ef1074201d486c80970082436c26784bb00023d6c3de90d31bca112444b84ef020a3f1411290df0e6a4352052c0351de20e8403a90d9012e010486d84cf07ea00047ad81470f7a0f04869803d08920e2405284170ea64adc94d872f0ed24d6c9ae835b06c6120486a8fc5065a049c3c084651346209a052c0750156436204bce57014a05ca03ac0351de20f7c03a81470a6101d601a8ef107be14c401a8ef100ea43741ef90db02b6417c1dc84d100023d6c196833b21a64354224837f1d7d01d624d9242806b436c0008f5b00de00d403a905f0136053c04b801721ba02e480e90d3089202f47e292bb099a37aa05ec49b2696054491882f1107e108205cc07520be00047ad814f013e1a5c08d409f8d8202f203ac3a100ea07c486e8e5721b6000404f901d0172005c0a3934b023102e62728dea813f02640008f5b029a02e203ac075013e0e4c0c791f4813f01d40008f5b21b2005c0a6901d020a3f1404f941b21b9027e04f83f502b101d686990d521b608bc0828fc500023d6c11280750477473486e422f885a01d2115c1051f8908969ae91e926b501d686a90db00023d6c86c8017028e053480e81051f8a08946f590dd099e01d2112c0011eb6133403a90dd0307126c3a18ef280eb0fcc0c18074812f0e840f880011eb600d486d809b02f2053c2688097002e065c1e086c121a64adc9ad90d50726107a0c7c0011eb6436c20f90d308920f0419d91eb0742063c86e8cb5084613340f88105199e417a0f8ce57013205ca0c7c48300023d6c231849b1f8a40740bd8d7a82e7436c86b80011eb6395c017817321b20e3c267805b0cea1dac32890d282e7436c72b8173084200047ad802f1a06341c1e083df07b60f7477890d3071a016c206866f028e053c0a6871324c2417c80e935d03523f1418983190f0243441668185060505ce72b84cd21b600047ad802f21a60e342248538802f436486980170712436a00bd0d921a600047ad90db054619fc34b809f08920a6c00b833882b3019c0008f5b015e060c6634151a0f63c74918412f9f8a00047ad8edf0d3e4b6476883c921a5046e0008f5b029202c486d829b21a502f60008f5b016205cc356812d090602f4870811b23ea435208dc17300d201542008300817b097404890d081731a848694091814e2eb203ac0af1c99006e869935b14060a6a009d3e3276e20ca000c0010026434c00d8fc5016e01d486c818f1c36040472b812f02a101d600080751c36006c7e280b721a6436c0808e57071a056203ac01b1f8a434c86d8001099a19d43b580910172040472b838d08fe437c86990db0026006c7e2800100ea435470d81011cae0e342318379016e14f47b281df096203fc27888d90f1902e603a90d50026000419e8ca50485024603a90d500870e4486f402584ba438200dc07521aa434c6818d070086009405d80bd0172407400d80911cae00cc08d90d903e20ca41af41f18722479208dc0911cae010c05c901d21a60ca49f1409180ea4354021867d00ea43540128090803702f405d802500ea43546818d0706f6006a021d0d321b6010c1bd838d04d5010e07580130002046c1a98e570086386c074411b8236407486d8001099a30dc35391e70eda19d423d844305fa0566009939102a3496c778411b80a2054486e81830236004c37293932472042c72b82cd090603a400084cd008e012c778909300ce4e4404c866f044a4b8c201822f0476438208dc15101d601d486a800109de046c02183aa82a303ac028807521aa434c0098ef31d6a435c241806d02a2417c08d8175008601941c990d907e2) (q (ReplayFast.packedGroup 6 0xdcc31c87d327021fdc29285dd23aa3ffc07c8841036d004e00483750f5a005c00985050c6a1f4c3fb85251f4247540848fa4802f00243d686390c6e18d43e980170a4a47549188c1e802f1eb4325863506ea47d400493810bfa122c00d8013002e073c29640138f5a192c00940178c0e141410d92b50b3e0dec4a78017215e45b48b08fa100da0fec875857900a6086c0128715014e05e4268868d0b39009641288db056a243200dc21b256a167c009916f129e005e2bc848513f6446c48c40138a0a0c42004d381099617bc22e85fd06ea1eb431587d3058e4d840048461039e118c25d83732702122c31b864b06f6120c009810f02220e4c9499329271a031c09d82271bd604dc18891ff0f7a005c2cf91550cd6009400d80111e163c24786803d0979006e01c9077029e006a012c12510922444434401b9eba3cc47bb8f4b1ef6014c0ba8f3c802f4b0c44f9015047e005c00d80250746283415a8579169500962f4844901a6053ca0b8d2a803700442248f22802f08fc7c18f15029e41fa009c7ad0c6e11742f785fd06ea18ac3e982c726c20024230846306e618e431a848b0c964e041cf84830bde0dec34885dd002607a42208227015a0a9c1b3811519a605543e8937d17ca0b641e0936f002e392c00d8ee11d9e37cc0508aaa8037171473b8e3d016a38aa00bcdfd1f4a35f45df823f029638d2009c04b009204541b38421085637ac1f640098f5a18d42964001a1a6436c009837b00023d6c00d8e57005e005c00490d7089218c402190d88027006c72b90d3018a434c00d80170026417c00490d700023d6c86d8c8908920464232803507820f2477880250786107486c402587821fe40d18025162500d60008f5b21a6436c224801b023203e400490d7006a43741fd83311cae00bc009905f06b61cac39987290cf20eb40b293910906407478c8ef0806b006c00b8001013d006e00b867d00023d6c869800921ae006c86c83c321b611241c480350dd62c2a01ac0011911006e009905f0456436c869801707261fa4849801b00023d6c05780510012435c198803d0026417c036803b0caa1a7c01a403b8012435c19883c900023d6c224803d00820d84057801320be074c06d803b0d2501060008f5b0026417c395803ba4c200d69ae823a802f004c82f8017020a435472b8035070e436a01ac0011eb6002486b90d526a61cfc33c80a32071009688e82f8802f3f1486a801721ba00047ad90db044a434a00bd0d50012435c19a83f91f8a005c0208371264e435400490d7066a0fe47e2801700820dc401a869f17560ebc27f8ddd0d4a14d49a9837b004a00047ad80af00aa01b46808d0521c234ec29985650fd2424c01d8655036201d4244901c80eb015400490d700da00047ad80af066a00ec32a801320be2eac6ee848304aa43440c0807500f60d9c86c838321b501ee0008f5b0076492c96c801320be051c0ad80d71de2074403d407586260c0c166933a806b002486b90d51f8a005c020935306f60cd41fc802500023d6c057805500da4f9486887e9212600ec01a83af0e8a195c0d78255219100d612e8009006901060008f5b0012435c19a83f90e6e1cec5d591e7075e4f94868825d006b095469d40259f8a435400490d700023d6c72b802f1a7a00949a9401780023d6c7e2800921ae43541fc83c121a60f2477880171cae34f401e821d004b1cec39f91e70cf2148476d401780023d6c057800921ae0fe4009905f00821ef478d8147203a436c0bd837f053604fc3494013a1a601d401a80171de2009486c84d30012435c00989e280eb009401a90d909a602a400490d707f600047ad837b21a600f419883c3082e1d4c397934521b500d600490d721a600941fd817900da00047ad90db089200d472b8081203a021c241808f00ea41ec9188469012e0dfc86a91c121b6434c00490d700023d6c0128081203a01b41fd8179006a395c03a8087090641ec91890df05e2061c7a0883e812f009486d84d116224b547e8832b019a2c4a047c00921ae01b4869802507f605e401a8e5700023d6c224833106f60e4c75e90d4810f434c01290db00023d6c22484d1010e1d94047837b08f5023e86d800921ae009486983fb0662249c3bd8bab10ce0eb2043c00921ae00943bc8926810302c40a4848705363b2c9a84025a1ba002486b802507f2435423180758002345a012d0d321b6009412f8e5721ba002486b837f21aa02047788463025d009601290d102ee002486b806d00023d6c03a8e57005e02840474075814e01d486e805521aa014415f4075804a43440bb90db0012435c03680011eb64af43a0872f0d7a025c778804100ea051c04383c1062a067426684d521b2470486a934921a501d60bb800921ae01b43a086bd012e3bc418e807521b1025e0bb80011eb6053c048408f809e48b4261408186f64c1203acf4121bd00d6027838d014248b40904025830e000408e8025006a095400490d7219215bc86990df072e4a848498cbb0dce0a5c4338128806b436412e85a521c1006e9828ef0802f00047ad814f002d003e24183be8013434c00d8147001e0cec0478009203a01d486e817f00023d6c05880351de2436c14d869324c2066c9ae812d1f8a120c1db83df21b2296c040401b806a3bc4047804100ea4374004901d21b600047ad808707be) (ReplayFast.packedGroup 6 0x80c07d8e9301fa01a42c781510bde14240f390590cc203bc12a8853083e068c275415181f617242eb85db087a11740f3850d02a101a6307820300d2182c2d6817305ae0a3a0b9c47702e503f630585f3040603ec749807b0c0e03f49e58df1048a079c2b187ec82e705cc59041e783ce4bc402642458b921fb42b1824510820a0412a820084070a6c303837501f637c43348203055e4f7a14dc07b052f163c698428f96ce24dc9ec8a1684d7183c30585ad0c0e2ebc09d826b08ea2d9c49b859b142d09ae5c689450b3628aa03dd27500f6182c2fa826b141201ec12f81cf0c0e00d428480ae84d701ec4cd421f8de21ce203dc07b0c1e182c2fa8607175e087c457409784d6025a142cb210116263a141cb8d011626c213dc4330ad509ae90087c71aa909860e7825f8bbe16b42dc92e484af17bc1e541f7847607da033c0670601093e03382a4847f019c9b1423d80ce3b9211dc0670ca908de03386568467019c3ef422f89b62b12112d3ad1e9a260a10ec5830bd6104c60d421b9f42220a095c4a7099204aa10ac7c90ab905fe0ed817e823b04741128b848373288c0dc8b7f042a2df401c8940842b04745c2821d0d0e2c620dcc21d163204745c285590a090476511811d135206e474d8b7c837306e4454821504662d5c3988215092629f410e8b1905261bfc3e7860b0bea04ec5bf41b98372085608e87fb135106e608e89a9042a06e430587c50dee1f1c2c285e5051a16e43644215823a26a42c28b79042a11d413d411d843a2c6410d8b7d0bde08bc5ab811d01e622a428680d3226a054c5bc8a7d03ae303407d91f5048908ce06991350526379c38b411d84362df402681cf166e4a3c08e8b82845f08740d78b18843b08744a08225170a183c3e28791045e2df451181db1c062e0a117c225170a087430787c50dee08bc11981cf22be288a119c22f128208945c2821d0c1e1f1437b804d14464a1411b422f94fa25041128b85043a183c3e286f7047608cc511804d0d1e2d5c89488a901e626a4981822e84772bbc1378940846f1a3c4d48b5701e644a44544233839e08945c2821d0c1e1f1437b8a2317ee4c0c55f422f9f862afa115c2f114ad08761128b8508ee11e410e8b56844b25043e4826f15dd087670d8b788437288c4a0859b0b6a16e475541ed847a07b20f8d26f0ab9030629488e680db2e1c4a181f514fd01ae03380c080830324020406992e22802033c067102e01b40358ffc80cf205c0f8806900da019c10d87a70f561f1c3a687770c16183c40985b10bea205410e88052356202463083cd101908760f892990692200c23b8806843718740f885e500da01ac2bc85750b5e4d1a10bc7c50bca24720f8c1f1100209bc3f942098bce3b520f8c7c91035022e28a808b044e0242045c5890115060e0c18a2a83bb0ddc2b041d3a6ea09420d7c349000a10c4903932f0d06322491c8641077606bc184850d050644748ba41af8c8200141b981af09b209441f0843e83a3386c21041bb80524b1c9ed41b19c3600140d88caf27920a120d8c6370d05039e0738c88835f142c1a241a7841242d209dc60506ea04ea0cec0450731066e6258c4d0c8d065e0de833e831f148c2af401d9782007403240218042198203ac45b240e12d41c084370b1a039c91c807483074cd4562417f86ae478a0bdcbf7158905ce2cd892082df07544884165839e03245c5804c82b30b1c08b4121871a048205dc0bb1ec905463008470829f10ec35741498afa0f4a09fc20b0d8904ee15681ba826f0b241954131846208cc93f412f8c4600841de41298b06177a08ec57d0bbd046e1d086d281df18ac07741158526044e0e786ba81f300c42db837c81b717ac8c481d52055035e27f865880871d6c3b88042818f15f463d40c59926306c1e187388183077427e857f04ee085c5fb901b07521bec37a803d0dd21e8c97682370ae615d4169809d029a0f241fe817d259102f64ac870681733db42da859a816b026416d82c0815f49bc02640098ab60022055c555022502a6258930a814b07d42d486890f6616ac3cf40a186160c3c066409f81a6124204bc58b0d9102460c5894b280226da047c41314d5021e2f78878810b0bb4110830b05d102062c686230bde03cc0db86651016033203dc2c5034d01d604292be8087109c37e404189720bdc041816f0dd900ee7358e74807316040ed8ec70b7236ea01ac035236e09842c0808a806b062c8db40258af216144d6401b82ae0a3a00bc00512fd004e49b87ef14f1002600487ad0c6a004c6f8852480271f4c084839d00131f4c3d686390c6e18ac31a85fd0916192c9c086070bde0dec1b983750012004c65a8c4f087212742829361020e040c084852d074202fc2f781cf1082476c63781e90636149401580490f0213e41dc83c10036168410d886f002e0bec01284e1223624bc15a88e480373d8c2dd8dfd1afa3b44206867f0ed23a9c23e847f08921344744401785ca084400b8fa51ec616ec6fe8d7d1da205dc34086c30121005e437821b004a320c13488d0802700243d686350036005c00987ad0c6a0dd41b9862b0bfa17bc22f92310a0a4d8401a85dd0182149a01ac7ad0c96392c2fe82fb0c561f4c2f785e101f218e431b862b0c9617bc0838c5b0a321fdc0819329009220aa00dd1d50a49005e3d686350012))) (q (ReplayFast.packedGroup 6 0x368c67d8c2907660172033c0150a8a15246e885a51bc5015600a805500bf2fe42a08bfd0b4a2fb202ac01500aa36a46d985410b4a36d202ac01500aa1504023c0d9008d0156113852f002a17bc2e385c30bda15342b1837b009e16946d1803318521cdc39f92d90cf21b8c02e8c35032e33ea027c0a31ba60b246c840478736059200ac2d501d617bc2f680151bb233dc1c882b10ab9005605f82d506f600540758047009e074c02f825500aa19bc033940d19b9019e1bd805c80ab49dc940805519ba338410592ca80ab08346c280550cbe343202fc25900290176106805e809f011c05f82d506f60054075839119f2074c10680a300ce0172023c2d506f603ac07f81d3017e0e4467c820d0146017433b86f30ce24b649f3804f002a18f42e385cb0c7e18cc31d837300f206d407c8047013a09646e18d25066206b411d80ad005209540e640f999f217bc31f85ed0c76094461980350572102c161409d8146083412c8d2501f20a5487b831304e202741138d49186503fe16a839d0a5e31a205fc5ed0bde2fe42ae82d50b9246fc14c810317a9019e33792811b0a096469240559b0a344200ac1210a5e03ac0c2823f06f600545e58ced03a633ac169943e802b08fc1bd8185024214bc2e185c904722fe45ec8be100aa2f741978015040e019c5e74015847208fc5fc8bdd024206145f0837b0a5e02fc5e780151b0902fe5f08bdd065e01545ec837b0a5e170c2e480678a822ff4200836b256e119c2e480bf00ce2f1c8df80ff053102fe31e85f10c7605dc0c0817d178e2ef45e191c509ca02fc24d8421237e49e41f64239847e0dec0c281210a5e00c415d8db31ae20834051805d0cde4a046c28d110a8236d411c82531a650aee0188121030a08fc1bd852f073a0aec10680a300ba19bc93b92811b0a34342a094211b450aee197803106f614bc10680a300ba19bc93b836c85630dec2978dd917e636b4018820d0146365c02e832f0cde49dc940836b0802376c2a08d851a3d08fe0c285ef0bda08fc2b18dd8847f059470e8165071a0e1c6c44185824206142f785ed182506165fc8dd906ea0afc0b2416180f206d2090c12101d631a45fc8dd9057e167c5fc8cf91b06377c6f180a3041a00c40c28403047d048607581d318d2367c5fc8cf90146083409091cd09ca10841bd83c100ba19c496c872d1c6e30cc9b78dc306620d6c31e863f0c6618ec6ec8449036a05840d4810d064504866348bf901d633e41068d831b3e17bc31f86330bda335c19381210cee1bcc3da8227006904860908dd883a70aec5ee803f179503ae16a837b05a218f42f7863f0c6618ec075839127ce2fe401981d3036a4f44692940d0cde19c496c9261020632142f793d11a4a043466b820b014634846c181750be24bec61b80ad19523d940ae8255028e30cc4b28d4483a70b540758391243103ae16a81d301d60e7209fc82303d503ae16a85ef0bda17242ae813f01d60a6209fc5ed0bde0b442ae852f03d6089c2e385c305624f44081810d0aa631b4632813f062a097463a42b18bda17bc168855d0a5e07ac11382d506f618fc31982b118a230ec01982d70596041c1898327027e096462242d7852a0acc1608c44856317b42f782d10aba14bc16a837b0b920a6401785ef03d6041c16b829505660ac41608d0c85af089c31f86330bda0b2c189832704b201e409f8d1e856300bc14a82b305620b0468f42b1805e112408385f1052a0b1415982b105822b9468483151961074e16a837b05a217bc2f68be117ba2fe4197855d17e614bc0e98bbd020644520e9c5ef05be07ac31f85f10c7601e41b68bb70e7628fc7b291e703a630dc0ae8bc285ab0b3c0b28bf9057e3762168cd4d0bde17b45ea80331ace158c2ae839106f614bc6a782d100025034169c66f24ee197a168c0a304b635ac164c4010ffd0b06105923328190afe1c68d9e857700cc0188cea855f042c91342ad82822a2c04882a7892628c2152c59717390a8e3f18b9682cb05943e48ad304de2482089c113106908ae312822b036d0a8609c811c818b13f4062429f8f2a326214dc9f514550596594829b164d054e249816502a50a6e2f286cd0af2183466a87c50bee01a452f428f8272021204ec09d046209c2142c8ad26722a0a141c475226a23da140c5e50f16189c135c61d04be28da03dc47700f5092e0e7878b282e2fdc3dd41f18c0e01340f88e52804b009423a8eea848b505c2bc81d509f5087e16f808882e30bd40b8939e842f505c6e788de8407142c2c788410a59079e1058e3a837301a43eb417b82f628aa0b9cbf7049503be077850904fe18942f781e709ad05be10b806882a316140b740fda3ba16fc4b9401b8dfe006a077c1e50e9d025e25880ef010d022e03487c50bca1e2c30f81b880d301a470d80690362022c14189b10d1e16140e7825f1455022e04580690362183c23c80970fca0a1204bc08b00d206c430585ad0bca0d24347813b161e073c4c780971401022e03481b1086217c4307860b0bea17cc4dd8b91011611e45cc8b230d1e2ec464491db0db501ee23c8b6080d3182c2fa85b30b5a16bc3078069115e2dac4ab8477164603f403d8b9881fb160410f407b8cb6182c2f985ef00f602bc02685d50bba412c606407b8c1617d42d681cf0bbe15e45d0406980f6001430585f304d6) (q (ReplayFast.packedGroup 6 0xc25988ff11ea1fd40d29207026e0bd40038189043e022426c887d077200a40e181bd006219841e885cd04ba0a947fb854f173100c617a84b3034a21f4326813f024e07b43e0822d02e1001e2888b9e8007193447a8dcd096623fc0d2837b099a089c0a383130492066436086bf256e49f411c805701261f6436e8087000e000c018837b062608fc10a83910a5e025485881271e2102569ca836b012a04b485981271e2504b61dd83b90906126c26c812d202108e60a384cd062609240cc86c1256e373419584b311fe23d40d2837b0c9a08e411d823f010e08541c8852f1d024e549d78e8284930cac25988ff034a13340a38313049208ec71f42498c9a0dec0d284b3044e051c18980930fb23b8c093891b20ad08fe113907f1d161f6436e8f150062049c85b423b821e018c08491d11f063fd483f8edf26b2066211ccbc91b42018c8e8423583461ea2098c131127649fa116c1a5060904c611a90490d6e48040988292845317ac3ea41f98af2187442d41e58b1e0bbc13f81e50446220c962410583f204145cf41f98c3a2dc42f480f3118215e451c86290dfe4c0c99c8a90820b28e42bd861d053e445c08241f38b2212c409f41e9800a04820eec95d07320592020cbf7266a073c020409d8c3a027200ac0151751074e00a8838839b0054230414f802a053a0e4c0151aed071e00a8542836b005433241b3802a1c620d6c01522e5066e00a8d78832f00549854193802a486a0c2c015191d05f600a8d1c82ef005450e4161802a28520a0c015189104fe00a8d68827b00542034127802a138a092c01523b5048600a8646820b380c5d240e7a4ea022a070c0eb0fd20d2470d80e10c0e106c0b2870f03ba2572070c41b01ce03ac021860702ca10c464480e10e1e114c3178841002a07a42b081c121d903fe775878a81f3059423b8eeb12e903ae425804281bb29d44998b69108e31c206cc4ab0239030e0e481648087010c06640bf927e2b22021c0430559028654580910925010e05f814102ca028402180c303be073c06c8479092629fa06cc1df039e05046e78a8a8187010c0a080a1017e030c25a81931515030e0a08b9a8087028405f814102ca2a2c5c68479234e1f1437b80c301061c9c0d08b67195a1ea402180c9023a4cd409c8ac8818705945c691a70f9a1e243e2875b0dee11e42fb80891686073c71681c72152061c56480c9240e36bc5b386a30239030600a84b3034a19341798591191e020c3d489070a1e4c7c0f782508143011c05f8141151617dc30587c509660694179822d05f606cc0508ac8808f193417980bf02822a2c13a85f7092639040e780c90aae011c0ef40bf828228c205ac41102c902b61aa81648153142c1df409d8af203f203cc0150151019e092878a80bf076c2b4405d858a43ea02ac0c303bd013e0d78164808f46bc7ac4015809e017400a85c30b92197400a8055008d013e02e80150c7a18cc02f83970212041427b804e80bf00540848d6680bb0b3c2f1801500ab043c02a863d0c7e18cc31d816080ab376416780551bb600546ec83970b4a371a02ac047002a044402a80c900ba011c00a81090b86172ca1c405d802a011c084863f0c6617b402e4055808e005431e85ef0c7e18cc2f6863b00aa043c2b181b480ab011c00a810900a9017612e8327027901560238055002a18f42e1863f0c6618ec2e4865d036901560878014809f00546a68d5f072a0e5c6ad863d0b8618fc31985f10c7617241578cb709aa2d84224883b0335011e2f180151ace0e5400a85c30b924ec423640198712059200ac5ed00be0064027852f008e00542f7863f0c7601540f58823035602fc051805d1a3207e4940866f00c20dec2b18dd080bb028c03381650c7618fc2f781eb104606ac29780610cde4a040fc805c80cf17bc2f6837b0ac6037202fc04f008e00542f785ed00be2fe42b1806706ea2f82033c3650731017e2f785ed04163464692856300bb14bc68693e30cde49dc61483751a21006600c80550bde07ac1139371008e005402e820b1a32305c68683cf07162efa02ec01500aa4dc40df884d005617bc0f58227009e17b402e401980aa4dc400a81bf109a012c01585ef03d6089c02780470bda006402ecbed17662f742d286e3079e2fe45fe835d0a7e2f8200cc63b0c7a0fbc29785ef0bda17c400c8d191856364462a81cb06f60b0405a8295028e03040938556803314bc2d280191b3e34346d1827d0a7e362200cc52f003219bc338927725b230a43718c33186a14fc6104055808e0154027852f002a017402f8bed179e16946c28bf917fa1b6429f873f17c230a45ee405f809e17b4023805500ba14bc00a85ef0146017c68c85a51a4a34a42b1853f06f6344436f866f24ee30a4686405f809e17b4023805500ba00c429780150bde3614940866f281a0dec2b18dd10032367a02ec52f008e00545e58cdd19ea09f42d28ced19f214fc67d405580aa2f2c1058cdc80ab08342fc404f802a17b42f7855d1ba216942cf8de2808f00542f7863f0bda18ec0f980470aba094c5fc8dd1009e015467c8249041a0ae446788cd0b4a12fa02ac5ef0c7e18ec0de813e809f17bc11381eb19f208a46a24047802a017c2f7806700aa07ac2978015008e150402e804f1b5101760e9852f0bde171c2e185ed0a9a158c1bd85a51b6a) (ReplayFast.packedGroup 6 0x265c0344031800e009422580e0804b001c0188041004a010c02f861d008e505c515926525a1011e0038041004a010c02f858f008e073c2bc825e80bf163c02381cf24d228dc30587c50dee097c249829314ea09b406980f310bd011e2d380ea8087001c02080250062010c22580eb146e073c043825e808718740038025006215e42258607175e4b42012c041006200949618043008e21dc45140478086011c01880070bca03cc02f81b90f8a183445b8283171d010e02380252586010401880070086019c079805f03721f144ee88e3146d019e033807b137d019e9618a8d019d011e012800703721f1496185e50dee0202012c041151a001c012804701e601340e7806904da124ca0b4047806206e43e286f700ce01042f2860d146e49ec1424025808200c402181b90f8a06dc2f280470f1600941228086808f1bdc023407b84ca2422034c26b19a9019e2f281b90f8a019c4c580fe80cf00c40dc87cb0cce1e845b08041000e010c4238a7900be03cc9698b2b04262cb202fc04114f206e43e587a10f861c043e286f700822a34021898d01ba28dc44e8b690b7a1404281915f03b2032c0fa824e8083017c981804080bf022401880690f8a1bdc003805f00fe019c03d847502ca05ec562818302760a2c992844711563f4c456407f800e010403487c500be4b0c37b85e501fe1e2c07a87050c1a2acc5fb81cf07d60104045800680cf010c003804100d21f14044805f22524b0c37b85e500ce31ac3c5940717ee3f0c0e7807f0e0a0fac045c1f118b60b1407b82bc80cf1794033408980820b1403487c5000e1794045928f012a02349478088812b010417a827f253a4a8a045c041000e4fcc96180690f8a1794045808da4ea1e2a045d3f32586022603487c50dee179407980818496013202fd417181501063038031019a001c327805f0b1e020402080690f8a1794045878b09560504961408180be00c40039417011203342bc808111022bd489a81b115c9022613780428103160c2bc80f3169501fe2f2860d09f5017e06680690f8a1bdc02185e524ea01fa020c06901021f12018c05f0692001c018927500be010c2f280410f8a1bdc03fc78b008f16e430e89bf253e3f2a020c0690372182c30792990b5a03e2018c05f000e025c066803100be001c04b80cd00d21f141a480f30bca5064a0b807f0082196c003805f012e0d2407980cd011201a43e286f70c0e05cc0e7804703e215841c282028113017c0038097019a01a43e2834901e617940779299258605943c59419282e0c1c03fc60d16dd017e02f87b700fd020602681cf050101fe02f812b0199017e003804d039e4a3c02f807f0b0604a44bb407f94d624145a5405f80d21f142f2805f0c1a2d2a02fc5830115013e35c8164808f12c40578419015247fa020c00703ca09fc312830702ca075c2278842800f017c02080070fce02442ef8a308083465c003c00700d21f1402f898d1739001e0038041008e0332020c05f171a010403f8479009d01fe02f80410fce4b441a488288083017ca17400780be2e74003808d00be0202003c05f173a15e4518807f000e01a49f980bf0f89001e02f8a3100fe2a2c05087870f8a1bdc385800700820a3c564400780be01fc04481cf000d023602f81f880ff01fc0214081823a2e742bc816e80ff017c038c26f15fd010e02185e510de253c46a857f13b233543e285f700d223ea021c043035e01c2021c043126e21bc4a78475056d01c60d880e08087010c1a4807e808701c441b804300e2077c0e7808126d6097a021c08d008601a43e285e50c1a24ca046c081128a03942c6804300d21f1437b80d322520a4c23b81cf02ca196c8f983bf18190206437804300d21f14a0b898480e3017c4a58945008601a43e385e500e2000c437878480e301c4079807f808601a43e385e500fe04743fe892a80ff251432d804280e32514038886b009a12cc02180690f8e1794040807f02720252040c04d039e010c03487c50dee0304520407f85e210ac3314071928a010c038808100fe303413f86250c0a07241df407f80862514038827f05e218940468509182205f40bb81a301f601fc014830f0401023603886070ac226e4040858d17d214949708c5a80e322f42f2804300d21f1c3c24043819a023402189450c9a06942d088e9024e348c130808880870234066894511d2010c09388f500e20222093c12701d5023604680cd128a039445e80970112073c47485e502ae0a3437f936b0c51023604680cd128a18940f98089024e23a2046c0cd025a251402182ed0c4a1ebc04488e900e324ac04688d511f620dc0388153213e222c49b412d819a2514474812d0087010c47a82c2825b193494b8089024f073c24988fa81cb017c4a540c184d22352043c025042d017e0c4808700d21f1402f886f0869025684c811c810f06240348a370c3a115a01bcb6b03ea24da018c65b011500b61a88164800f0a9c545400385ea04dc9038003000e030401686b308aa010a016c0070006193409b81a50966133411381470626158c83f81990d821afc32992d900623c5404d8073006e00b485b87e91d1500c66d09305024e3a2c9cd90b6800f000c0d284b3010e03cc20f84ea800712cc47f88f50c9a0bd4001858f010e039427985d70baa17641dd862d0d22141c9bf88408007)))) (q (q (ReplayFast.packedGroup 6 0x54404a409b81ee0b1408b40738c421f5497686c90eba1ee43a58085030600b477f834d192a114436983d9124605e404d84bb01aa0e841d284c7084a1dec0b892d9023e4f840394081904606f4480403f877205ca003c043007e4c0c2f5804d00f602041f58006810303ac2cd80a880f70154306879d03e204aa01fc03f01ca03ac02a803f000e179c3dc879509fa010c76680a8807f010c027806f00f601540758081011602dc2f5878b0faa1e6c36492010f3a0a540698cbd056a027c06582790b7a16cc0e7803f07d60284070812b01de350c29d826f066207da040c08b010202de2bc8054810303ac037804300f6034c04040af874e052201ac0350085021e09f816f0542047201ac087036e17ac02a8035018a163432086350c3a013c0d1808b012e13c406884bb02de1dbc45c4087808e010c02780eb0152036c034c1ed0115019e13a804c809f3224043806900ce136406b856320ce070c0e081bd015e1fa402740af99963c5c5084087810e019c06b8e1b0692049a043c34903a2035c034808703b202a2043c06900ce035c043406980d23222052cf05206205347b8408186b20132034c68300d212dc08180b7096a054c257806701ae040420d81dd273a113423181de80d3035c03387230c821494295862f08621584300813b02c206b2033ce1b00ce4c340be81530d05019e06b812b191203240d78349019a1a0c0a980690bd603fc1498cfd01020754033406981ce02fc03480af0ae2029207fc61f01ae06bc1a480e70df103ee74a84871d3d035e34186370bfa2fd40a984af08623224081817d08d503362188ca50d06054c0be91b0810f158c861407f80fe034c04340bf817e28aa042c02d0109031e22e81dc818b01bc31280c5036a06da062c1f30189017e1ab830c806b01bc0db803500be01bc2c940358c4a06d401a405f8c6a01bc02f40c580de011a01ac06f006902160c191fa80df01540378105018a0954150811f010a001c6a08e1b02f503160828e1b018a08840ff40c580de0a84101808500de0a8400380c500aa179c2bd9098818b0214021806f05c609cc150811f000e179c9008055051a35640e786ed012d01be08284b3010a001c17880c500de0ba41738211008609cc02a84fd046a031c3d392010346432c756406f820a01bc066807909ce1ea2066c105019a0214003805509fa039406280d7025a010c10880c70f36187c11440cd89660bc403e842b019a1f4206bc08501ca097406282f103761f442e985dd04b2010c35480d700a901be0828e1b00dd033616e824680df041411a81050346041425982f102da3ab406480ff00de046c20f84ee80df01bc04280fb018a001c13f82eb00aa084427e80c70f4e1eac3ae874d25e60f5c06640c7818e025a07fc08501fe0c3c08dc10509660bc428c811b00061f440aa85d3109d046e21d810505e212cc5dd807d0376068c8d440c5820a0bc4259811b018a49c40b9411b85e24c8a062c085023603ec00385e705e20ee412e805501d643f41a187d104b2174c04b855301de031208dc1f9020b041404b808d010a001c2f3819b03a6055c075813f240e05cc094811a83a704140468055012e0e9c04280070c3e025c2f386d3240e04a20cdc2a1023e0414042800700aa481c0bdc097011604a40e941058336193c903810500a9035e09580ef012e18747d780d6810b03dc0bd82a10109080e213808a829300b43398775029105ee903817b01e6000c10980550b1e34c409586050405084e300812b01de167c10a417b81e6000c10981270836015404b808b005a05ea109c213052e04aa109c2131966094c30142158836049c29785612339084e02a80f30407025c054871f00990806209808c82f70e9c0bd917883bf106c09381df227507e6150823483e709a405041f1992e02a20f6c04301a601ea0f2cf050462428a0efd147090e40c20ecc00703b6010a0ebc4d1269e4fb406741d3884e1dca02dc37b00b501861bd806081bb0dec06e40cf86f6033a0e4c37b06d106e61bd836e82cb0e2c0b241b1871a05920d2c41502c906661bf816483130e3c0b2418388e605920bec483099505ee24183ba828b120c0a2411d893e04720bbc4a1023905ce251811c82e3129408e416f899204720abc4ad0239054e254811c8283129c08e413f8872047209ec13d03a504ee3008e92825b0bc4096413997ae132a05fc413017d04de48a89ed15f62a7c2d18b00802b00541bc408984ee09d40444135881e0592096c2870269001e0038b9e820b001c082412b800e2e8a094c0070a21049e003870281ff001c35940fb800e203a07cc007062d03de0038a4281df001c91b40eb800e2492073c00713310396003881081c3001c40c40dd800e11f2067c00708fd03360038b2e817f001c50540af800e2752054c00712a102860038b08812f001c5a64095800e2b3a046c0071729022e0038b708113001c5234087800e2ad2040c00712d501fe003887280f7001c4604069800e239a033c00711f1017e0038325252e2e7a02ac007174901360038a90808f001c4e04043800e28e2020c2a5054500c61378a52804b094c102825927a5001e0129207006200940d880250082001c02a80250c4600c40038be9245209ea020c04101ce00c2020c03103620092018c02501c206bc0188a8d000e00941a4804d039e) (q (ReplayFast.packedGroup 6 0x33440c990c08023000c02a8057000a0e7c2ac8023003e03a40ee8147006a043408182c7000e028c04980610ce219d496c86cb0d86004412d8259004a392c0c9916322ca075c3f54011828e06ac0138023003e001487790971a363f2483190ff00661d8410c81951dea09a40ae81e103c63bbc10481bb0035001e0498057000a00d40258009147e4f4416f810d21de418c07481dd21fe051c66881cd2201001600180651f26156c03a807700223e1c00380451c161364002805f04163d84129819f10450116001800700ee01947c9855b0811001e00180111f0e01dc0328f93006a3e3c3088c57024a06f40df8f611ece014c0228e0b072a04441a08f851efe3d3c7c8935b014e05e41ff8006808b012403b401180ee01147058011009306f47b0802b8416017a008c00300ca3e4c2ad8077008a382c05183a100ea089c0f7802b00923dfc00893bb0ada19fc329805a808b000c03b80651f26156c02281ef000601947c983951f0a0fe403d92cd00ee01d41138559035606fc7b391d70b3e3e5203dc0651f260e547c28f7f23b23e3a03bc05f1eaa01947c980351f1e08341038e0b1ec20e547c28f7f022204247a78f37014e096c0ba8c051f2901d600180651f26156c0f580911ea901ce02a826f07a901967c78f7f0362382c0328f931f1e3dfc0d88e0b03323e141448f61008a3d54103805e801300240014071930e000a035d16321fe3a7480086b5085d01069c08002806b000c02a8073007a156c01a90a300be00fc0ed8070807f015448f403d8fa6000a01ac003006a01cc8a4855b05be07ac113803d228e00fc89b819d206a0ffc0f7813f035606fc0de8145221e0004166806b26be1b8495b81b90a6e01ea01fc003009e01cc2fe91490ab600d46ae8395226239bc01f81ef024a117c08c848f19a500fe0198073228a01240258f051ee20264224805b04ce037201ec00300e63f442fe855b006a35746f5913b007a118c0e68e9103dd00f60f58227006a01cc6ae9137033a0fe419a81ef039206ac0df81250e6e443c24c92cd282100d600187d3000601cc2ad803d2146024401e90a300be00d41038000806b00f401a8005110500d6001803d214601cc2ad92b10c6a19042c886170b3e17442ff914b040a010401381db007e00d451b403d800601cc2ad84d905be01d401481bd007a490402f403d80aa000c039855b05be136403a8029037a000402981bf221e07040d581eb0376089c8188395226244dc1978077007a08dc37087dd2256314c188403da06201dc113803d1ee204040858fdb20da10a411e912b080201ee12e914a80ef02cc0588fdb02023dc203ac073228a40c40318049009639bc8988f05014a3dc404c86a080e7000c03985fb0c2e18d431c8075260a1fa4128800300e6211403a85fb0fd2428c98287f9228a06340f28183009e050a03ac075228901ce8a2807300eb39bc0d8913080e70fa489b9145033244c2035c027258e088c0ff405f80e6015448c88e900ea251402f80d300d6001403b894b0b0201ec495859110de044c1044077800623a402f80d300ea25140048183013a253a035c0550182246202fc0551232017c00280c080bf000c41b886f00ea23a42f587f1129e15e4364920100be00244a5807711aa06dc8a1806b121501de001894f11d220dc437857900be00244a584fd0bd61b243c9807712b624aa03bc8e90bd61b243c9816280bf000c02a891900ea251402f883710de23a42f5894f0af218a43888183034a027413180c9030e05ac0ac811f11f62584910890b039e0a840db856700ed01fe02a822480bf01fc02f883680ff0154001863700fe4a344a688e901a619143208075128a24642f58ca1129617042c0807b0316073c49586bb198a036203fc05511d2034c322864100ea251448c818300fe24ac06c861f195604c43b188d50dfe045203fc183005a04d4228920d09b9017e03a89450972055c495805f0b06021202fc003097224ac0ab8637251a32844a6805f129501de042892a80eb01dc4a580751256022430f8141117a23a4043807e8113000c03a892b00ee252c04490e3129a022c2768936811701dc4a58075125623a4903807e811301dc4a58075125623a403f8089240e24da044c00300ee252c03a892b11d201fc4a78987194e101425d80af02dd01de001800900e6000c32480ab129a01d4495858300ee21bc64e4077816a199c289894e80eb000c03b88e9137a23ec13a894f10de01d42bc8937197a022441b40779296160402a800311d226f447d82750c9224644a7886f1e5a062c03c890b00ee20dc65e80728113000c02a88e9137a23ec32489190112242c03b8224811306cc94b894a80ff20dc039807b8b0e0d5c04f4073809e24da037c9b100aa1862034c05515f209bc4a2406780aa07f4572405d9fa2000a02ac7c90005013607d8e30808f45e4243903e8087053c0e39314806b275c51988e90e3e2832003d2b72859000e0278043008e001c001807f00b9001e2f580b701d618a437f80f72606019c01a800300d20a440e78006808f0b34001806900b9000e023806f012a02a404480c9008e01bc07c80f7000617ac05b891103b203cc045809b011a025c0268201043a165402a807b069601ca04dc0f70342026a044c04700de017605b80f901ee4774139805d0111011e01a80470152) (ReplayFast.packedGroup 6 0x18dc088808b0a9e154487e825d0272108403d80910c7218d4246855102460ba448081cf21fa027c03d80910c6e05dc0458f5f073e001c007400b80f6024431b863900fe18d412682530246142422c800100f6024431c863500fe093412981070246176c14c800100f6024431c863500fe094400b824d039e0444045849708463d7c110800a8057072c4814023808a14fc20f81dc802f024c00040158c7218d412980808003017c000807b018a025c022802b011601a4027826f004e019405681832265004e137802280030004011801184de017a000c03d002200cc03f805f002600040fa80150062021c0158063002e240412a8c2c802f017c00081f5006213644384015802a017c009859f00590056008803300fe017c009800103ea0e541c88d57236a00d426c805d007613540f380951bc2023c629881d01490046009805f002e0054008803500ba108a009c0131f42094c03f89010135004e1298087018200ac31a86390086108c01a807f002603c444140438c7218d4019808100fd005e2af93050086005c03f4043a54200d402e8004807728ac01c8b8c805b0004105803a802b46d43f4854a8027004473881652265004600c81891cd1003e023804d036201aa005c0a7000f0a6c488822e800b06940344003806a0014003810f17a6040c086805f0006022c05087b100e213bc005938f02820224121861f03ba0de40638049008602a413980f523ba285a001c05f0006001401a810f03ba0044005805f001e1514016804f0aee004c5158b61002a372407e402d9d0a082c877401580262d840038035000a043c008800b001e01242bb8a2b012602b40d88a7f17de0d62009c013009e019a009c007006a001408780110016017c0c181dd0006003c2a286b4801f001c31a800b001e004c00a804f005a238200ac04f0026003c00380350c6a002c0498015005b157c2c7917d030601ba00ac57711e2364c1ac4013801e001c01a8635001602ac0498577009e072c2c788dd002600b4065401391de23f4494400f806a0014003810f17a6190c04986350016022400a818f0096004c0078a2b1d3a39740278183142607d44e44015821e00540ee404b806a043c31a800b031e012a009c007006a00140878635001602ac0c780890126190c5e981dd009e0054007806d00263972055c58d0abd00561298259038a0b9400a406d805a02b40078e9d1cba393c0c181d500da163c4c940a9811607745e987b1014213bc2598141092a090c22691eb06f2002c29e8545027a058405d925b0096003c3458df9015a390c718814b111d000e01a8093009e001c01a8005021e07740088003015602bc0448bd3020602cc00a8147006a043c5e982cd05e204840af80a9018625ec82681b11c61030e70f81b1200102a60548ff281671c8c12b40a9859a051c178897b0242057c81f4003806a0014003810f0006029e02980a922fa45440538183016502a602980a922c606c473d40a9814e02b4054400f83621efc85f4003800a00d4003810f17a60044057808903ba157c29e81610a8a000c121925b1eca012c02a83ef07ce003c06c405580aa030c5b34055815a00b45a1404b9d0a069c8774003806a00140878bd302c2004407182f10242057c0018377037500460038005006a023401a810f1d4246640d89180800f017c0278005006a043c02a8011000a001c72e82cd0012081c727804b147e136416f81eb1eca06ec0d581bf1d0a051c0ae8e63026637e202ac011000a001c01a80551cba024c0818e1f00a639ec14e803080ab001408780348023001401a810f0021011e023917e80230014003804f002100c602a8030819b015409b40038456000a065c055119102ae0558002818b211400140c18f4a000a05fc05505c102de02a83c68167015444f40b18a8e000a057c0551d8502a602a93fc814f015480a40a5a782000a050d3870005027e7368002813b4284001409b95d6000a04cd3130005025e5f88002812b01540d44093858e000a048c6150005023630980028117192400140898c22000a043c5ff000501ee2fd800280ef0154428407580aa21fa039c0551499019602a8ae480c3015456a405b80aa2b5a02bc0551079014e02a831080a301544f940498aaa000a022c559000500ce2ad80028057185c001402980aa2942013c05515fd009602a8b0680470154581401f80aa25ba00dc055153d00460018009006a4f447278ea10ab201cc008800300aa00d42ac8253048e006c0138e63021a496c1638103130e4f5c0a3856702ba05a412d80250622387c7188ea31cf601441dc80b30d5604e4107401b803e000a008c0030046007a005c7ad0005001e015804f00ae0e7c0018055000e004400d80a300ae001401a855b0ab2077402290ef212e346c87f8033076a19c433a92d90ed60b1c08690630016019c22280290092236c48988ed0a2e0d62024c191019d00a6418882f103e0bfc410400b800600d4086906302063f2401990ff0c26024c0a380df01c608641a3874918123bd4872826902ce05740b4825d04663bbc0148121220a0ff42cc833b0482002a022c003006a007e16382048037000c0518035041a430c84b90b50ab20964019820521560a541598fbd0302365402d40118046007c003809300ae001401a80e9021a051c0ee8011041a42fc84b90b520b6))) (q (ReplayFast.packedGroup 4 0x14bc14a81f504360074058800d0836000c87f844921dd003e027805f001e004401f80b70f060092010c01700ed002e0058004803300fc01c805e802b157c002c05f000a09bc02840058022001430e8024800b017c2cd805f000a09bc01340058082002403f800f002a381c00b8205000a02f41548018800b013c0348005083646648818183006d00669c4807e802b163c04f400f802e00c402f400d834a02d4030400181320002005c08d0001001e02780010016001c022811103ba151400c8021001a43bc0c48e58801b000400c80070222002c0078023001a3a142d28e8c801b00040108019000e0114088800b002a077429780a30312082c001802f00b24cb4337810723ce4a047f9935d03f634848bf9151018e00340e340218002006400380450222002c024800f03ba15140118e8721e2082c0154019800e01140248055001f00040058007008a0444007801597b62f4c00c8bc8801f003c00a8021096201fc2c880bf013900860078094802b02540008007011a01e403f400f8002001c046818500fd002e0008007008a002c99e841b09d2473404682aa801700040038045011a1f8403f873d032e024c029802103d1001e03d80910116025403d809100fe18d4003809f0029001e000810d00fe01ec04881070016056c03e848d0106) (q (ReplayFast.packedGroup 3 0x140138065000e02b40228001007e01d406980b8800f013c005803f004e076c00285810006019400080ed0a3e1e6437f8007008a006c0d9904300e9001e01f8027000616040ed851f0f321bfc00a80070012013c0ed806513220a4c06480d3195a0082004c04f0016009c2c0803f03b6147c3cc86ff01da000c032829301a6099400f81b300ad000e027802700ca000c056803f25f2017a001c04f000a0194000803f008a017c0bf805a8003004400c8027002e002c03f800f01e600240018885000204ba001c04f00be0024008807f001e03cc001807300ca160c2598157010a00a2001c04f01e6163c00482f700ca) (ReplayFast.packedGroup 1 0xc002804900be000400940038022017c027800b000a009c00180650002001c0568045001206cc0664009809e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39329 : (runProg 6 (evenMask 217) (s39329,get4 s39329 0) p39329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [57] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h76 h84 h87 h90 h98 h107 h108 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u88 := (R u24 Z1182 24)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39329 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4467 u63 63) u127 127),(R Z7283 u108 108),(R u1 Z4 1)⟩,⟨Z958,(R (R (R Z5362 u63 63) u90 90) u127 127),Z958,Z958⟩,⟨(R u7 Z1996 7),Z6029,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6731,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z292,(R Z4987 u117 117),Z7468,Z292⟩,⟨(R u121 Z1276 121),Z5489,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2268 u12 12),(R Z6220 u108 108),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3376,(R Z6856 u98 98),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z574 76),(R Z5107 u84 84),Z7624,(R u76 Z574 76)⟩,⟨(R Z1574 u23 23),(R Z5643 u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u57 Z2521 57),(R Z6409 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,(R (R Z6993 u28 28) u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z722 7),Z5245,(R (R Z7810 u52 52) u98 98),(R u7 Z722 7)⟩,⟨Z1822,(R Z5833 u117 117),Z1822,Z1822⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6592,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3756,(R (R Z7148 u98 98) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4906 u84 84),Z7327,(R u65 Z23 65)⟩,⟨(R u87 Z1051 87),(R Z5395 u90 90),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6074,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6760 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5020 u63 63) u127 127),(R Z7525 u28 28),(R u7 Z339 7)⟩,⟨Z1360,(R Z5517 u117 117),Z1360,Z1360⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨Z3425,(R Z6876 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z603,(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z7680 u52 52),Z603⟩,⟨(R Z1653 u88 88),(R (R Z5697 u63 63) u127 127),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2590,(R Z6436 u108 108),Z2590,Z2590⟩,⟨Z3615,(R Z7031 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z796 76),(R Z5273 u117 117),(R (R Z7851 u52 52) u108 108),(R u76 Z796 76)⟩,⟨Z1871,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1871,Z1871⟩,⟨(R u56 Z2881 56),(R (R Z6624 u52 52) u98 98),(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3789,Z7176,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4933 u117 117),(R (R Z7375 u52 52) u98 98),(R u65 Z62 65)⟩,⟨Z1112,Z5424,Z1112,Z1112⟩,⟨(R u121 Z2128 121),Z6108,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),Z6787,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5056 u63 63) u127 127),Z7558,(R u65 Z427 65)⟩,⟨Z1392,(R Z5568 u117 117),Z1392,Z1392⟩,⟨(R Z2423 u43 43),Z6324,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3471,Z6896,Z3471,Z3471⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R Z7757 u28 28) u52 52),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1703 65),Z5741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z6480 u108 108),Z2646,Z2646⟩,⟨Z3661,Z7062,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5312 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,Z5964,Z1924,Z1924⟩,⟨(R u57 Z2948 57),Z6664,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3854,Z7214,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4964,Z7417,(R Z166 u12 12)⟩,⟨(R u24 Z1193 24),Z5454,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u107 Z2232 107),Z6168,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3328,Z6823,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5078 u84 84) u90 90),(R Z7596 u28 28),(R u76 Z470 76)⟩,⟨Z1487,(R Z5613 u117 117),Z1487,Z1487⟩,⟨Z2484,Z6354,Z2484,Z2484⟩,⟨Z3521,Z6937,Z3521,Z3521⟩⟩,⟨⟨Z689,(R (R (R Z5207 u63 63) u90 90) u127 127),Z7786,Z689⟩,⟨Z1737,(R (R Z5773 u63 63) u127 127),Z1737,Z1737⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6555 u28 28) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3713,Z7102,Z3713,Z3713⟩⟩,⟨⟨Z885,(R Z5340 u90 90),Z885,Z885⟩,⟨Z1965,Z6002,Z1965,Z1965⟩,⟨(R u121 Z2964 121),Z6708,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3879,(R Z7257 u98 98),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4647 u63 63) u127 127),Z7298,(R u1 Z9 1)⟩,⟨Z973,(R (R Z5369 u90 90) u117 117),Z973,Z973⟩,⟨Z2035,Z6036,Z2035,Z2035⟩,⟨(R (R Z3092 u52 52) u64 64),Z6742,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4994,(R Z7477 u52 52),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1282 u90 90),(R Z5495 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2313,Z6232,Z2313,Z2313⟩,⟨Z3384,(R Z6860 u98 98),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z580 76),(R Z5113 u84 84),(R (R Z7628 u52 52) u108 108),(R u76 Z580 76)⟩,⟨Z1580,(R (R Z5652 u63 63) u127 127),Z1580,Z1580⟩,⟨(R u121 Z2535 121),Z6414,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7003,Z3589,Z3589⟩⟩,⟨⟨Z761,Z5251,(R Z7823 u108 108),Z761⟩,⟨Z1829,(R Z5839 u117 117),Z1829,Z1829⟩,⟨(R u62 Z2790 62),(R Z6602 u98 98),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3762,(R Z7159 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4911 u84 84),Z7337,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u24 Z1077 24),(R Z5401 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u57 Z2091 57),Z6080,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6767,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5035 u63 63) u127 127),Z7533,(R u7 Z343 7)⟩,⟨(R Z1365 u28 28),(R (R Z5531 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),(R Z6286 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,(R Z6883 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z615,(R (R Z5144 u84 84) u117 117),(R Z7735 u28 28),Z615⟩,⟨(R Z1657 u88 88),(R (R Z5707 u63 63) u127 127),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2610 u98 98),Z6446,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3620,Z7037,Z3620,Z3620⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z5291 u63 63) u127 127),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1885,(R Z5923 u98 98),Z1885,Z1885⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6634,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨Z3806,Z7185,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4941 u90 90),(R Z7386 u52 52),(R u65 Z67 65)⟩,⟨(R Z1124 u88 88),(R (R Z5430 u63 63) u127 127),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2151,Z6124,Z2151,Z2151⟩,⟨(R u126 Z3302 126),Z6794,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z440,(R Z5063 u84 84),(R Z7568 u28 28),Z440⟩,⟨(R u76 Z1439 76),(R (R Z5576 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 Z2428 107),Z6330,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3481,Z6900,Z3481,Z3481⟩⟩,⟨⟨Z653,(R Z5181 u84 84),(R (R Z7761 u28 28) u52 52),Z653⟩,⟨Z1714,(R Z5748 u117 117),Z1714,Z1714⟩,⟨Z2658,Z6492,Z2658,Z2658⟩,⟨Z3670,Z7067,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z854 65),(R Z5317 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z5972,Z1931,Z1931⟩,⟨(R u121 Z2952 121),(R Z6675 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3861,Z7222,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4968,(R Z7430 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z5460 u117 117),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6178,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3337,(R (R Z6840 u28 28) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R Z7603 u52 52),(R Z491 u90 90)⟩,⟨Z1497,Z5626,Z1497,Z1497⟩,⟨Z2495,Z6368,Z2495,Z2495⟩,⟨Z3531,(R Z6949 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z696,(R Z5218 u117 117),(R Z7791 u108 108),Z696⟩,⟨(R Z1787 u43 43),(R Z5779 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2729,(R (R Z6564 u28 28) u52 52),Z2729,Z2729⟩,⟨Z3727,(R Z7114 u108 108),Z3727,Z3727⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5345 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1973 u98 98),Z6007,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6714,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4069,(R Z7261 u108 108),Z4069,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4679 u117 117),(R Z7312 u98 98),(R u1 Z13 1)⟩,⟨Z1023,(R Z5376 u90 90),Z1023,Z1023⟩,⟨(R u56 Z2042 56),Z6044,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3106,Z6747,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z306 7),(R Z5008 u117 117),(R Z7488 u52 52),(R u7 Z306 7)⟩,⟨(R Z1312 u28 28),(R (R Z5508 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2320 u46 46),Z6248,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3390,(R Z6865 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z589 76),(R Z5120 u84 84),Z7654,(R u76 Z589 76)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5665,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u121 Z2548 121),Z6422,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,(R Z7009 u98 98),Z3596,Z3596⟩⟩,⟨⟨Z774,Z5258,(R Z7835 u52 52),Z774⟩,⟨Z1850,(R (R Z5846 u63 63) u127 127),Z1850,Z1850⟩,⟨(R u126 Z2818 126),(R Z6610 u98 98),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3776,Z7164,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4916 u84 84),(R Z7357 u28 28),(R u1 Z38 1)⟩,⟨(R u24 Z1088 24),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6092,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3199 126),Z6774,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5043 u117 117),(R Z7539 u98 98),(R u1 Z392 1)⟩,⟨Z1373,Z5543,Z1373,Z1373⟩,⟨(R u126 Z2388 126),Z6298,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3447,Z6887,Z3447,Z3447⟩⟩,⟨⟨Z624,(R Z5151 u84 84),(R (R Z7743 u28 28) u98 98),Z624⟩,⟨(R u1 Z1666 1),(R (R Z5716 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,(R Z6464 u98 98),Z2626,Z2626⟩,⟨Z3637,Z7044,Z3637,Z3637⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5297 u63 63) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1895,Z5950,Z1895,Z1895⟩,⟨(R u57 Z2940 57),Z6644,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3827,Z7197,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4953,(R Z7392 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u88 88),Z5436,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2162 u46 46),(R Z6138 u98 98),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3317,(R Z6802 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z458,(R (R Z5069 u84 84) u117 117),(R Z7588 u28 28),Z458⟩,⟨Z1461,Z5591,Z1461,Z1461⟩,⟨Z2461,(R Z6336 u108 108),Z2461,Z2461⟩,⟨Z3500,Z6911,Z3500,Z3500⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z7771 u98 98),(R (R Z675 u30 30) u46 46)⟩,⟨Z1723,Z5762,Z1723,Z1723⟩,⟨Z2663,(R Z6544 u28 28),Z2663,Z2663⟩,⟨Z3690,(R Z7078 u108 108),Z3690,Z3690⟩⟩,⟨⟨Z869,(R Z5322 u90 90),Z869,Z869⟩,⟨Z1943,Z5980,Z1943,Z1943⟩,⟨(R u121 Z2956 121),(R Z6682 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3866,Z7232,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z267,(R Z4975 u117 117),Z7455,Z267⟩,⟨(R u24 (R Z1203 u23 23) 24),Z5467,(R u24 (R Z1203 u23 23) 24),(R u24 (R Z1203 u23 23) 24)⟩,⟨(R u107 Z2241 107),Z6188,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3352,(R (R Z6844 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5092 u84 84),(R (R Z7608 u98 98) u108 108),(R (R Z517 u12 12) u43 43)⟩,⟨(R u126 Z1536 126),Z5632,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2503 u108 108),Z6377,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3548,(R Z6961 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z704,Z5223,(R Z7796 u52 52),Z704⟩,⟨(R Z1791 u43 43),(R (R Z5788 u63 63) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2740,Z6574,Z2740,Z2740⟩,⟨Z3735,(R Z7132 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5350 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z6012,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6719,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R (R Z4185 u63 63) u84 84) u127 127),(R Z7266 u98 98),(R (R (R Z4185 u63 63) u84 84) u127 127),(R (R (R Z4185 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4729 u63 63) u127 127),Z7319,(R u1 Z17 1)⟩,⟨(R Z1044 u23 23),(R Z5390 u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2067,Z6052,Z2067,Z2067⟩,⟨(R Z3121 u108 108),Z6751,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z335 7),Z5015,(R Z7499 u52 52),(R u7 Z335 7)⟩,⟨Z1353,Z5513,Z1353,Z1353⟩,⟨Z2334,(R Z6264 u98 98),Z2334,Z2334⟩,⟨Z3417,(R Z6872 u52 52),Z3417,Z3417⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z7674 u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1635,(R (R Z5686 u63 63) u127 127),Z1635,Z1635⟩,⟨(R Z2581 u52 52),Z6430,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3610,Z7022,Z3610,Z3610⟩⟩,⟨⟨(R Z781 u12 12),Z5266,(R (R Z7844 u52 52) u108 108),(R Z781 u12 12)⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z5856 u63 63) u127 127),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u56 Z2828 56),(R (R Z6616 u98 98) u108 108),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3783,(R (R Z7168 u52 52) u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4922,Z7367,(R u1 Z42 1)⟩,⟨Z1107,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1107,Z1107⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6101,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3203 126),Z6779,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z418 65),Z5049,(R Z7545 u98 98),(R u65 Z418 65)⟩,⟨Z1388,Z5559,Z1388,Z1388⟩,⟨(R u126 Z2394 126),(R Z6312 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,Z6892,Z3456,Z3456⟩⟩,⟨⟨Z635,(R Z5165 u84 84),(R (R Z7750 u28 28) u108 108),Z635⟩,⟨(R u1 Z1677 1),(R Z5734 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2634 u52 52),Z6470,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3645,(R Z7049 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z827 1),(R Z5303 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5960,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2944 57),Z6653,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3833,Z7202,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4959,Z7405,(R Z162 u12 12)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5447,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2187 u98 98),(R Z6156 u108 108),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3322,(R Z6810 u98 98),Z3322,Z3322⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5074 u84 84) u90 90),(R Z7592 u28 28),(R Z462 u12 12)⟩,⟨(R Z1472 u30 30),(R (R Z5607 u63 63) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6344 u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3506,Z6920,Z3506,Z3506⟩⟩,⟨⟨Z679,(R Z5198 u90 90),(R Z7778 u108 108),Z679⟩,⟨Z1730,Z5768,Z1730,Z1730⟩,⟨Z2700,(R Z6548 u28 28),Z2700,Z2700⟩,⟨Z3707,Z7094,Z3707,Z3707⟩⟩,⟨⟨Z878,(R Z5327 u90 90),Z878,Z878⟩,⟨(R Z1950 u46 46),Z5994,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2960 121),(R (R Z6694 u52 52) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3875,(R Z7251 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z271,Z4983,Z7460,Z271⟩,⟨(R u57 Z1244 57),(R (R Z5472 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2259,Z6208,Z2259,Z2259⟩,⟨Z3359,Z6850,Z3359,Z3359⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5100 u84 84),(R Z7619 u108 108),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z1547 u90 90),(R (R Z5637 u63 63) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2507,(R Z6394 u52 52),Z2507,Z2507⟩,⟨Z3566,(R Z6969 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5234 u63 63) u127 127),(R Z7803 u98 98),(R u7 Z714 7)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5822 u63 63) u127 127),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6579,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3750,(R Z7141 u108 108),Z3750,Z3750⟩⟩,⟨⟨(R Z940 u23 23),(R Z5355 u90 90),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u7 Z1990 7),(R Z6022 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z6726,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4327,Z7278,Z4327,Z4327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4511 u63 63) u127 127),(R Z7287 u108 108),(R u1 Z5 1)⟩,⟨(R u87 Z961 87),(R Z5365 u90 90),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u7 Z1997 7),Z6030,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z6732,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z293,Z4989,(R Z7470 u108 108),Z293⟩,⟨(R u121 Z1277 121),(R Z5490 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z6224,Z2295,Z2295⟩,⟨Z3378,(R Z6857 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z575 76),(R Z5109 u84 84),(R Z7625 u52 52),(R u76 Z575 76)⟩,⟨(R (R Z1577 u23 23) u63 63),(R (R Z5646 u63 63) u127 127),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R u57 Z2522 57),(R Z6410 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,(R Z6995 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5246 u63 63) u127 127),(R (R (R Z7813 u52 52) u98 98) u108 108),(R u7 Z723 7)⟩,⟨Z1823,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1823,Z1823⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6594 u52 52),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3757,(R (R Z7150 u52 52) u98 98),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4907 u84 84),(R Z7328 u108 108),(R u65 Z31 65)⟩,⟨Z1054,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1054,Z1054⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6076,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6763,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z5029,(R Z7526 u28 28),(R u24 (R u7 Z340 7) 24)⟩,⟨Z1361,Z5519,Z1361,Z1361⟩,⟨Z2346,Z6276,Z2346,Z2346⟩,⟨Z3427,Z6877,Z3427,Z3427⟩⟩,⟨⟨Z605,(R Z5138 u84 84),(R Z7682 u108 108),Z605⟩,⟨(R Z1654 u88 88),(R (R Z5701 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2599,Z6440,Z2599,Z2599⟩,⟨Z3616,(R (R Z7032 u52 52) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u76 Z797 76),Z5275,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1873,(R (R Z5868 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u56 (R u24 Z2882 24) 56),(R Z6626 u98 98),(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩,⟨Z3801,Z7179,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4936 u63 63) u127 127),Z7377,(R u65 Z63 65)⟩,⟨Z1119,Z5425,Z1119,Z1119⟩,⟨Z2136,Z6112,Z2136,Z2136⟩,⟨(R u126 Z3208 126),Z6788,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5058 u84 84),(R Z7559 u52 52),(R u65 Z430 65)⟩,⟨Z1393,Z5570,Z1393,Z1393⟩,⟨(R Z2425 u63 63),Z6325,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3472,(R Z6897 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R Z650 u69 69),(R Z5172 u84 84),(R Z7758 u28 28),(R Z650 u69 69)⟩,⟨(R u65 Z1704 65),(R (R Z5742 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,Z6484,Z2647,Z2647⟩,⟨Z3663,Z7063,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R Z5314 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,Z5966,Z1925,Z1925⟩,⟨(R u121 Z2949 121),(R Z6666 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3858,Z7215,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4965 u63 63) u127 127),Z7418,(R u76 Z182 76)⟩,⟨(R u24 Z1194 24),Z5456,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u107 Z2233 107),Z6172,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3331,Z6824,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5080 u84 84) u90 90),Z7599,(R u76 Z477 76)⟩,⟨Z1490,Z5615,Z1490,Z1490⟩,⟨Z2488,Z6356,Z2488,Z2488⟩,⟨Z3522,(R Z6938 u98 98),Z3522,Z3522⟩⟩,⟨⟨Z692,Z5211,(R Z7787 u108 108),Z692⟩,⟨Z1738,(R Z5775 u117 117),Z1738,Z1738⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6556 u28 28) u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3715,(R Z7105 u52 52),Z3715,Z3715⟩⟩,⟨⟨Z887,(R Z5341 u90 90),Z887,Z887⟩,⟨Z1966,Z6004,Z1966,Z1966⟩,⟨Z2965,(R Z6710 u52 52),Z2965,Z2965⟩,⟨Z3881,Z7258,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4669 u63 63) u127 127),Z7301,(R u1 Z10 1)⟩,⟨(R u24 Z976 24),(R Z5371 u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u56 Z2036 56),Z6037,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6743,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4995,Z7478,(R (R Z297 u69 69) u72 72)⟩,⟨Z1296,(R (R Z5498 u63 63) u127 127),Z1296,Z1296⟩,⟨(R Z2316 u46 46),Z6236,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3385,(R (R Z6861 u52 52) u98 98),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z7629 u108 108),(R u76 Z583 76)⟩,⟨(R u87 Z1581 87),Z5653,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u121 Z2541 121),Z6416,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,Z7004,Z3591,Z3591⟩⟩,⟨⟨Z762,(R Z5254 u117 117),(R (R Z7828 u52 52) u108 108),Z762⟩,⟨Z1831,Z5841,Z1831,Z1831⟩,⟨(R u62 Z2792 62),(R Z6604 u98 98),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3763,(R Z7161 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,(R Z4913 u84 84),Z7338,Z35⟩,⟨(R u24 Z1079 24),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u57 Z2093 57),Z6082,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3195 126),Z6770,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z5037,Z7534,(R u24 (R u7 Z344 7) 24)⟩,⟨Z1368,Z5534,Z1368,Z1368⟩,⟨(R u126 Z2382 126),(R Z6288 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,Z6884,Z3443,Z3443⟩⟩,⟨⟨Z620,(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z7736 u28 28),Z620⟩,⟨(R Z1658 u88 88),Z5712,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R Z2611 u98 98),Z6448,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3632,Z7038,Z3632,Z3632⟩⟩,⟨⟨Z811,Z5292,Z811,Z811⟩,⟨Z1888,Z5926,Z1888,Z1888⟩,⟨(R u57 Z2935 57),Z6636,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3808,Z7187,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4945 u90 90),Z7387,(R u65 Z69 65)⟩,⟨(R Z1125 u88 88),Z5431,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2157 u46 46),(R Z6130 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3303 126),(R Z6796 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z446,(R Z5066 u84 84),Z7572,Z446⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5580 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6332,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3489,Z6904,Z3489,Z3489⟩⟩,⟨⟨Z654,(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z7762 u28 28),Z654⟩,⟨Z1715,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1715,Z1715⟩,⟨Z2659,(R Z6536 u28 28),Z2659,Z2659⟩,⟨Z3675,Z7073,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z856 65),(R Z5319 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1934,Z5974,Z1934,Z1934⟩,⟨(R u121 Z2953 121),(R Z6676 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3862,(R Z7223 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4969,(R Z7447 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 (R u24 Z1198 24) 56),(R (R Z5463 u63 63) u127 127),(R u56 (R u24 Z1198 24) 56),(R u56 (R u24 Z1198 24) 56)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6180,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3339,(R Z6841 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z493,(R Z5088 u84 84),Z7604,Z493⟩,⟨Z1498,(R Z5628 u117 117),Z1498,Z1498⟩,⟨Z2500,(R Z6370 u98 98),Z2500,Z2500⟩,⟨Z3545,Z6953,Z3545,Z3545⟩⟩,⟨⟨Z701,Z5220,(R (R Z7792 u52 52) u108 108),Z701⟩,⟨Z1788,(R (R Z5782 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2731,(R Z6566 u28 28),Z2731,Z2731⟩,⟨Z3729,(R Z7116 u52 52),Z3729,Z3729⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5346 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1974,Z6008,Z1974,Z1974⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6715,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z4093,Z7262,Z4093,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4691 u63 63) u127 127),Z7314,(R u1 Z14 1)⟩,⟨Z1028,(R Z5377 u90 90),Z1028,Z1028⟩,⟨(R u56 Z2044 56),Z6046,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3115,Z6748,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z308 7),Z5010,(R Z7491 u28 28),(R u7 Z308 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5509,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2323,(R Z6254 u28 28),Z2323,Z2323⟩,⟨Z3412,(R Z6867 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z593 76),(R Z5121 u84 84),(R Z7656 u108 108),(R u76 Z593 76)⟩,⟨Z1606,Z5670,Z1606,Z1606⟩,⟨(R Z2556 u117 117),Z6424,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3606,(R Z7010 u98 98),Z3606,Z3606⟩⟩,⟨⟨Z778,Z5261,(R Z7837 u108 108),Z778⟩,⟨Z1851,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1851,Z1851⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6611 u98 98),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3778,(R Z7165 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4917 u84 84) u117 117),(R (R Z7358 u28 28) u108 108),(R u1 Z39 1)⟩,⟨(R u24 Z1089 24),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u121 Z2115 121),(R Z6094 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3200 126),(R Z6775 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z398 1),Z5045,(R Z7540 u98 98),(R u1 Z398 1)⟩,⟨Z1375,(R Z5547 u117 117),Z1375,Z1375⟩,⟨(R u126 Z2390 126),Z6300,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3451,Z6888,Z3451,Z3451⟩⟩,⟨⟨Z625,(R (R Z5153 u84 84) u117 117),(R (R (R Z7744 u28 28) u98 98) u108 108),Z625⟩,⟨(R u1 Z1668 1),Z5727,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2630,Z6466,Z2630,Z2630⟩,⟨Z3641,(R Z7045 u98 98),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z821 1),(R Z5299 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1897,Z5954,Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z6646 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3828,(R Z7198 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4954,(R (R Z7393 u52 52) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5442 u63 63) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6148,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3318,(R Z6804 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z459,(R Z5071 u84 84),(R (R Z7589 u28 28) u98 98),Z459⟩,⟨Z1464,(R (R Z5597 u63 63) u127 127),Z1464,Z1464⟩,⟨Z2463,Z6338,Z2463,Z2463⟩,⟨Z3501,(R Z6913 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5193 u90 90),(R (R Z7772 u98 98) u108 108),(R (R Z676 u30 30) u46 46)⟩,⟨Z1724,Z5763,Z1724,Z1724⟩,⟨Z2665,(R Z6545 u28 28),Z2665,Z2665⟩,⟨Z3691,Z7089,Z3691,Z3691⟩⟩,⟨⟨Z873,(R (R Z5323 u90 90) u117 117),Z873,Z873⟩,⟨(R Z1945 u46 46),Z5984,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2957 121),Z6686,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3868,Z7233,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z268,Z4977,Z7456,Z268⟩,⟨Z1235,Z5468,Z1235,Z1235⟩,⟨Z2253,(R Z6196 u28 28),Z2253,Z2253⟩,⟨Z3353,(R (R Z6846 u28 28) u52 52),Z3353,Z3353⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5094 u84 84),(R Z7611 u98 98),(R (R Z518 u12 12) u43 43)⟩,⟨(R u126 Z1541 126),Z5633,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2504,Z6379,Z2504,Z2504⟩,⟨Z3550,Z6965,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),Z5224,(R Z7798 u98 98),(R u7 Z707 7)⟩,⟨(R u107 Z1793 107),Z5818,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2741,Z6576,Z2741,Z2741⟩,⟨Z3737,(R (R Z7133 u28 28) u108 108),Z3737,Z3737⟩⟩,⟨⟨Z917,(R (R (R Z5351 u63 63) u90 90) u127 127),Z917,Z917⟩,⟨(R u7 Z1984 7),(R Z6014 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z6722,Z3018,Z3018⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7267 u98 98),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4731 u63 63) u127 127),Z7320,(R u1 Z18 1)⟩,⟨(R Z1046 u23 23),(R Z5391 u90 90),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6056,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3124,Z6752,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z336 7),Z5016,(R Z7504 u98 98),(R u7 Z336 7)⟩,⟨Z1355,Z5514,Z1355,Z1355⟩,⟨Z2336,Z6268,Z2336,Z2336⟩,⟨Z3420,Z6873,Z3420,Z3420⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5127 u84 84),(R Z7676 u52 52),(R (R u76 Z597 76) u108 108)⟩,⟨Z1638,Z5691,Z1638,Z1638⟩,⟨(R Z2582 u52 52),Z6431,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3611,(R Z7023 u108 108),Z3611,Z3611⟩⟩,⟨⟨Z782,(R (R Z5267 u63 63) u127 127),(R Z7845 u108 108),Z782⟩,⟨(R Z1867 u98 98),(R Z5858 u117 117),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u56 Z2831 56),(R Z6618 u98 98),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3784,(R Z7169 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4923,(R Z7368 u52 52),(R u1 Z43 1)⟩,⟨Z1108,Z5418,Z1108,Z1108⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6102,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3204 126),(R Z6783 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5050 u63 63) u127 127),Z7552,(R u65 Z421 65)⟩,⟨Z1389,(R Z5562 u117 117),Z1389,Z1389⟩,⟨Z2401,Z6316,Z2401,Z2401⟩,⟨Z3458,(R Z6893 u98 98),Z3458,Z3458⟩⟩,⟨⟨Z644,(R Z5166 u84 84),(R Z7754 u28 28),Z644⟩,⟨(R u65 Z1698 65),Z5736,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),Z6471,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3647,(R Z7051 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z833,(R (R Z5306 u63 63) u127 127),Z833,Z833⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5961,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2945 57),Z6655,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3835,Z7209,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4960,Z7406,(R Z163 u12 12)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5450 u117 117),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R Z2188 u98 98) u108 108),Z6160,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3323,Z6812,Z3323,Z3323⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5075 u84 84) u90 90),(R (R Z7593 u28 28) u108 108),(R Z464 u12 12)⟩,⟨Z1474,Z5610,Z1474,Z1474⟩,⟨(R (R Z2478 u46 46) u64 64),Z6348,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3512,Z6926,Z3512,Z3512⟩⟩,⟨⟨Z680,(R Z5201 u90 90),Z7782,Z680⟩,⟨Z1734,Z5769,Z1734,Z1734⟩,⟨Z2706,(R Z6550 u28 28),Z2706,Z2706⟩,⟨Z3708,(R Z7097 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z879,(R Z5332 u90 90),Z879,Z879⟩,⟨Z1952,Z5996,Z1952,Z1952⟩,⟨(R u121 Z2961 121),(R Z6698 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3876,(R Z7252 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z272,Z4984,(R Z7462 u98 98),Z272⟩,⟨(R u57 Z1245 57),Z5481,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6209,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3372,Z6851,Z3372,Z3372⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z7621 u52 52),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1553,Z5638,Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z6398,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z6976,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z716 7),Z5239,(R (R Z7806 u52 52) u98 98),(R u7 Z716 7)⟩,⟨Z1818,(R Z5824 u117 117),Z1818,Z1818⟩,⟨(R u62 Z2777 62),Z6580,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3752,Z7144,Z3752,Z3752⟩⟩,⟨⟨(R Z942 u23 23),(R Z5356 u90 90),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u7 Z1992 7),(R Z6024 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R Z6727 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4365 u63 63) u127 127),(R Z7279 u108 108),(R (R Z4365 u63 63) u127 127),(R (R Z4365 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4551 u63 63) u127 127),(R (R Z7288 u52 52) u108 108),(R u1 Z6 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5366 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2030,Z6031,Z2030,Z2030⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6733,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4990 u63 63) u127 127),Z7474,(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1279 121),Z5492,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2308,(R Z6226 u52 52),Z2308,Z2308⟩,⟨Z3380,(R Z6858 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z577 76),(R Z5110 u84 84),Z7626,(R u76 Z577 76)⟩,⟨(R (R Z1578 u23 23) u63 63),(R Z5648 u117 117),(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨(R u57 Z2524 57),(R Z6411 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3575,(R Z6996 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z725 7),Z5248,(R (R Z7814 u98 98) u108 108),(R u7 Z725 7)⟩,⟨Z1825,(R (R Z5837 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6596 u52 52),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3759,Z7153,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4908 u84 84),Z7331,(R u65 Z32 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5397 u90 90),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2083,Z6077,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6765,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5032 u117 117),(R (R Z7527 u28 28) u108 108),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),(R (R Z5520 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2347,(R Z6280 u108 108),Z2347,Z2347⟩,⟨Z3428,(R Z6878 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z606,(R Z5141 u84 84),(R (R Z7683 u52 52) u108 108),Z606⟩,⟨Z1655,(R Z5703 u117 117),Z1655,Z1655⟩,⟨(R Z2607 u98 98),(R Z6442 u52 52),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3618,(R Z7033 u108 108),Z3618,Z3618⟩⟩,⟨⟨Z800,(R (R Z5276 u63 63) u127 127),Z800,Z800⟩,⟨Z1874,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1874,Z1874⟩,⟨(R u56 (R u24 Z2888 24) 56),(R Z6628 u98 98),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,⟨Z3803,Z7182,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4937 u90 90),Z7383,(R u65 Z64 65)⟩,⟨Z1121,(R Z5427 u117 117),Z1121,Z1121⟩,⟨Z2138,Z6118,Z2138,Z2138⟩,⟨(R u126 Z3209 126),(R Z6789 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5060 u84 84),(R Z7561 u108 108),(R u65 Z431 65)⟩,⟨(R u76 Z1426 76),(R (R Z5571 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6327,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3473,Z6898,Z3473,Z3473⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z7759 u28 28) u108 108),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1706 u98 98),(R Z5743 u117 117),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2649,(R Z6486 u52 52),Z2649,Z2649⟩,⟨Z3665,(R Z7064 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z851 65),(R Z5315 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,Z5968,Z1928,Z1928⟩,⟨(R u121 Z2950 121),Z6672,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3859,(R Z7217 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4966,(R Z7421 u52 52),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u56 (R u24 Z1195 24) 56),Z5457,(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨(R u107 Z2235 107),Z6174,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3333,(R Z6825 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5081 u84 84) u90 90),Z7600,(R u76 Z479 76)⟩,⟨Z1495,(R (R Z5616 u63 63) u127 127),Z1495,Z1495⟩,⟨Z2489,(R Z6362 u28 28),Z2489,Z2489⟩,⟨Z3524,Z6940,Z3524,Z3524⟩⟩,⟨⟨Z693,Z5212,Z7788,Z693⟩,⟨Z1765,Z5777,Z1765,Z1765⟩,⟨Z2722,(R Z6560 u28 28),Z2722,Z2722⟩,⟨Z3725,Z7112,Z3725,Z3725⟩⟩,⟨⟨Z897,(R Z5342 u90 90),Z897,Z897⟩,⟨(R Z1971 u98 98),Z6005,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6712 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4049 u84 84),Z7259,(R Z4049 u84 84),(R Z4049 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4671 u63 63) u127 127),(R Z7303 u108 108),(R u1 Z11 1)⟩,⟨(R u24 Z982 24),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u56 Z2038 56),Z6039,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6744 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z5001 u63 63) u127 127),(R Z7481 u52 52),(R Z298 u69 69)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5502 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2318 u46 46),Z6240,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3386,(R Z6862 u98 98),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z584 76),(R Z5117 u84 84),(R Z7646 u28 28),(R u76 Z584 76)⟩,⟨(R u87 Z1584 87),Z5661,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u121 Z2542 121),(R Z6418 u98 98),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,(R Z7005 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z768,Z5256,(R Z7829 u108 108),Z768⟩,⟨Z1833,(R (R Z5842 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u126 Z2815 126),(R Z6606 u98 98),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3764,Z7162,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4914 u84 84),(R Z7339 u108 108),(R u1 Z36 1)⟩,⟨(R u24 Z1080 24),(R (R Z5404 u90 90) u117 117),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u57 Z2100 57),Z6084,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3197 126),(R Z6771 u98 98),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z387,(R Z5038 u117 117),(R Z7535 u108 108),Z387⟩,⟨Z1369,(R Z5538 u117 117),Z1369,Z1369⟩,⟨(R u126 Z2384 126),Z6292,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,Z6885,Z3445,Z3445⟩⟩,⟨⟨Z621,(R Z5149 u84 84),(R (R Z7737 u28 28) u108 108),Z621⟩,⟨Z1659,(R Z5713 u117 117),Z1659,Z1659⟩,⟨(R Z2612 u98 98),(R Z6456 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3633,Z7040,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z814 1),(R Z5294 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z5930,Z1893,Z1893⟩,⟨(R u57 Z2938 57),(R Z6638 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3823,Z7193,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4948 u90 90) u117 117),(R Z7388 u108 108),(R Z87 u98 98)⟩,⟨(R Z1126 u88 88),Z5432,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2159 u46 46),(R Z6132 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3306 126),Z6800,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z450,(R Z5067 u84 84),Z7573,Z450⟩,⟨Z1447,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1447,Z1447⟩,⟨Z2454,(R Z6333 u108 108),Z2454,Z2454⟩,⟨Z3491,Z6905,Z3491,Z3491⟩⟩,⟨⟨Z657,(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R Z7763 u28 28) u108 108),Z657⟩,⟨Z1717,(R (R Z5752 u63 63) u127 127),Z1717,Z1717⟩,⟨Z2660,(R (R Z6538 u28 28) u98 98),Z2660,Z2660⟩,⟨Z3677,Z7076,Z3677,Z3677⟩⟩,⟨⟨Z859,(R Z5320 u90 90),Z859,Z859⟩,⟨Z1936,Z5976,Z1936,Z1936⟩,⟨(R u121 Z2954 121),Z6678,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3863,Z7226,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4971,(R Z7448 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u24 Z1199 24),Z5465,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6182,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3341,(R Z6842 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z514 u12 12),(R Z5089 u84 84),(R Z7606 u98 98),(R Z514 u12 12)⟩,⟨(R u126 Z1530 126),Z5630,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2501 u108 108),Z6374,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3546,(R Z6955 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z702,(R (R Z5221 u63 63) u127 127),(R Z7793 u108 108),Z702⟩,⟨(R Z1789 u43 43),(R Z5784 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2732,(R Z6568 u28 28),Z2732,Z2732⟩,⟨Z3732,Z7117,Z3732,Z3732⟩⟩,⟨⟨(R Z913 u84 84),(R Z5347 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1975 u98 98),Z6010,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6716,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4095,(R Z7263 u52 52),Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4707 u63 63) u127 127),Z7315,(R u1 Z15 1)⟩,⟨Z1030,(R Z5380 u90 90),Z1030,Z1030⟩,⟨(R u56 Z2047 56),Z6048,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3118 u108 108),Z6749,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5011 u63 63) u127 127),Z7495,(R u7 Z315 7)⟩,⟨Z1341,Z5510,Z1341,Z1341⟩,⟨Z2325,(R Z6256 u28 28),Z2325,Z2325⟩,⟨Z3413,Z6869,Z3413,Z3413⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5122 u84 84),(R Z7661 u98 98),(R (R u76 Z594 76) u108 108)⟩,⟨(R u24 Z1614 24),(R (R Z5671 u63 63) u127 127),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2560,Z6426,Z2560,Z2560⟩,⟨Z3608,(R (R Z7014 u52 52) u98 98),Z3608,Z3608⟩⟩,⟨⟨(R Z779 u12 12),Z5262,(R (R Z7838 u52 52) u108 108),(R Z779 u12 12)⟩,⟨Z1854,(R (R Z5852 u63 63) u127 127),Z1854,Z1854⟩,⟨Z2825,(R Z6612 u98 98),Z2825,Z2825⟩,⟨Z3780,Z7166,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4919 u84 84),Z7364,(R u1 Z40 1)⟩,⟨(R u24 Z1092 24),(R (R Z5413 u90 90) u117 117),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u121 Z2117 121),Z6098,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3201 126),(R Z6777 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5046 u63 63) u127 127),(R Z7541 u98 98),(R u1 Z405 1)⟩,⟨Z1376,Z5549,Z1376,Z1376⟩,⟨(R u126 Z2391 126),Z6304,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3452,Z6889,Z3452,Z3452⟩⟩,⟨⟨Z631,(R Z5155 u84 84),(R Z7748 u28 28),Z631⟩,⟨(R u1 Z1672 1),(R Z5728 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2631,Z6468,Z2631,Z2631⟩,⟨Z3642,Z7047,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z823 1),Z5301,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z5956,Z1902,Z1902⟩,⟨(R u57 Z2942 57),Z6650,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3829,(R Z7200 u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4955,(R Z7394 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5444,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z2185 u108 108),Z6150,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3319,Z6805,Z3319,Z3319⟩⟩,⟨⟨Z460,(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z7590 u28 28),Z460⟩,⟨(R Z1469 u30 30),Z5601,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2472,Z6340,Z2472,Z2472⟩,⟨Z3503,Z6916,Z3503,Z3503⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5195 u90 90),(R (R Z7774 u52 52) u98 98),(R (R Z677 u30 30) u46 46)⟩,⟨Z1726,(R Z5764 u117 117),Z1726,Z1726⟩,⟨Z2694,(R Z6546 u28 28),Z2694,Z2694⟩,⟨Z3692,Z7090,Z3692,Z3692⟩⟩,⟨⟨Z875,(R Z5325 u90 90),Z875,Z875⟩,⟨(R Z1948 u46 46),(R Z5990 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2958 121),Z6688,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3873,(R Z7234 u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4978 u63 63) u127 127),(R Z7457 u108 108),Z269⟩,⟨(R u57 Z1239 57),(R Z5469 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z6198,Z2254,Z2254⟩,⟨Z3355,(R Z6847 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z519 u43 43),(R Z5095 u84 84),Z7612,(R Z519 u43 43)⟩,⟨(R u126 Z1542 126),(R Z5634 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2505 u108 108),Z6382,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3563,Z6966,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z710 7),Z5227,(R (R Z7799 u98 98) u108 108),(R u7 Z710 7)⟩,⟨(R u107 Z1799 107),(R Z5819 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2744,Z6577,Z2744,Z2744⟩,⟨Z3738,Z7139,Z3738,Z3738⟩⟩,⟨⟨Z926,(R Z5352 u90 90),Z926,Z926⟩,⟨(R u7 Z1986 7),(R Z6016 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),(R Z6723 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R (R Z4309 u63 63) u90 90) u127 127),(R (R Z7270 u52 52) u98 98),(R (R (R Z4309 u63 63) u90 90) u127 127),(R (R (R Z4309 u63 63) u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4904 u84 84),(R Z7322 u28 28),(R u65 Z21 65)⟩,⟨(R Z1047 u23 23),(R Z5392 u90 90),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6062 u28 28),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6758,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z5017 u117 117),Z7506,(R u24 (R u7 Z337 7) 24)⟩,⟨Z1358,Z5515,Z1358,Z1358⟩,⟨Z2342,Z6269,Z2342,Z2342⟩,⟨Z3422,(R Z6874 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z5128 u84 84),Z7677,(R (R u76 Z598 76) u108 108)⟩,⟨Z1639,(R (R Z5692 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2585,Z6432,Z2585,Z2585⟩,⟨Z3613,(R Z7025 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R Z783 u12 12),Z5270,(R Z7848 u52 52),(R Z783 u12 12)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2837,(R Z6620 u98 98),Z2837,Z2837⟩,⟨Z3786,(R Z7172 u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4924,(R Z7371 u98 98),(R u1 Z44 1)⟩,⟨Z1109,Z5419,Z1109,Z1109⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6103,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3205 126),Z6784,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5052 u117 117),(R Z7553 u108 108),(R u65 Z422 65)⟩,⟨Z1390,Z5564,Z1390,Z1390⟩,⟨Z2403,(R Z6318 u98 98),Z2403,Z2403⟩,⟨Z3469,Z6894,Z3469,Z3469⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5168 u84 84) u117 117),(R (R Z7755 u28 28) u108 108),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1700 65),(R (R Z5737 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,Z6472,Z2642,Z2642⟩,⟨Z3649,Z7052,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z840 65),(R Z5308 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5962,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z2946 57),Z6656,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3837,Z7210,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z164,Z4961,(R Z7407 u108 108),Z164⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5452,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u107 Z2226 107),(R Z6162 u52 52),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3325,Z6813,Z3325,Z3325⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z5076 u84 84) u90 90),(R Z7594 u28 28),(R Z466 u12 12)⟩,⟨Z1484,Z5611,Z1484,Z1484⟩,⟨(R (R Z2480 u46 46) u64 64),Z6350,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3517,(R Z6928 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z683,(R (R Z5204 u90 90) u117 117),(R Z7783 u108 108),Z683⟩,⟨Z1735,(R Z5770 u117 117),Z1735,Z1735⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6552 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3710,Z7098,Z3710,Z3710⟩⟩,⟨⟨Z882,(R Z5333 u90 90),Z882,Z882⟩,⟨Z1953,(R Z5998 u98 98),Z1953,Z1953⟩,⟨(R u121 Z2962 121),(R Z6700 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3877,(R (R Z7253 u28 28) u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z290,Z4985,(R (R Z7464 u98 98) u108 108),Z290⟩,⟨(R u57 Z1248 57),(R (R Z5487 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6212,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3373,(R Z6852 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u107 Z535 107),(R Z5102 u84 84),Z7622,(R u107 Z535 107)⟩,⟨Z1554,(R Z5639 u117 117),Z1554,Z1554⟩,⟨(R u57 Z2512 57),Z6400,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,(R Z6978 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z719 7),Z5241,(R (R Z7808 u98 98) u108 108),(R u7 Z719 7)⟩,⟨Z1819,(R (R Z5827 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u62 Z2780 62),Z6584,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3753,(R Z7146 u98 98),Z3753,Z3753⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z5359 u90 90) u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1993 7),Z6026,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6729 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨Z4369,(R Z7281 u52 52),Z4369,Z4369⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4587 u63 63) u127 127),(R Z7292 u52 52),(R u1 Z7 1)⟩,⟨(R u24 Z971 24),(R Z5367 u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2032,Z6032,Z2032,Z2032⟩,⟨Z3071,(R Z6740 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4992,(R Z7475 u108 108),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1280 121),(R (R Z5493 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,Z6229,Z2310,Z2310⟩,⟨Z3382,(R (R Z6859 u98 98) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5111 u84 84) u117 117),(R Z7627 u108 108),(R u76 Z578 76)⟩,⟨(R (R Z1579 u23 23) u63 63),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R u57 Z2525 57),(R Z6412 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3579,(R (R Z6997 u28 28) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z758,Z5250,(R Z7821 u52 52),Z758⟩,⟨Z1827,Z5838,Z1827,Z1827⟩,⟨(R u62 Z2789 62),Z6600,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3760,Z7158,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4909 u84 84),(R Z7335 u98 98),(R u65 Z33 65)⟩,⟨Z1076,(R Z5398 u90 90),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6079,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3181 62),Z6766,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z5034,(R (R Z7529 u28 28) u52 52),(R u24 (R u7 Z342 7) 24)⟩,⟨(R Z1364 u28 28),Z5521,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),Z6284,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3430,(R (R Z6879 u52 52) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z609,(R Z5142 u84 84),(R Z7684 u108 108),Z609⟩,⟨(R Z1656 u88 88),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2608,(R Z6444 u52 52),Z2608,Z2608⟩,⟨Z3619,(R Z7036 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u76 Z803 76),(R Z5288 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1879,Z5886,Z1879,Z1879⟩,⟨(R u56 (R u24 Z2894 24) 56),Z6632,(R u56 (R u24 Z2894 24) 56),(R u56 (R u24 Z2894 24) 56)⟩,⟨Z3805,(R Z7184 u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4939 u90 90),(R Z7384 u108 108),(R u65 Z66 65)⟩,⟨(R Z1123 u88 88),Z5429,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2140,Z6120,Z2140,Z2140⟩,⟨(R u126 Z3210 126),(R Z6791 u52 52),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z436,(R Z5061 u84 84),(R (R Z7562 u52 52) u108 108),Z436⟩,⟨(R u76 Z1430 76),(R Z5573 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6328,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3475,(R Z6899 u52 52),Z3475,Z3475⟩⟩,⟨⟨Z652,(R (R Z5179 u84 84) u117 117),(R Z7760 u28 28),Z652⟩,⟨Z1713,(R (R Z5746 u63 63) u127 127),Z1713,Z1713⟩,⟨Z2655,(R Z6488 u52 52),Z2655,Z2655⟩,⟨Z3668,(R Z7066 u52 52),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z853 65),(R Z5316 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1930,Z5970,Z1930,Z1930⟩,⟨(R u121 Z2951 121),(R Z6674 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3860,Z7221,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4967,Z7428,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u24 Z1196 24),Z5458,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6176,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3335,Z6828,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5086 u84 84) u90 90),(R Z7601 u108 108),(R u76 Z481 76)⟩,⟨Z1496,Z5625,Z1496,Z1496⟩,⟨Z2490,(R Z6364 u28 28),Z2490,Z2490⟩,⟨Z3525,(R Z6942 u108 108),Z3525,Z3525⟩⟩,⟨⟨Z695,Z5216,(R Z7789 u52 52),Z695⟩,⟨Z1768,(R (R Z5778 u63 63) u127 127),Z1768,Z1768⟩,⟨Z2723,(R (R Z6562 u28 28) u52 52),Z2723,Z2723⟩,⟨Z3726,Z7113,Z3726,Z3726⟩⟩,⟨⟨Z909,(R Z5344 u90 90),Z909,Z909⟩,⟨(R Z1972 u98 98),Z6006,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6713,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4051 u84 84),Z7260,(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4677 u117 117),Z7307,(R u1 Z12 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5375 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2041,Z6040,Z2041,Z2041⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6746 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z5006,(R (R Z7484 u52 52) u108 108),(R u7 Z304 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2319 u46 46),Z6244,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3388,Z6864,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z586 76),(R Z5119 u84 84),(R Z7647 u28 28),(R u76 Z586 76)⟩,⟨(R u87 Z1590 87),(R (R Z5662 u63 63) u127 127),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u121 Z2547 121),(R Z6420 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,(R Z7007 u52 52),Z3595,Z3595⟩⟩,⟨⟨Z773,(R (R Z5257 u63 63) u127 127),Z7834,Z773⟩,⟨Z1836,(R Z5843 u117 117),Z1836,Z1836⟩,⟨(R u126 Z2816 126),(R Z6608 u98 98),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3775,(R Z7163 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4915 u84 84),(R Z7356 u28 28),(R u1 Z37 1)⟩,⟨Z1082,(R Z5406 u90 90),Z1082,Z1082⟩,⟨(R u57 Z2102 57),(R Z6088 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3198 126),Z6773,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5041 u63 63) u127 127),Z7538,(R u1 Z389 1)⟩,⟨Z1372,(R (R Z5541 u63 63) u127 127),Z1372,Z1372⟩,⟨(R u126 Z2386 126),Z6294,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,Z6886,Z3446,Z3446⟩⟩,⟨⟨Z623,(R Z5150 u84 84),(R (R Z7742 u28 28) u98 98),Z623⟩,⟨(R u1 Z1663 1),Z5715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6460,Z2613,Z2613⟩,⟨Z3635,Z7041,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z817 1),Z5296,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z5942,Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z6640 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3826,Z7196,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4951 u63 63) u90 90) u127 127),Z7391,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1127,Z5433,Z1127,Z1127⟩,⟨(R Z2161 u46 46),Z6136,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6801,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z457,(R Z5068 u84 84),(R Z7574 u108 108),Z457⟩,⟨Z1459,(R (R Z5586 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2459,(R Z6334 u108 108),Z2459,Z2459⟩,⟨Z3498,Z6908,Z3498,Z3498⟩⟩,⟨⟨Z663,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R Z7770 u98 98),Z663⟩,⟨Z1720,Z5761,Z1720,Z1720⟩,⟨Z2661,(R Z6542 u28 28),Z2661,Z2661⟩,⟨Z3689,Z7077,Z3689,Z3689⟩⟩,⟨⟨Z864,(R Z5321 u90 90),Z864,Z864⟩,⟨Z1937,Z5978,Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z6680,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3864,(R Z7230 u98 98),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z247,Z4972,(R (R Z7449 u28 28) u108 108),Z247⟩,⟨(R u56 (R u24 Z1200 24) 56),Z5466,(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6184,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3351,(R Z6843 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5091 u84 84),(R Z7607 u98 98),(R (R Z515 u12 12) u43 43)⟩,⟨(R u126 Z1535 126),(R (R Z5631 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2502 u108 108),Z6376,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3547,(R Z6957 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z703,Z5222,Z7795,Z703⟩,⟨(R Z1790 u43 43),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2735,(R Z6572 u98 98),Z2735,Z2735⟩,⟨Z3733,(R Z7131 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5348 u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1976 u98 98),Z6011,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6718,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4107 u117 117),Z7264,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7316 u108 108),(R u1 Z16 1)⟩,⟨Z1032,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1032,Z1032⟩,⟨Z2052,Z6050,Z2052,Z2052⟩,⟨(R Z3120 u108 108),Z6750,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5014,Z7496,(R (R u7 Z317 7) u23 23)⟩,⟨Z1352,Z5511,Z1352,Z1352⟩,⟨Z2332,Z6260,Z2332,Z2332⟩,⟨Z3415,(R Z6870 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z5123 u84 84) u117 117),Z7673,(R (R u76 Z595 76) u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5680,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2579,Z6428,Z2579,Z2579⟩,⟨Z3609,Z7016,Z3609,Z3609⟩⟩,⟨⟨(R Z780 u12 12),(R Z5264 u117 117),(R Z7839 u108 108),(R Z780 u12 12)⟩,⟨Z1863,(R Z5853 u117 117),Z1863,Z1863⟩,⟨(R u56 Z2826 56),(R (R Z6614 u98 98) u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3782,(R Z7167 u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z7366 u108 108),(R u1 Z41 1)⟩,⟨(R Z1101 u30 30),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2119 121),Z6100,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),Z6778,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5047 u117 117),(R (R Z7544 u52 52) u98 98),(R u65 Z415 65)⟩,⟨Z1384,(R (R Z5550 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u126 Z2393 126),(R Z6310 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3454,(R Z6891 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z632,(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z7749 u28 28),Z632⟩,⟨(R u1 Z1674 1),(R (R Z5731 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,Z6469,Z2632,Z2632⟩,⟨Z3644,Z7048,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5302 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5958,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2943 57),Z6652,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3830,Z7201,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,Z4958,(R Z7403 u98 98),Z141⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5446,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6152,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3321,(R Z6808 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5073 u84 84) u90 90),(R Z7591 u28 28),(R Z461 u12 12)⟩,⟨(R Z1470 u30 30),Z5603,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6342 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3505,Z6919,Z3505,Z3505⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5197 u90 90),Z7776,(R (R Z678 u30 30) u46 46)⟩,⟨Z1729,(R (R Z5767 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2695,(R Z6547 u28 28),Z2695,Z2695⟩,⟨Z3696,(R Z7091 u108 108),Z3696,Z3696⟩⟩,⟨⟨Z877,(R (R (R Z5326 u63 63) u90 90) u127 127),Z877,Z877⟩,⟨(R Z1949 u46 46),(R Z5992 u28 28),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2959 121),(R Z6690 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3874,Z7237,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z270,Z4979,(R Z7459 u52 52),Z270⟩,⟨(R u57 Z1242 57),Z5471,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,Z6200,Z2256,Z2256⟩,⟨Z3357,(R Z6848 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5098 u84 84) u117 117),Z7618,(R u76 Z522 76)⟩,⟨(R u126 Z1546 126),Z5636,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2506 u108 108),(R Z6386 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3564,(R Z6967 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z713 7),(R Z5231 u117 117),(R (R Z7801 u52 52) u98 98),(R u7 Z713 7)⟩,⟨(R u107 Z1805 107),Z5821,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2772,Z6578,Z2772,Z2772⟩,⟨Z3739,Z7140,Z3739,Z3739⟩⟩,⟨⟨(R Z938 u23 23),(R Z5353 u90 90),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u7 Z1987 7),Z6020,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z6725,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4325,(R Z7271 u98 98),Z4325,Z4325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4905 u84 84) u90 90),Z7326,(R u65 Z22 65)⟩,⟨(R Z1049 u23 23),(R (R Z5393 u90 90) u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6068,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6759,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z5019,(R Z7510 u52 52),(R u7 Z338 7)⟩,⟨Z1359,Z5516,Z1359,Z1359⟩,⟨Z2344,Z6271,Z2344,Z2344⟩,⟨Z3424,Z6875,Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z5132 u84 84),(R Z7678 u108 108),Z599⟩,⟨Z1642,Z5696,Z1642,Z1642⟩,⟨(R Z2586 u52 52),(R Z6434 u108 108),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3614,(R Z7027 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R Z784 u12 12),Z5271,(R Z7850 u108 108),(R Z784 u12 12)⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z5862 u63 63) u127 127),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R Z6622 u52 52) u98 98),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3787,Z7173,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4925,(R Z7372 u98 98),(R u1 Z45 1)⟩,⟨Z1110,Z5423,Z1110,Z1110⟩,⟨(R u121 Z2126 121),Z6104,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R Z6785 u98 98),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z7557 u108 108),(R u65 Z424 65)⟩,⟨Z1391,(R (R Z5565 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2405,(R Z6320 u98 98),Z2405,Z2405⟩,⟨Z3470,Z6895,Z3470,Z3470⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5170 u84 84),(R Z7756 u28 28),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1701 65),(R Z5739 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,Z6476,Z2645,Z2645⟩,⟨Z3651,Z7056,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5963,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2947 57),(R Z6660 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3841,(R Z7211 u108 108),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4962 u117 117),(R Z7413 u28 28),(R Z165 u12 12)⟩,⟨(R (R u87 Z1177 87) u88 88),(R (R Z5453 u63 63) u127 127),(R (R u87 Z1177 87) u88 88),(R (R u87 Z1177 87) u88 88)⟩,⟨(R u107 Z2230 107),(R Z6164 u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3326,(R Z6816 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5077 u84 84) u90 90),(R (R Z7595 u28 28) u52 52),(R u76 Z467 76)⟩,⟨Z1485,Z5612,Z1485,Z1485⟩,⟨Z2482,Z6352,Z2482,Z2482⟩,⟨Z3519,Z6931,Z3519,Z3519⟩⟩,⟨⟨Z685,(R Z5206 u90 90),(R Z7785 u52 52),Z685⟩,⟨Z1736,Z5772,Z1736,Z1736⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6554 u28 28) u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3712,Z7101,Z3712,Z3712⟩⟩,⟨⟨Z884,(R (R (R Z5339 u63 63) u90 90) u127 127),Z884,Z884⟩,⟨Z1954,(R Z6000 u98 98),Z1954,Z1954⟩,⟨(R u121 Z2963 121),(R Z6702 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3878,(R Z7256 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z291,Z4986,(R (R Z7466 u52 52) u98 98),Z291⟩,⟨(R u121 Z1274 121),Z5488,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6216,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3375,(R Z6854 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z573 76),(R Z5105 u84 84),(R Z7623 u108 108),(R u76 Z573 76)⟩,⟨Z1556,(R (R Z5642 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u57 Z2518 57),Z6404,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,(R Z6980 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z720 7),(R Z5243 u117 117),(R Z7809 u98 98),(R u7 Z720 7)⟩,⟨Z1820,(R (R Z5831 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u62 Z2781 62),(R Z6588 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3754,(R Z7147 u98 98),Z3754,Z3754⟩⟩,⟨⟨(R u87 Z954 87),(R Z5361 u90 90),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u7 Z1995 7),Z6028,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z6730,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4453 u117 117),Z7282,(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39329 ok39329)
