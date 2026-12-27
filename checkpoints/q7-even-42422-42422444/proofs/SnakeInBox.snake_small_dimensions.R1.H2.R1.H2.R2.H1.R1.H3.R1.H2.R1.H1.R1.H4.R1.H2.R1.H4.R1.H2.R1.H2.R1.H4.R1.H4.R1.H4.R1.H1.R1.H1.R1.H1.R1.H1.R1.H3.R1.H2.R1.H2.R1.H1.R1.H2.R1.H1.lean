import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s19675 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 138001058529300) (lf 548883) (lf 548883)) (node (lf 9076653868811560468630) (lf 855785095276511268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1013431976714764496) (lf 3506557)) (node (node (lf 10134659219) (lf 1130514568150859812) (lf 10134659219) (lf 10134659219)) (node (lf 125908377215173) (lf 7305793463174249873470) (lf 125908377215173) (lf 125908377215173)) (lf 1144045712428351662) (lf 109962706092076)) (node (node (lf 4228112411) (lf 1130517869235929162) (lf 4228112411) (lf 4228112411)) (lf 16040714443) (lf 2056411) (lf 9150485880549023481910)) (node (node (lf 97318390292645) (lf 891794094777696276) (lf 97318390292645) (lf 97318390292645)) (lf 16711885001) (lf 3309873) (lf 125358956118106))) (node (node (node (lf 1220741) (lf 134702523662358) (lf 1220741) (lf 1220741)) (node (lf 4362592311) (lf 8191327236412815376420) (lf 4362592311) (lf 4362592311)) (lf 13134604257418382180388) (lf 9371720694350722990108)) (node (node (lf 117108525670533) (lf 1130534359494672422) (lf 117108525670533) (lf 117108525670533)) (node (lf 126457663258823) (lf 8191327255104513048646) (lf 126457663258823) (lf 126457663258823)) (lf 2023669) (lf 9371981911925203976236)) (node (node (lf 2885984291) (lf 666609712812425228) (lf 2885984291) (lf 2885984291)) (lf 15101206673) (lf 1720444884563640382) (lf 8486529194683838267446)) (node (node (lf 3288719399) (lf 828753600967917590) (lf 3288719399) (lf 3288719399)) (lf 9224371956933029675162) (lf 3195211) (lf 9371954912317672259668))) (node (node (node (lf 9887652997286160605188) (lf 1130496975293464602) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1144019320927797406) (lf 828759099868315690) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15503777959) (lf 9371810766343270563868)) (node (node (lf 14564139157) (lf 1103500667773452336) (lf 14564139157) (lf 14564139157)) (lf 1646791) (lf 991349) (lf 139651399532616)) (node (node (lf 94569074278532) (lf 7305604284502109274124) (lf 94569074278532) (lf 94569074278532)) (lf 121510330785989) (lf 3449251) (lf 9150539929242110165056)) (node (node (lf 12819226791) (lf 936833390257373210) (lf 12819226791) (lf 12819226791)) (lf 14832803997) (lf 3375461) (lf 138000118751274))) (node (node (node (lf 2214731789) (lf 138001460477984) (lf 2214731789) (lf 2214731789)) (node (lf 5033730115) (lf 891820490707484740) (lf 5033730115) (lf 5033730115)) (lf 1630363545496207402) (lf 8486529180390187106332)) (node (node (lf 15944730714125) (lf 138004682702958) (lf 15944730714125) (lf 15944730714125)) (lf 5436465227) (lf 974903) (lf 125359358771296)) (node (node (lf 3154485291) (lf 855785093665898508) (lf 3154485291) (lf 3154485291)) (lf 5973385289) (lf 3162391) (lf 9150539933640156676168)) (node (node (lf 450611) (lf 972881979022753824) (lf 450611) (lf 450611)) (lf 1144037465621479582) (lf 3506547) (lf 1130514566540247052)))) (node (node (node (node (lf 1597573) (lf 1103496267847827476) (lf 1597573) (lf 1597573)) (node (lf 16711688377) (lf 972878685588357156) (lf 16711688377) (lf 16711688377)) (lf 123709823844560) (lf 3408255)) (node (node (lf 14161207443) (lf 1130534359360454692) (lf 14161207443) (lf 14161207443)) (node (lf 1026930679425286276) (lf 7969885257028256448574) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040730801) (lf 119858310889516)) (node (node (lf 12819095707) (lf 1130534361910591562) (lf 12819095707) (lf 12819095707)) (lf 8781650092566125297862) (lf 2056413) (lf 126456051843126)) (node (node (lf 103915460059277) (lf 855785094202769428) (lf 103915460059277) (lf 103915460059277)) (lf 51133398278219) (lf 3350935) (lf 125359358771296))) (node (node (node (lf 11074117765) (lf 1103490770423824406) (lf 11074117765) (lf 11074117765)) (node (lf 106115691372719) (lf 7969786164642314584102) (lf 106115691372719) (lf 106115691372719)) (lf 15369543845) (lf 119857237147676)) (node (node (lf 1252030385236402194) (lf 1130512369530224682) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 48933166964805) (lf 2007219) (lf 125356540198966)) (node (node (lf 12013838499) (lf 828743704692031500) (lf 12013838499) (lf 12013838499)) (lf 6107603027) (lf 140204310257855) (lf 109964048269376)) (node (node (lf 4228243499) (lf 891813891356016662) (lf 4228243499) (lf 4228243499)) (lf 1810525) (lf 3342673) (lf 9372062998708729348180))) (node (node (node (lf 85771571798148) (lf 1130514567479771162) (lf 85771571798148) (lf 85771571798148)) (node (lf 175926223028256) (lf 882806693846089776) (lf 175926223028256) (lf 175926223028256)) (lf 15504023753) (lf 119857237147676)) (node (node (lf 6107144219) (lf 134702926594110) (lf 6107144219) (lf 6107144219)) (lf 14564335817) (lf 2007269) (lf 1867876)) (node (node (lf 125355869642884) (lf 855760899175350284) (lf 125355869642884) (lf 125355869642884)) (lf 9003002018649834406084) (lf 3244301) (lf 9150593972437638709312)) (node (node (lf 1450033) (lf 999900282681540634) (lf 1450033) (lf 1450033)) (lf 69825498701915) (lf 3506533) (lf 1130484879725854732))) (node (node (node (lf 5436088337) (lf 134704670638112) (lf 5436088337) (lf 5436088337)) (node (lf 14161584323) (lf 1071964475802632260) (lf 14161584323) (lf 14161584323)) (lf 7315693613) (lf 109962706092076)) (node (node (lf 846763051944411276) (lf 1103500668712976446) (lf 846763051944411276) (lf 846763051944411276)) (lf 5302214727) (lf 17114783975) (lf 126459138850916)) (node (node (lf 95669055742114) (lf 999900281742016524) (lf 95669055742114) (lf 95669055742114)) (lf 8120901705) (lf 3326231) (lf 9371954905720602493000)) (node (node (lf 1499191) (lf 1071965570347876384) (lf 1499191) (lf 1499191)) (lf 1843297) (lf 3424633) (lf 1130525561656688652)))) (node (node (node (node (lf 106663500726404) (lf 1130525562193559572) (lf 106663500726404) (lf 106663500726404)) (node (lf 172627486720042) (lf 7305793448880598712356) (lf 172627486720042) (lf 172627486720042)) (lf 843875) (lf 3539327)) (node (node (lf 1220629) (lf 138001058676774) (lf 1220629) (lf 1220629)) (node (lf 1630279) (lf 8191291221909447508030) (lf 1630279) (lf 1630279)) (lf 1712305) (lf 136350985551916)) (node (node (lf 14966841503) (lf 1130525566220091472) (lf 14966841503) (lf 14966841503)) (lf 1513262256791076880) (lf 2007229) (lf 9371900852629469298742)) (node (node (lf 6936768500368374268044) (lf 999900282278887444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 12765570287955625000986) (lf 3506497) (lf 136354743648356))) (node (node (node (lf 13221798021) (lf 1130517865746268182) (lf 13221798021) (lf 13221798021)) (node (lf 140200686117023) (lf 909828290939273254) (lf 140200686117023) (lf 140200686117023)) (lf 13208400242012121219142) (lf 136349911810076)) (node (node (lf 100066162565266) (lf 1130522265135022122) (lf 100066162565266) (lf 100066162565266)) (lf 1477229061658452036) (lf 2023603) (lf 125357211287616)) (node (node (lf 15235080355) (lf 7453151215494289850380) (lf 15235080355) (lf 15235080355)) (lf 14295916691) (lf 1148555360443547838) (lf 9371846814931498893376)) (node (node (lf 7449600047) (lf 7305766419586253045782) (lf 7449600047) (lf 7449600047)) (lf 6510321749) (lf 3490133) (lf 9371981937213971415130))) (node (node (node (lf 1302673) (lf 1130534358689366042) (lf 1302673) (lf 1302673)) (node (lf 106115691389105) (lf 7969876242132420296752) (lf 106115691389105) (lf 106115691389105)) (lf 1876169) (lf 136349911810076)) (node (node (lf 86871888846994) (lf 138001998348358) (lf 86871888846994) (lf 86871888846994)) (lf 6107553867) (lf 8121147495) (lf 123159530176596)) (node (node (lf 10847144912193109418018) (lf 972854491231813644) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 9003002018649834291348) (lf 3211535) (lf 116561655005256)) (node (node (lf 11879702701) (lf 855775192826560544) (lf 11879702701) (lf 11879702701)) (lf 140202833862875) (lf 3457383) (lf 1103472078054785036))) (node (node (node (lf 14026940557) (lf 138004682096672) (lf 14026940557) (lf 14026940557)) (node (lf 15235342531) (lf 1071965575314260038) (lf 15235342531) (lf 15235342531)) (lf 1957999) (lf 125355869110316)) (node (node (lf 8117414155484147122316) (lf 1130514570298343492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7449731143) (lf 1693419988264583256) (lf 139654620758136)) (node (node (lf 1417261) (lf 7010456383720266088468) (lf 1417261) (lf 1417261)) (lf 66526963769417) (lf 3178785) (lf 9372062992111659581512)) (node (node (lf 105015777091735) (lf 8191102056431446442020) (lf 105015777091735) (lf 105015777091735)) (lf 53332555800609) (lf 3539321) (lf 1130488178797658132)))) (node (node (node (node (lf 4630618117) (lf 1103472078725873686) (lf 4630618117) (lf 4630618117)) (node (lf 12953559197) (lf 7969885242734605287460) (lf 12953559197) (lf 12953559197)) (lf 1035953273856082082) (lf 7822194192156302082076)) (node (node (lf 117108525670547) (lf 1130517866820010022) (lf 117108525670547) (lf 117108525670547)) (node (lf 12027736546106405347394) (lf 8191291225207982391364) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 974947) (lf 8412724198492798189612)) (node (node (lf 87046201075363972919820304) (lf 1130534362850115672) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 14027448521) (lf 1126034063100707004) (lf 9371927874227233570870)) (node (node (lf 8707709974640019669132) (lf 7010456384819777716246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 122610245066955) (lf 3342661) (lf 9150566961834990714964))) (node (node (node (lf 1155085) (lf 1130534358420930582) (lf 1155085) (lf 1155085)) (node (lf 1144019871287656622) (lf 1071957877524906022) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 15504007335) (lf 9371765730346996776988)) (node (node (lf 1777815) (lf 1130507971886301232) (lf 1777815) (lf 1777815)) (lf 13490512069) (lf 1859795) (lf 116561655005256)) (node (node (lf 1351717) (lf 8781316788803793485836) (lf 1351717) (lf 1351717)) (lf 1744981) (lf 3219847) (lf 126456722931776)) (node (node (lf 16040468655) (lf 101165404782618) (lf 16040468655) (lf 16040468655)) (lf 14832853205) (lf 3277151) (lf 9371981940512506298464))) (node (node (node (lf 1695903) (lf 138000118136864) (lf 1695903) (lf 1695903)) (node (lf 106115624272048) (lf 882809992917844030) (lf 106115624272048) (lf 106115624272048)) (lf 7449976875) (lf 9150539909450900865052)) (node (node (lf 119857371898002) (lf 138002669437008) (lf 119857371898002) (lf 119857371898002)) (lf 14631420107) (lf 1040503) (lf 123159932829786)) (node (node (lf 126456052433063) (lf 7010510422517748121612) (lf 126456052433063) (lf 126456052433063)) (lf 6375923735) (lf 3326223) (lf 126457259802696)) (node (node (lf 11879686289) (lf 108863999754272) (lf 11879686289) (lf 11879686289)) (lf 140202699612367) (lf 3285391) (lf 134702523580428))) (node (node (node (lf 1204243) (lf 134702523777060) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 1071971072872398928) (lf 1613893) (lf 1613893)) (lf 17114718415) (lf 100067101294636)) (node (node (lf 2214846487) (lf 1103500669249847366) (lf 2214846487) (lf 2214846487)) (lf 14966989007) (lf 16712130745) (lf 8043645207327418089526)) (node (node (lf 26941055082509) (lf 7969687075554907602964) (lf 26941055082509) (lf 26941055082509)) (lf 14564368585) (lf 3326241) (lf 126458065109076)) (node (node (lf 9076653869361651925158) (lf 828759099465662500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123710025212121) (lf 3391869) (lf 1130496974890811412))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1130507970007253012) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12953526455) (lf 882806693040783396) (lf 12953526455) (lf 12953526455)) (lf 123709958095064) (lf 3539325)) (node (node (lf 10403094675) (lf 1130517866685792292) (lf 10403094675) (lf 10403094675)) (node (lf 125908377182341) (lf 7674728344649111994430) (lf 125908377182341) (lf 125908377182341)) (lf 1958125) (lf 9150485875051465343020)) (node (node (lf 6375596059) (lf 1103500669518282826) (lf 6375596059) (lf 6375596059)) (lf 14966972615) (lf 893021) (lf 9371846809433940754486)) (node (node (lf 97318390292621) (lf 936830091722489876) (lf 97318390292621) (lf 97318390292621)) (lf 1117015867454554312) (lf 3359031) (lf 126458467762266))) (node (node (node (lf 1351813) (lf 138001058545686) (lf 1351813) (lf 1351813)) (node (lf 8523358271) (lf 828755801064947750) (lf 8523358271) (lf 8523358271)) (lf 15369789637) (lf 100066027552796)) (node (node (lf 954848892909928580) (lf 1130500274902138922) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 126457663250626) (lf 8191327260602071187536) (lf 126457663250626) (lf 126457663250626)) (lf 2056437) (lf 9372062976718496792620)) (node (node (lf 2886000675) (lf 6124985642184786214924) (lf 2886000675) (lf 2886000675)) (lf 1008921229322158224) (lf 1720444884563509310) (lf 9371972910223507357750)) (node (node (lf 4228259887) (lf 7969786155846221561878) (lf 4228259887) (lf 4228259887)) (lf 9224371956933029609626) (lf 3178833) (lf 8486529211176512684116))) (node (node (node (lf 95118293082253) (lf 1130500273828397082) (lf 95118293082253) (lf 95118293082253)) (node (lf 1581121) (lf 7969786166841337839658) (lf 1581121) (lf 1581121)) (lf 131407143297191) (lf 109961632350236)) (node (node (lf 1777849) (lf 1130522265537675312) (lf 1777849) (lf 1777849)) (lf 14027399365) (lf 958565) (lf 1736788)) (node (node (lf 125355869642914) (lf 7674539165976971395084) (lf 125355869642914) (lf 125355869642914)) (lf 117112149942421) (lf 3383707) (lf 9371900858127027437632)) (node (node (lf 16040452263) (lf 972862187813208090) (lf 16040452263) (lf 16040452263)) (lf 1008927827197329564) (lf 3391845) (lf 138000521404464))) (node (node (node (lf 3288473613) (lf 138002265882656) (lf 3288473613) (lf 3288473613)) (node (lf 5033746499) (lf 936856486981271620) (lf 5033746499) (lf 5033746499)) (lf 1941613) (lf 9372062967922403770396)) (node (node (lf 18143888187405) (lf 1130512370872401982) (lf 18143888187405) (lf 18143888187405)) (lf 5436465223) (lf 17114800375) (lf 126458870415456)) (node (node (lf 368683) (lf 891813890684928012) (lf 368683) (lf 368683)) (lf 8120901717) (lf 3211543) (lf 9371900862525073948744)) (node (node (lf 12282388643) (lf 999903577189629984) (lf 12282388643) (lf 12282388643)) (lf 9371954918371161129118) (lf 3252619) (lf 1103496267310956556)))) (node (node (node (node (lf 1335443) (lf 1130517865612050452) (lf 1335443) (lf 1335443)) (node (lf 136352328261814) (lf 999900283352629284) (lf 136352328261814) (lf 136352328261814)) (lf 1859683) (lf 3441023)) (node (node (lf 12013756563) (lf 1130496976098770982) (lf 12013756563) (lf 12013756563)) (node (lf 8412670170696942895236) (lf 8191246185913173721150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1941713) (lf 123156845821996)) (node (node (lf 14966579355) (lf 1103500669920936016) (lf 14966579355) (lf 14966579355)) (lf 1712209) (lf 2056381) (lf 136351656640566)) (node (node (lf 97318390243469) (lf 882806691967041556) (lf 97318390243469) (lf 97318390243469)) (lf 51133398212635) (lf 3375425) (lf 136354475212896))) (node (node (node (lf 13221601413) (lf 1130512368188047382) (lf 13221601413) (lf 13221601413)) (node (lf 106115691372703) (lf 855785095410728998) (lf 106115691372703) (lf 106115691372703)) (lf 9003074083391570215076) (lf 123155772080156)) (node (node (lf 10671546515) (lf 1130514568553513002) (lf 10671546515) (lf 10671546515)) (lf 48933703852103) (lf 2056439) (lf 139650191573046)) (node (node (lf 15235063971) (lf 7010429357724455305228) (lf 15235063971) (lf 15235063971)) (lf 745555) (lf 140203773386943) (lf 7822320312737077985344)) (node (node (lf 7449468971) (lf 936849887629803542) (lf 7449468971) (lf 7449468971)) (lf 6510321755) (lf 3375445) (lf 8486511200076538052698))) (node (node (node (lf 94567664820356) (lf 1130517866014703642) (lf 94567664820356) (lf 94567664820356)) (node (lf 175926222913568) (lf 891813893100847152) (lf 175926222913568) (lf 175926222913568)) (lf 2040039) (lf 123155772080156)) (node (node (lf 10404368998033204142098) (lf 138001461477438) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1712329) (lf 2007253) (lf 1884262)) (node (node (lf 3691372583) (lf 882782497342226444) (lf 3691372583) (lf 3691372583)) (lf 9003002018649834406036) (lf 3260685) (lf 8486529200181396406336)) (node (node (lf 4362477613) (lf 8781541976481743814682) (lf 4362477613) (lf 4362477613)) (lf 8523620447) (lf 3539301) (lf 1103464381473275916))) (node (node (node (lf 5436219409) (lf 138003205521440) (lf 5436219409) (lf 5436219409)) (node (lf 15235326147) (lf 936857586492899398) (lf 15235326147) (lf 15235326147)) (lf 1941733) (lf 1409068)) (node (node (lf 990878240020267148) (lf 1130522266477199422) (lf 990878240020267148) (lf 990878240020267148)) (lf 6375989323) (lf 17114783927) (lf 136354743648356)) (node (node (lf 11678351531) (lf 7969876222341210996748) (lf 11678351531) (lf 11678351531)) (lf 53332287332425) (lf 3162395) (lf 9150611991234194735176)) (node (node (lf 34638307581975) (lf 6272640672762163413028) (lf 34638307581975) (lf 34638307581975)) (lf 53332690018385) (lf 3449251) (lf 1130534357749841932)))) (node (node (node (node (lf 1089541) (lf 1130534358286712852) (lf 1089541) (lf 1089541)) (node (lf 172627486654490) (lf 7674728330355460833316) (lf 172627486654490) (lf 172627486654490)) (lf 15369789635) (lf 94568469331996)) (node (node (lf 10182981046450943836164) (lf 1130507971215212582) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4899528771) (lf 8191327250706466537534) (lf 4899528771) (lf 4899528771)) (lf 130857723101360) (lf 139649520484396)) (node (node (lf 53330676293661) (lf 1130534362313244752) (lf 53330676293661) (lf 53330676293661)) (lf 12396644407632502259728) (lf 1941725) (lf 8265123229802647207990)) (node (node (lf 8707709976289488486564) (lf 1071957876316946452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 122610379350227) (lf 3522881) (lf 136354877866086))) (node (node (node (lf 1187973) (lf 1103500666028621846) (lf 1187973) (lf 1187973)) (node (lf 140200551833775) (lf 936849888703545382) (lf 140200551833775) (lf 140200551833775)) (lf 13208400242012121219110) (lf 7084369465202851627036)) (node (node (lf 1237141) (lf 1130525563669954602) (lf 1237141) (lf 1237141)) (lf 114912455614661) (lf 2056419) (lf 126456722931776)) (node (node (lf 12013887651) (lf 7674512144379207122956) (lf 12013887651) (lf 12013887651)) (lf 14698569923) (lf 1148555359906676926) (lf 116561118134336)) (node (node (lf 11879702699) (lf 7969849206241004863510) (lf 11879702699) (lf 11879702699)) (lf 6510321693) (lf 3359063) (lf 8486529217773582450784))) (node (node (node (lf 1433745) (lf 134701180551200) (lf 1433745) (lf 1433745)) (node (lf 869299194305118384) (lf 7969885249331675054128) (lf 869299194305118384) (lf 869299194305118384)) (lf 2040009) (lf 139648446742556)) (node (node (lf 981871590655615122) (lf 134703731900490) (lf 981871590655615122) (lf 981871590655615122)) (lf 1486237360290619458) (lf 991351) (lf 125358553464916)) (node (node (lf 100067236438178) (lf 7305649320498383061004) (lf 100067236438178) (lf 100067236438178)) (lf 6376071239) (lf 3244303) (lf 119860189937736)) (node (node (lf 12953460911) (lf 972874282441244704) (lf 12953460911) (lf 12953460911)) (lf 123710025195679) (lf 3359083) (lf 1103473177566429196))) (node (node (node (lf 1450129) (lf 1130494776941264932) (lf 1450129) (lf 1450129)) (node (lf 14161633475) (lf 972888582535184458) (lf 14161633475) (lf 14161633475)) (lf 8523735143) (lf 126455380754476)) (node (node (lf 990895282651824268) (lf 1103500669115629636) (lf 990895282651824268) (lf 990895282651824268)) (lf 7449862223) (lf 206716307161204) (lf 7379562420672666271798)) (node (node (lf 26941055131685) (lf 7231817312605183361044) (lf 26941055131685) (lf 26941055131685)) (lf 123709622493385) (lf 3211553) (lf 119860995244116)) (node (node (lf 101717107859607) (lf 828755800930730020) (lf 101717107859607) (lf 101717107859607)) (lf 53332287299617) (lf 3187075) (lf 137998641659924)))) (node (node (node (node (lf 2483200005) (lf 1103473178237517846) (lf 2483200005) (lf 2483200005)) (node (lf 12684992669) (lf 8191246171619522560036) (lf 12684992669) (lf 12684992669)) (lf 1876069) (lf 8264916049926136627228)) (node (node (lf 10537312389) (lf 1103500667102363686) (lf 10537312389) (lf 10537312389)) (node (lf 113263121064130) (lf 8191327254005001420868) (lf 113263121064130) (lf 113263121064130)) (lf 974899) (lf 9150593961442522431532)) (node (node (lf 10625756967207516225552) (lf 1130534363252768862) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 15101206735) (lf 69826975227967) (lf 8412724203990356328502)) (node (node (lf 8707709976289488437388) (lf 101165136347158) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 122610245066907) (lf 3227975) (lf 9371927890719907987540))) (node (node (node (lf 9887652997286160605188) (lf 137999044313114) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1144019871287656606) (lf 7969885243834116915238) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 16577847527) (lf 105563585773596)) (node (node (lf 14564139159) (lf 1130512369932877872) (lf 14564139159) (lf 14564139159)) (lf 119311039013063) (lf 1859763) (lf 123158724870216)) (node (node (lf 6778363941) (lf 828747003226963980) (lf 6778363941) (lf 6778363941)) (lf 48933972254741) (lf 3227907) (lf 136352327729216)) (node (node (lf 11745452199) (lf 855768595756744730) (lf 11745452199) (lf 11745452199)) (lf 14832853149) (lf 3440993) (lf 9372063005305799114848))) (node (node (node (lf 1695919) (lf 138000520839200) (lf 1695919) (lf 1695919)) (node (lf 106115490054320) (lf 891817192172601406) (lf 106115490054320) (lf 106115490054320)) (lf 7449894987) (lf 8486484144393913319452)) (node (node (lf 1286173) (lf 134704671424600) (lf 1286173) (lf 1286173)) (lf 14631395522) (lf 8523800631) (lf 126458467762266)) (node (node (lf 3288653861) (lf 828755799320117260) (lf 3288653861) (lf 3288653861)) (lf 12618104422856315781190) (lf 3178773) (lf 136352864600136)) (node (node (lf 12953460881) (lf 114361557975072) (lf 12953460881) (lf 12953460881)) (lf 140202699612319) (lf 3482023) (lf 1130507969470382092))) (node (node (node (lf 1543675923) (lf 1130507971080994852) (lf 1543675923) (lf 1543675923)) (node (lf 55531042054213) (lf 999917876880851032) (lf 55531042054213) (lf 55531042054213)) (lf 17114718383) (lf 9150404810258172526636)) (node (node (lf 4228128799) (lf 1103503967784779846) (lf 4228128799) (lf 4228128799)) (lf 16040730831) (lf 16711884985) (lf 8412580088802280210486)) (node (node (lf 59926403915789) (lf 101165002129428) (lf 59926403915789) (lf 59926403915789)) (lf 16711885013) (lf 3309863) (lf 136353669906516)) (node (node (lf 9076653869361651925142) (lf 7231916400593078714404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123710025212113) (lf 3416479) (lf 1103478675661520916))))) (node (node (node (node (node (lf 1204357) (lf 1103490770289606676) (lf 1204357) (lf 1204357)) (node (lf 136902151184567) (lf 891813892295540772) (lf 136902151184567) (lf 136902151184567)) (lf 123709958095056) (lf 3359103)) (node (node (lf 14161191059) (lf 1103500666968145956) (lf 14161191059) (lf 14161191059)) (node (lf 1026937276696404162) (lf 7969876249829001691198) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1958097) (lf 9371846803936382615596)) (node (node (lf 4228112407) (lf 1130522267282505802) (lf 4228112407) (lf 4228112407)) (lf 16040714439) (lf 208914994790492) (lf 116560447045686)) (node (node (lf 103915460059301) (lf 972858889278324756) (lf 103915460059301) (lf 103915460059301)) (lf 1794139) (lf 3359035) (lf 136354072559706))) (node (node (node (lf 1613957) (lf 1130507970141470742) (lf 1613957) (lf 1613957)) (node (lf 69823350956087) (lf 828759099599880230) (lf 69823350956087) (lf 69823350956087)) (lf 15369789605) (lf 105563585773596)) (node (node (lf 1237015) (lf 1130507971483648042) (lf 1237015) (lf 1237015)) (lf 1646665) (lf 2007267) (lf 1490998)) (node (node (lf 11208532131) (lf 6272559594774731063308) (lf 11208532131) (lf 11208532131)) (lf 1728595) (lf 140204310388959) (lf 9150620988537844842550)) (node (node (lf 7449485359) (lf 8781442895090918227990) (lf 7449485359) (lf 7449485359)) (lf 9224362949183415074970) (lf 3211601) (lf 9150611997831264501844))) (node (node (node (lf 95118293049477) (lf 1130507970409906202) (lf 95118293049477) (lf 95118293049477)) (node (lf 35738356162593) (lf 972878685991010346) (lf 35738356162593) (lf 35738356162593)) (lf 9076870067985174806694) (lf 7822320292945868685340)) (node (node (lf 118759605059732) (lf 1130525564072607792) (lf 118759605059732) (lf 118759605059732)) (lf 14564270277) (lf 958549) (lf 1785946)) (node (node (lf 125355399856260) (lf 7969687071156861091852) (lf 125355399856260) (lf 125355399856260)) (lf 121510599237829) (lf 3178765) (lf 8265123235300205346880)) (node (node (lf 16040583343) (lf 828753601236353050) (lf 16040583343) (lf 16040583343)) (lf 1826911) (lf 3424613) (lf 138003608412254))) (node (node (node (lf 5435957261) (lf 134704133701664) (lf 5435957261) (lf 5435957261)) (node (lf 13356277955) (lf 972885284000301124) (lf 13356277955) (lf 13356277955)) (lf 893029) (lf 100067101294636)) (node (node (lf 86322065875085) (lf 1130514569895690302) (lf 86322065875085) (lf 86322065875085)) (lf 6376005711) (lf 16712130791) (lf 136354475212896)) (node (node (lf 385067) (lf 936849886958714892) (lf 385067) (lf 385067)) (lf 6510288969) (lf 3227927) (lf 9150566955237920948296)) (node (node (lf 12282388627) (lf 972885277557686304) (lf 12282388627) (lf 12282388627)) (lf 1144037465621381278) (lf 3375481) (lf 1130517865075179532)))) (node (node (node (node (lf 1597587) (lf 1103500665894404116) (lf 1597587) (lf 1597587)) (node (lf 4228276251) (lf 1071957877390688292) (lf 4228276251) (lf 4228276251)) (lf 6913040483) (lf 3473791)) (node (node (lf 14161240211) (lf 1130500274633703462) (lf 14161240211) (lf 14161240211)) (node (lf 1026937276495052932) (lf 8781541996272953114686) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1941681) (lf 125355869110316)) (node (node (lf 12819095703) (lf 1130522267685158992) (lf 12819095703) (lf 12819095703)) (lf 12396644407632502259728) (lf 2007277) (lf 139650191573046)) (node (node (lf 103915460010125) (lf 891813891221798932) (lf 103915460010125) (lf 103915460010125)) (lf 52232909840411) (lf 3408193) (lf 139653010145376))) (node (node (node (lf 11074183301) (lf 1130514567211335702) (lf 11074183301) (lf 11074183301)) (node (lf 140200686117047) (lf 882806693175001126) (lf 140200686117047) (lf 140200686117047)) (lf 1892455) (lf 125354795368476)) (node (node (lf 12282159251) (lf 1130517867088445482) (lf 12282159251) (lf 12282159251)) (lf 48933703852101) (lf 2023651) (lf 1572928)) (node (node (lf 11476983971) (lf 7231790286609372577804) (lf 11476983971) (lf 11476983971)) (lf 14698586323) (lf 1148555360443678942) (lf 8265042170506912530496)) (node (node (lf 4228243495) (lf 972878684648833046) (lf 4228243495) (lf 4228243495)) (lf 6241869909) (lf 3391829) (lf 9371954915616207143002))) (node (node (node (lf 94568470126724) (lf 1103500666297057306) (lf 94568470126724) (lf 94568470126724)) (node (lf 106115691421881) (lf 972878686393663536) (lf 106115691421881) (lf 106115691421881)) (lf 1892553) (lf 125354795368476)) (node (node (lf 120407194837147) (lf 134703329247300) (lf 120407194837147) (lf 120407194837147)) (lf 1777865) (lf 2023543) (lf 2031736)) (node (node (lf 6912598055) (lf 891789696731185164) (lf 6912598055) (lf 6912598055)) (lf 9002984002601856041108) (lf 3326221) (lf 9371972915721065496640)) (node (node (lf 11215908654132681342992) (lf 101166075904032) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 8523604059) (lf 3359079) (lf 1130488178260787212))) (node (node (node (lf 1187981) (lf 134705073340448) (lf 1187981) (lf 1187981)) (node (lf 13624729795) (lf 972886383511928902) (lf 13624729795) (lf 13624729795)) (lf 1941677) (lf 116559775957036)) (node (node (lf 990895282651873428) (lf 1130525565012131902) (lf 990895282651873428) (lf 990895282651873428)) (lf 7449731147) (lf 16577781943) (lf 139653278580836)) (node (node (lf 11544125602) (lf 7969885229540465754124) (lf 11544125602) (lf 11544125602)) (lf 66526963769429) (lf 3195163) (lf 9150620998433449492552)) (node (node (lf 11437512784544503578662) (lf 828753601907441700) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 53332690018337) (lf 3473785) (lf 1103464382010146836)))) (node (node (node (node (lf 1409392645) (lf 1130488178931875862) (lf 1409392645) (lf 1409392645)) (node (lf 172626681348122) (lf 7969876235535350530084) (lf 172626681348122) (lf 172626681348122)) (lf 15369789603) (lf 7084324429206577840156)) (node (node (lf 10537312403) (lf 1103490771497566246) (lf 10537312403) (lf 10537312403)) (node (lf 5302198343) (lf 7969885260326791331908) (lf 5302198343) (lf 5302198343)) (lf 974965) (lf 8486457131592242069548)) (node (node (lf 10625612834976808796176) (lf 1103503968992739416) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1513262256791027728) (lf 1941693) (lf 8486484158687564480566)) (node (node (lf 8707655931444491223180) (lf 7969876226739257507860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 122610379350219) (lf 3547567) (lf 139653412798566))) (node (node (node (lf 1646737) (lf 1130522263792844822) (lf 1646737) (lf 1646737)) (node (lf 140200551833759) (lf 972878685722574886) (lf 140200551833759) (lf 140200551833759)) (lf 13208400238163494748198) (lf 100066027552796)) (node (node (lf 14563860629) (lf 1103512761998884906) (lf 14563860629) (lf 14563860629)) (lf 119310502125765) (lf 2056403) (lf 136352327729216)) (node (node (lf 15235113123) (lf 7969660049559096819724) (lf 15235113123) (lf 15235113123)) (lf 14698569875) (lf 3187075) (lf 119859653066816)) (node (node (lf 11879702695) (lf 8191210135125922136086) (lf 11879702695) (lf 11879702695)) (lf 6241820701) (lf 3490135) (lf 9371972933313251541088))) (node (node (node (lf 1695889) (lf 137999715434528) (lf 1695889) (lf 1695889)) (node (lf 106115624304824) (lf 8781541988576371720240) (lf 106115624304824) (lf 106115624304824)) (lf 136354878750920) (lf 8043735265026314502172)) (node (node (lf 119857371906203) (lf 138002266783818) (lf 119857371906203) (lf 119857371906203)) (lf 119860593516738) (lf 8121147447) (lf 136353669906516)) (node (node (lf 126455515504802) (lf 7969732107153134878732) (lf 126455515504802) (lf 126455515504802)) (lf 6376071191) (lf 3260687) (lf 123158724870216)) (node (node (lf 106114751766673) (lf 104465953177632) (lf 106114751766673) (lf 106114751766673)) (lf 140202833862863) (lf 3391851) (lf 1130494775330652172))) (node (node (node (lf 1712273) (lf 1130496975964553252) (lf 1712273) (lf 1712273)) (node (lf 15235375299) (lf 972891881070067792) (lf 15235375299) (lf 15235375299)) (lf 8523735119) (lf 136350985551916)) (node (node (lf 1302559) (lf 1130534361507938372) (lf 1302559) (lf 1302559)) (lf 14027448523) (lf 1693419988264583256) (lf 105565330604086)) (node (node (lf 26941055131661) (lf 7305604288900155785236) (lf 26941055131661) (lf 26941055131661)) (lf 136904298930389) (lf 3244321) (lf 123159530176596)) (node (node (lf 105015642742935) (lf 7305676355290286866468) (lf 105015642742935) (lf 105015642742935)) (lf 12986944728738600517712) (lf 3219847) (lf 1103472078591655956)))) (node (node (node (node (lf 4630683653) (lf 1130496975025029142) (lf 4630683653) (lf 4630683653)) (node (lf 105565801250972) (lf 7969930278730879074340) (lf 105565801250972) (lf 105565801250972)) (lf 13134604257418382426180) (lf 8412490002516081475612)) (node (node (lf 14295474325) (lf 1130522264866586662) (lf 14295474325) (lf 14295474325)) (node (lf 1035941177416278210) (lf 8781560015069509140550) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 811091) (lf 8486529189186280128556)) (node (node (lf 1335331) (lf 5534689831825006821388) (lf 1335331) (lf 1335331)) (lf 15101206729) (lf 69826438225983) (lf 8486511180285328752694)) (node (node (lf 1433647) (lf 855766396733489174) (lf 1433647) (lf 1433647)) (lf 122610245001371) (lf 3457353) (lf 8412724220483030745172))) (node (node (node (lf 1206980094371930116) (lf 1130493676758532122) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1144019871287591070) (lf 8781541983078813581350) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 16040911047) (lf 8043645193033766928412)) (node (node (lf 1515669) (lf 1130514568956166192) (lf 1515669) (lf 1515669)) (lf 14027399367) (lf 1728691) (lf 126457259802696)) (node (node (lf 125905692565667) (lf 7010456379322219577356) (lf 125905692565667) (lf 125905692565667)) (lf 102762974726248130400632900) (lf 3285391) (lf 139650862661696)) (node (node (lf 12819226795) (lf 882790193923620890) (lf 12819226795) (lf 12819226795)) (lf 15101305045) (lf 3490145) (lf 9371981942711529554020))) (node (node (node (lf 113261375897744) (lf 16443179040) (lf 113261375897744) (lf 113261375897744)) (node (lf 1597507) (lf 972881985465417790) (lf 1597507) (lf 1597507)) (lf 7449698347) (lf 9150566931048665137180)) (node (node (lf 18143888236565) (lf 138003608961118) (lf 18143888236565) (lf 18143888236565)) (lf 119860593516738) (lf 974951) (lf 136354072559706)) (node (node (lf 162730942447652) (lf 7969759128750899150860) (lf 162730942447652) (lf 162730942447652)) (lf 1777753) (lf 3195157) (lf 139651399532616)) (node (node (lf 864788446912544912) (lf 122058139484192) (lf 864788446912544912) (lf 864788446912544912)) (lf 1144037465621479630) (lf 3359091) (lf 1103489670241091596))) (node (node (node (lf 1812111379) (lf 1103489671851704356) (lf 1812111379) (lf 1812111379)) (node (lf 11953868501719538221060) (lf 1071975470918910040) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 140203773452495) (lf 105564659515436)) (node (node (lf 6375612447) (lf 1130525565549002822) (lf 6375612447) (lf 6375612447)) (lf 13893198023) (lf 1121531563521802424) (lf 8486367065097252634678)) (node (node (lf 11068532859376786292772) (lf 855765297221861396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 15101272265) (lf 3522857) (lf 139652204838996)) (node (node (lf 9076626847213796245654) (lf 7305703376888051138596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123710025179345) (lf 3441021) (lf 1130500273425743892))))) (node (node (node (node (node (lf 1335429) (lf 1130514567077117972) (lf 1335429) (lf 1335429)) (node (lf 16711622839) (lf 936849888569327652) (lf 16711622839) (lf 16711622839)) (lf 123709958062288) (lf 3383707)) (node (node (lf 10403111059) (lf 1130525563267301412) (lf 10403111059) (lf 10403111059)) (node (lf 954873085387358340) (lf 7674737351848366751806) (lf 954873085387358340) (lf 954873085387358340)) (lf 1958065) (lf 116559775957036)) (node (node (lf 10671579287) (lf 1130525565817438282) (lf 10671579287) (lf 10671579287)) (lf 16040845519) (lf 2056429) (lf 123157516910646)) (node (node (lf 95119232770189) (lf 828753600833699860) (lf 95119232770189) (lf 95119232770189)) (lf 52233044189259) (lf 3391803) (lf 139652607492186))) (node (node (node (lf 10000375941) (lf 1130511268676403222) (lf 10000375941) (lf 10000375941)) (node (lf 8523341879) (lf 7305703377987562766374) (lf 8523341879) (lf 8523341879)) (lf 15906676901) (lf 1277980)) (node (node (lf 3691175955) (lf 1130511270018580522) (lf 3691175955) (lf 3691175955)) (lf 44535120453701) (lf 2007251) (lf 119858981978166)) (node (node (lf 11476967587) (lf 6493920523659648335884) (lf 11476967587) (lf 11476967587)) (lf 696403) (lf 140204310388927) (lf 9371981917422762115126)) (node (node (lf 3154468903) (lf 855785094336987158) (lf 3154468903) (lf 3154468903)) (lf 9224371956382669815962) (lf 3244369) (lf 9371981933915436531796))) (node (node (node (lf 774704907479523460) (lf 1130512368456482842) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 175926223028272) (lf 855785096081817648) (lf 175926223028272) (lf 175926223028272)) (lf 1892581) (lf 116558702215196)) (node (node (lf 1269787) (lf 1130534360165761072) (lf 1269787) (lf 1269787)) (lf 1646789) (lf 2040053) (lf 1835104)) (node (node (lf 1026915284114751620) (lf 101164465258508) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 121510330671253) (lf 3195149) (lf 9371927879724791709760)) (node (node (lf 8781505959783715651750) (lf 972878684917268506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6510338139) (lf 3457381) (lf 138004682154094))) (node (node (node (lf 3288604689) (lf 138002668584992) (lf 3288604689) (lf 3288604689)) (node (lf 13624713411) (lf 999906881764573252) (lf 13624713411) (lf 13624713411)) (lf 892973) (lf 105564659515436)) (node (node (lf 103914386186389) (lf 1130517868430622782) (lf 103914386186389) (lf 103914386186389)) (lf 7449747535) (lf 16712130743) (lf 139653010145376)) (node (node (lf 96218878664867) (lf 972878683977744396) (lf 96218878664867) (lf 96218878664867)) (lf 8120967257) (lf 3277079) (lf 9150593976835685220424)) (node (node (lf 100067571941522) (lf 999906875724562464) (lf 100067571941522) (lf 100067571941522)) (lf 1144036915530023070) (lf 3408249) (lf 1103500665357533196)))) (node (node (node (node (lf 1597603) (lf 1130522263658627092) (lf 1597603) (lf 1597603)) (node (lf 4228210715) (lf 7231979450987862016036) (lf 4228210715) (lf 4228210715)) (lf 827491) (lf 3506559)) (node (node (lf 7748434236364146507923) (lf 134702523793446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1026937276696404100) (lf 7969930293024530235454) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15906513073) (lf 126455380754476)) (node (node (lf 14966579351) (lf 1103503968455868496) (lf 14966579351) (lf 14966579351)) (lf 1513254010252492816) (lf 2007261) (lf 8486457137089800208438)) (node (node (lf 130303739076749) (lf 936849887495585812) (lf 130303739076749) (lf 130303739076749)) (lf 50033349713947) (lf 3440961) (lf 126459138850916))) (node (node (node (lf 13221666949) (lf 1103496267982045206) (lf 13221666949) (lf 13221666949)) (node (lf 140200686117039) (lf 891813892429758502) (lf 140200686117039) (lf 140200686117039)) (lf 61029808136231) (lf 126454307012636)) (node (node (lf 12282224791) (lf 1103500667370799146) (lf 12282224791) (lf 12282224791)) (lf 1477229061188665412) (lf 2023635) (lf 119859653066816)) (node (node (lf 12013854883) (lf 7305577262904345001996) (lf 12013854883) (lf 12013854883)) (lf 14295916739) (lf 1148555360443678910) (lf 9150485886046581620800)) (node (node (lf 7449468967) (lf 999900282413105174) (lf 7449468967) (lf 7449468967)) (lf 6241869853) (lf 3473749) (lf 9150621008329054142554))) (node (node (node (lf 1216014783430770704) (lf 1130522264061280282) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 106115691421873) (lf 7231979457584931782704) (lf 106115691421873) (lf 106115691421873)) (lf 2040037) (lf 126454307012636)) (node (node (lf 120407060603027) (lf 134703463465030) (lf 120407060603027) (lf 120407060603027)) (lf 1663051) (lf 8523817079) (lf 2080894)) (node (node (lf 6912663591) (lf 936825693675978764) (lf 6912663591) (lf 6912663591)) (lf 9003002017000365523092) (lf 3162383) (lf 9371981922920320254016)) (node (node (lf 106114751783085) (lf 101166210138144) (lf 106114751783085) (lf 106114751783085)) (lf 105785658228184424664121374) (lf 3424615) (lf 137998104789004))) (node (node (node (lf 11879456909) (lf 138003608223776) (lf 11879456909) (lf 11879456909)) (node (lf 14161600707) (lf 999907981276201030) (lf 14161600707) (lf 14161600707)) (lf 15906676909) (lf 123156845821996)) (node (node (lf 990895282651873420) (lf 1130534361105285182) (lf 990895282651873420) (lf 990895282651873420)) (lf 6375989319) (lf 2039929) (lf 139653412798566)) (node (node (lf 11678343330) (lf 828747003763834900) (lf 11678343330) (lf 11678343330)) (lf 66526426865737) (lf 3244315) (lf 9371981927318366765128)) (node (node (lf 105015777091751) (lf 7969741127546529169444) (lf 105015777091751) (lf 105015777091751)) (lf 53332689952801) (lf 3506553) (lf 1130485979774369812)))) (node (node (node (node (lf 2483134469) (lf 137998775877654) (lf 2483134469) (lf 2483134469)) (node (lf 12953559213) (lf 7674737337554715590692) (lf 12953559213) (lf 12953559213)) (lf 15504007363) (lf 94568469331996)) (node (node (lf 14295408787) (lf 1130514568285077542) (lf 14295408787) (lf 14295408787)) (node (lf 6912811079) (lf 7969930296323065118788) (lf 6912811079) (lf 6912811079)) (lf 958515) (lf 9150539918246993887276)) (node (node (lf 10625756950164884652048) (lf 1103512765085892696) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 123709085573321) (lf 1810621) (lf 9150566945342316298294)) (node (node (lf 8707709976289488486540) (lf 693636808134836246) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 121510733439131) (lf 3227973) (lf 139654620758136))) (node (node (node (lf 13422952580) (lf 1130525562327777302) (lf 13422952580) (lf 13422952580)) (node (lf 864796144030826654) (lf 999900283486847014) (lf 864796144030826654) (lf 864796144030826654)) (lf 16040911075) (lf 8412535038512355262492)) (node (node (lf 1515671) (lf 1130534359763107882) (lf 1515671) (lf 1515671)) (lf 13490512069) (lf 2056371) (lf 1638472)) (node (node (lf 8338730055520019054755) (lf 8191020978444014092300) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 981901281160872082) (lf 3195139) (lf 123158187999296)) (node (node (lf 12819243183) (lf 8781541974282720559126) (lf 12819243183) (lf 12819243183)) (lf 15101305051) (lf 3391835) (lf 9150621011627589025888))) (node (node (node (lf 1433759) (lf 137999849668640) (lf 1433759) (lf 1433759)) (node (lf 106115624304816) (lf 8781623053369664536624) (lf 106115624304816) (lf 106115624304816)) (lf 7449976907) (lf 8486457122796149047324)) (node (node (lf 119857237680274) (lf 134704134553680) (lf 119857237680274) (lf 119857237680274)) (lf 13826089154) (lf 8523800679) (lf 139652204838996)) (node (node (lf 126456052375714) (lf 828753600296828940) (lf 126456052375714) (lf 126456052375714)) (lf 5973270551) (lf 3293455) (lf 125357748158536)) (node (node (lf 12953460909) (lf 107764488110112) (lf 12953460909) (lf 12953460909)) (lf 140202833862815) (lf 3441003) (lf 1130496974353940492))) (node (node (node (lf 14027202705) (lf 1103478676735262756) (lf 14027202705) (lf 14027202705)) (node (lf 8338874188302428700867) (lf 999913478834339920) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 17114718439) (lf 139649520484396)) (node (node (lf 2214846491) (lf 1130514570432561222) (lf 2214846491) (lf 2214846491)) (lf 14027448519) (lf 206716307144792) (lf 7822284278442500816950)) (node (node (lf 24741897609229) (lf 7674539170375017906196) (lf 24741897609229) (lf 24741897609229)) (lf 15101272277) (lf 3277089) (lf 125358553464916)) (node (node (lf 7010591510958326464662) (lf 7969759141945038684196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12986944728738600517664) (lf 3375485) (lf 1103473178103300116)))) (node (node (node (node (lf 1155205) (lf 1130500273559961622) (lf 1155205) (lf 1155205)) (node (lf 1564735) (lf 8191291207615796346916) (lf 1564735) (lf 1564735)) (lf 13134604257418382426148) (lf 9150359765465805717532)) (node (node (lf 14295408773) (lf 1130525563401519142) (lf 14295408773) (lf 14295408773)) (node (lf 126457260597442) (lf 8781587036667273412678) (lf 126457260597442) (lf 126457260597442)) (lf 13651122103079349665842) (lf 9150620983040286703660)) (node (node (lf 2617548835) (lf 5682263784414951669772) (lf 2617548835) (lf 2617548835)) (lf 14027399313) (lf 1720444884563640414) (lf 9150593966940080570422)) (node (node (lf 3288719403) (lf 828752501456273430) (lf 3288719403) (lf 3288719403)) (lf 9224371956933029675210) (lf 3162443) (lf 9150593983432754987092))) (node (node (node (lf 1206988890464952324) (lf 1130494776270176282) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 9371810785588483047582) (lf 8191327237512327004198) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16040911015) (lf 9150449837458353291292)) (node (node (lf 1777813) (lf 1130517867491098672) (lf 1777813) (lf 1777813)) (lf 14564270279) (lf 9224480056518695862450) (lf 136352864600136)) (node (node (lf 125905692565637) (lf 7231817308207136849932) (lf 125905692565637) (lf 125905692565637)) (lf 119311307530437) (lf 3318163) (lf 8265096213702441074752)) (node (node (lf 16040452267) (lf 891797393312579610) (lf 16040452267) (lf 16040452267)) (lf 15101304989) (lf 3514795) (lf 9372063008604333998182))) (node (node (node (lf 1187857) (lf 16845832224) (lf 1187857) (lf 1187857)) (node (lf 4765294659) (lf 999903583229689918) (lf 4765294659) (lf 4765294659)) (lf 1630363545496207434) (lf 9371927859933582409756)) (node (node (lf 18143888236557) (lf 134706147819630) (lf 18143888236557) (lf 18143888236557)) (lf 1695823) (lf 7986798647) (lf 139652607492186)) (node (node (lf 1400875) (lf 7969786150348663422988) (lf 1400875) (lf 1400875)) (lf 6510288981) (lf 3227925) (lf 8265096218100487585864)) (node (node (lf 1466419) (lf 936853181466918944) (lf 1466419) (lf 1466419)) (lf 1008928926708908190) (lf 3391859) (lf 1103490769752735756))) (node (node (node (lf 1812127763) (lf 1103490771363348516) (lf 1812127763) (lf 1812127763)) (node (lf 125908377182403) (lf 1071978769453793374) (lf 125908377182403) (lf 125908377182403)) (lf 140203773452463) (lf 8412580083304722071596)) (node (node (lf 2080595991) (lf 1130534361642156102) (lf 2080595991) (lf 2080595991)) (lf 14966972619) (lf 2089211) (lf 9371810780636921724982)) (node (node (lf 11068532857727317475340) (lf 882786895388737556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 16711950553) (lf 3522861) (lf 123159932829786)) (node (node (lf 9076653869361651826838) (lf 7969786163542802956324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123709890961617) (lf 3473789) (lf 134702523645972))))))
set_option maxRecDepth 524288 in
private def p19675 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x83c45b45978bc6165a5d3c127032d2e960c1816a96a32d440274ba38aa2013a561c04f06262b0c2a74b638a022d8c054807901ad06060c0816c97430eac19583c707212e065c0804e96f713045bd4b9f8a16142428081b503ba014403780d5173b1a8404180f29737072c1254b998446091a2c3c5fb0b0d0c5e284850109fe0f741f3831708112e5e2d485890a992e56132829a9727007c0368048972317a42c74b8f825a06ec0b74b8d87d20f725c5c1b502a52e262798b878a0a179c2fd85f8970b001400f8b8381e6035a587cb0f02312e062ec855496ff142c05e825496fb082412a4b09836a2c225bdc4cf09e5182630485b78bf616da2f4c5eb0bd1155e2ab804e96f3211458b882496ef080c12a4b75863a10222d6c5fb0b592dce0b788a496e313641e5852296df239417688ee96db2d8c40a4b17820e2c5a072c5010106039406b46058c0e181457f4b6b908211744244b6980da2d3a5b3c083163d1fc621f84808f932d9c3f887c901ba1f323f8c0e301be1fc25b3c7f3107603843e74b1d89fe2c742404b6590c603e44164b63815201fc03d87f096c304441f34b5f8a0222ac56c88a882a3048c217815090eb05e40ba887496bb019c42b4b5b80d6013a2c2c6070b092d6602c824096af225c21788f68a8f17d42a34ab7893e141455b85dc8a87150c2914b558982150c57f4b5381ee037c027803d16a3153c2f98544969f007c0234b4d8a1614245a5c0b301d903c600f802101e12d2617a8b42968f0bb417888f6968b154c0274b438a020b625a0c50b09fe12dc25581fd04b608e259fc35911752cf628084ff07cd2cee28082ed05e222f456c88ba967301fc29a4b3780462b2a597c06b05ce160258ec2df0b012c4e17a805c8a6b013c29a85548b03013c2ab81cd0a7f14fc2c0491988e619ca470c5f30ac114f600f8539889a00da0b2c165165e238400f803705820b3405b88ff12320d5c41c45358a7a159c05441f18406096a0b2c7eb10e2018429a88b703e204440868109123620e442880df161a2c4c29c8165009d07c60f88b33036e13fc58e823c966b17d42b645358fd607c4599887100c22c4c0db81710a0213fc0c0816f1112002c0078017163e214406f803b0a8a14d42b58b35047a0164088810d05ba246c41c890900fe0e340654b3583e22c74599c50b0a0e2cc60cb819b037a2caa597c1f10a16141c27f805100a608f40ea806d032e2cb60cd8b2b824e05ba594c5f50aa107c60f888e0964f14d4592c571022d14e603f853896470454587c04f161e15c2409c50101a907c627f881303e2231c128823d164301440ee41f1962a22dc0f88173111205d459087ea8a73153c2a885350a7215c42b68117078e032a590c0290a1614240368141008e002c05e80ed163f0424350481380a62c5445b81f1036e231c0b9888902ea1fac014804700ae00a40a0800b0d4202f4285850901d915762b985f50ab907c659088e104a2231c40981f109fe050c444815b11422c7c0f782409643204c27f823d163f07c40e081b71142231c0ad814311112c7612888e0963701a44894b198c1217562fd85d48af715ec027853f0aad2c5e2808b10962b06f40b541438286001c0a44b1381ea140407b80f910a220e4588c08701b12c3e2f9854e961b140417782eb160f23fc56c890883e307c45868b0708a200da409c1110212238443888511236142c28480c3017a2464201881301da0fb406e861a961b13fc585c05100a60902584c12502a507c622881f1160e142c27f803701860144029807304b608f2583c5070966128c011802508552abe0398aad804a00da47ac4cf0a421a8e55684f083e3113c0f8469f84ca0a7a2a0c009001e05020f8c1f108a2246427f86830d46111c34f84d708222abc30585410b9e10c415582a9122623d4582c025157d2abe27f86a3043e14823e3c4d70bef14842a1c6050a8611262fb850483e307c422446a18a020362224c21f08911a1618183e6889320e448c87c709fe08ec557868508921a8420884d109e617942a185cd06ae10c2557c369123108ee2678aae83e307c447042398476015c11c4b0380b208f2580c4770a5d04be0978131097d2bfe267852295d32ba42c24afd8bd215042c7824695f7137414b835a95f3131c10384fc95ef044411e805b07c92bd627384c7040a13f2579c12b00212bc626d85228b07181c2c14aef82260922576c09d01d92bae27f84e30a5d2ba630385e495cf0d6c2d585b38c0e16ca571cae3097d2b960ed81d300b9120e241851895c7002c006841895c3086428c45bb89e20fd42f485eb0b752b7e2628361064e0cf256ec005001a0a1a56dc96b02f2294256cc2fd04da0b7256bc05100aa0f7a56ac4ff15a7085c28c45fd8a0a17142f585fc825704a409584be95a30bf414d4acf860e0172566c2e106212b2e16580369593131c27184fc958f01cc01b4ac5858e00da561c5f30b452b061fd851887c3099c16a42b385ee0acc132829c87bb0f8402c83dc957f01d41618036957b0bdc15e829c85ab0bd416a4abb85ee0af414d4ab98a0a091c2fc85fb0b192ade30385f6956b06fc0b54ab3898213cc20f8ab18bce170e2fd85c2955f13cc2908aad8bca2aae30386049553023406944f58982135427a4aa7865e0cc40084aa583c20884108415d829e0572278c4c109e1) (ReplayFast.packedGroup 6 0x196c4524291814a121c5a540a580fe047402b80a5041e196c45540a580fe047402b865b023a12dc25580a5040201fc0288123003e21ca052c48700fe047402b810f014a0af45a68709000e007c0b782908e13014401b4291841e22dc3eb885917e222ca052c11d021e01fc1488057015e029432dcbf702dd029610780a48adb14741f787ac8a770144284850109fe007c1ee8037079f0df420441238a161424077820f10b2222c3eb881d01be07ac31a40a58a12101428084ff115a21645af88b307de1c4c11387ac80ff047407a8487168e2f0c1e788e511260594471812304c60294412807f08ba22945f2818110f6005c00185370bea1544027835900c22ef2052c893090e0594471842f095612cc222850b0a1214040528bcb10c20e3422e88a517ca2e9406f80ef0cb50f3e24884ab023a121c259844500ae12dc27f83cf112e24245ab853b040220b40f58727041e088c4558bf50df914ee480850909fe043c4318405120e0fbc28e87b8879f121c5e184ab096e0f3c100853b00722e945d5856d0e1211745f3470983d6083c40e456d841e1c5229dc4ab096611145a3850b0a1213fc077853b0ada1f5442b80df0c6a089c329456d91fe20e229dc20f0a750f3e08e848717862d1c28584b70956043c107856d030202dc0fc82550df20e34443891110de2e941e787e88adb15b4459453b92262f7c4448871079f019400b8b52823b0f3c0d9816f17ee04742438851107e211425b84b309561114423842f0e3208043848814823b0f3c0d9816f17ee0f3c0af853b17ca060443d8017090e2dbc4728bc3036605bc08e88e304c61c64412807f01fe000c29b85f50aa2013c03088608a770f3c0d9816f0a762fde039800710e70b0401b453b890e2f0c1e781b3096e12cc25584450e3208045fe8bf70a76225c416890916ae1c260f587088a7706040d9816b02e205bc25584b3088a2d1c08e815f0a7620e447f8be7113221cc032801716a6215a47fc4ff03d620ac21782270f2920e627f870908e61c3229dc83912262f7c44488ff00fe14ea5fec3cf0366121c0398c0700b92ade106851b156d2fde03b8bb185f2017238cc3cf03661c640b7453b84c6005c032803f000614ec2a44719801612dc25580b703f202c2342cb51007d0f3e1e7848716d6040447288b111490f3e1e784871696121c5d883cf890e2dac25b84ab079e080428084ff114a22ac445881d116e07ac38a82910d0a140427f88b316be147438c4715916e1f0428084b3095613fc454844518061c543938bd3841a0e3c1c5851b1783116c22b8ab6879f0f3c2438b4b1763083c5b54b4b91ca22c622e81648ff3240403488628b73239c03488608adb22dc25984ab115211146018bc0879f22ac24388b705da01cc4208bf30a16142442c856d079e013c03087d7003e2d2c02443cf8a0213fc1f385550bb216e442c88b705da01cc44588a5116614741c683cf07de2ec45e9456d90b222ac45b82ed17e612cc255856d009e01a44568bfd05f20bdc60188b3088a2f022b6c8b705da154c2f1859b0ada22cc5fb82f904c6300c4568299055602e4458456d8aaa17642dc85510bea15b442c82ed114a14741c683cf07da1fe25f9cbf30352069c4494bf397e62292608c3ef0621303e16f82e90886238a606c245022930166028838981722f4451845d118d2f1e21f815497732ee45e388a2981311744564c0789220c22602c45d1039300e45b842f11152fce0d6888a9763140425984ab09fe0a4421784450f6214745f946f997621be2600c2450df12cee59d88c697ff23141ac881e960f036c02447f98ff222c247bc2df05c60b9c1708b07088623da5fec8ad05ee22a25fdc20f11652fe60eb804a97ef22cc18188a897eb075c0b54bf3922222cc03b8bea97e3037c32f4bef8b460c4a5f6c5f50b412fae0d9805c97d3076402e4be791162e943ea4be58fb62e9445247f9896e12ac3fc80b1017607e23fcc10100b6002c03c808102de032c10787f897c707d41204be18a020b725efc8b7174a1faa221c1c308851fc627f81c30fe12f7602d83e697b70be41f34bd9834606b44464bd7860e0f9a5d2c1b3174923be22d8ab682cb05944774bd58a0e124a5a4c8b3115a0e345a488aa97a715542ec85b9114a22a442c88b3116e14741e783e907de0fb445688b105760c8a5e8c83905da20b229dc5e30a752ed65da8bd0960f14045834b5f96be0e344594bd1914a06ac47747f990b203743fc4bcf888e05125b5cb6b10a12f361068ab68cbf140427f851d071a197a5dac1a91769156628085a70b52178c2c4859b0ab20a64027825d04c606a416e88aa95870fbc5614bbd977a21ba5a1cb8d0625110e27f844291ef2d0c47b4b47968e23fc1748908979723b408788249793153c0274bc79772068c4524bc5890e210a5e1cbc3035e06c44494bc3914206b44774bc18a0213fc45288ab0a3a0e343d84bbf82e205aa5dec11110c1177e2fd85df093d2eee093819a976308845d846f98a0213fc37c82270e8d2dce0eb82568247015c08e812316e5222645b818111112ee60d4819f11712ede02c805709fe0ba417688fd1236110e2218480976b06c445b4bb387de0c4a586c2f316192ec628084ff04461c625d7c48710e12eb645c81eb103d2ca6001804f165214da5d5cba910a1060609381809753)) (q (ReplayFast.packedGroup 6 0x10b408d80b905320d94427451b9086070c5c78841107a05cc21f8b1c823b070c0928153017a02dc0f48b6c823302940208b8f090e2daa052c041171e029408c88e5114a22c4607886101ee22e40338b8f177201fc471804f0aa217d42d082630fe20c1c476838d05a504660208b8f10a20104052811d041e046223ac0751595116e09281448233142c12b8b8f177222dc5c788a310b2091422d88b300ce0bb4080850109fe013c2a785f30ae211d408c83dc88eb228c42c824508b622cc28585090a0213fc0778b8d1071116e28084ff071a18f222bc2e105da244a221c05100aa0f9a08ec485008202942858257171e1fc4183865a814b02944728041171e229424388b0814b02940208b8f10a102962438041014a0474248845d08832c6c438411d80e62e3c42c806900c222b408e87d6814b124402080a5090e04041078b8f176a06d445b88ad05da110c4548bf708820552221c0730a0213fc027854f0be6168c5a18b8f054a0a9c01b8025114d0836106886700ca1f3a106c06900c21f92052c041171e029447288a5116223b403f88e306b20d4c41280b911d502960208b8f10a2010424380a48247246c22e88b2814b2e3c24880a4823b007c56540a5814a083c45640a597f61424202850109fe0e3410788b70ada216203fc30508850106020883f109201fc4228bd9108620ec08e80a517a90476422883f023a0b84052884a823b019c07d82450b0205c40b18ab51081029603a815b166e20f2020c0a500fe2394020816517aa117445280750a16141c1658b37006e001c00f819b02d9010645c8893023a010403a820d02450e2e0df8480841b140427f831d07b9061e01180368247056c01b802310f5010618388b910c2019c07b8893034213fc473806b0a9e17cc2a28b3d00ae0144240853d0a721f6c009802301be010428d8874823b121443088ed071a142428088e7080a0fbc36c40a5814a01fc5ec81010a1612dc25584ff04ae047402b8123112e22f44848863048a019c29d8907021e080441681eb0dfe083c23a88ab177e1602091c11d00ae142c03f8257014a048c087820d02d6146c0c3838b10ae216c0ad8854871705c425b84ab04021be45ec81010716091403382d10b010e2e25b84ab040222343e188c7175a0e2c1c7c4ff04461c321c5c6f907160e3c27f865e841b12dc25582010a16095c605820d041e2162106c6f907160e3c27f8245180a2ea422e845b08ae1f0444581eb0dfe13645e641238a1601fc12b812310390476285807f04ae02945ec81010a0213fc08e8897117a2424431824500ce214429d89070c2a08341f34615917a218c033850b0a12140427f87e101de146c06f805b0c820f8c23a83e9161d14ee43189090202140427f8b0d0a3a013c3a3854f019217cc2b88114823b01fc052811d0a761854091465f88b6115c55b86fe8c2b140427f83e70a0e0a42106c05b05f205ac0b88187165e056c441411987d201b400f8b070231048e285807f04ae029430a865f041a048c44f465f8a16095c25b84ab102a21ba106c06d003e142c12b84b70956197c3e6850b04ae048c122820d0faa2f52106c38b071e1f1425984ab09fe111447e842f0e9e13641068bc08cbf12dc255891b071a1f3231ec51d0e8d185628582570a1203bc30a850b0a1203bc438886f071a197c34280bd0f91185628084ff048a185409187c50fd2037c31e8bd30c811856280891b0fd60e3406f863c8a77142c12b8bd90202140427f888d1676231c09188c50a76007c03683e705f20c0c45f88bb00d6098c21785530bc6166c01b82a5053114ee28084ff17ba146e2858507165a05aa091c4b70956205208ec07f014a141c0e3811d024601b402e829185f2124a091c07f014a142c12b8c0b0a1203bc107850b0a0e065c5ec850109fe22dc3e088590fae091406f88390c7a185432083ab071e119c106851b11dd04761078290814b02940df816f024e01fc08e8897117a056c440411d80fe02940df816f09fe047402880590902001c29c411d8a0e142c0df816b02de049c0cd811d060e01b402e411d8a16095c2848501024601b402e82fb080a14ec44c8857023a227a29dc50b04ae12dc255871504021be41c6853a8e2b14ec1c680b70d0914ee0ad88868247142428084ff10b62314036838d00ba0bec20288bf07de1d1411187ac814b214427f80a500b2015c24080510e2a14ec09147d5857a00da29dc4850a75048e25b84ab014a014402c84ff00ae120438a810f0402048a38ac50b00fe095c29e87148523142c03f82570faa0a42428c20f1155029605282fb0a0213fc1f387d49073040428088a30fae216406f8063048a046431e857705a22e023eac07f041e1f5240ec4b70956231440ac38d0d0a1c6437c47d58a16095c18584b70956228c42c8b490f9b30043428719816e080238ac50b0a1203bc107850111461f5c42c88b301be09141c6863c8e270b845ad46858a1612dc25581f904a61be232dc20f052101ae170804f00d601a442d42918a12101428088a310b222cc456811d848a0e341f78744814b142c03f82570a0213fc5eb820f0a1210144518859116622b412283ef0e6d01fe08e805701ea01fc4228849107e06b40528b6b10a206045d2816b05da20f43e68171002e1a14030883a814b07245e2407f823a015c03f80a50522) (q (ReplayFast.packedGroup 6 0x17cc5e445518be6167a2a7c5950b2514f62ca857e8a7716542be45378b7e16f2299c5bf0b6914c62df85b08a5f176c2e8452d8bb6167228dc5db0b8d0e9e30383a68a0b181c2e944fd8c0e173225ac5890b5112ae2c48598894717642bb40038bea000a24fc6030a09115e3008504888317e4282442d8bfe1412215c5e1093d0e9e2ee849e800714dc00143a5837a05ba1d1c3c115d90e8627f8b00873f13fc299438f89fe14ba1a8c4ff0a590d3e27f85308697132c1a5434d8a020e821a4c50107450c5e28083a485a314041cf4299899210aa106c4cb06a10736265834c8367132c1a4416589960d3a0a4c4c709f9046e28083a6823309b4568411580462b1a075c075166d03a620982768153085c0c940a581d6145c074406b848a0732027c5f30ad5010603588d50082029403584b709562c5c0fd850b04a6232c14c804f171e2ee2027c041014a01ac10684b709562c5c0fd850b04a6142428085070df20b4414c8b8f01521a8406b805700a2042c0a98037024a064c02580f3017e0454027885e8153083458b800b0106054c062805300ff0b3401b406b8082031c08c806b16f202f406188eb02ca01040638b7910c2029445c88e5041a03e45c78bb90a16142440980db01e6046c03688e7006e0af41ab88e280d7010458b806b105a02f4061890500fe042c0a4407f920a2c5c416820d0a16142440980f300da00dc1aa8317120d01ae0528119171e2ee4020820d017a030c08a807f00ae014408580370152013c435835510dd013e082806b00ce091402740a985d62eda027c501009e035c06d8b2280d7230c1aa88c4809f002c03c815303d202a42b385d90aaa013c0358067057a2cfc462407f8082142c08a820d0a12204c079806d006e06cc03f886b06aa0c5c43741b385be01740e18457057a2d1a03fc0411026036c0528b8f17720454082807f00ce048e1228b2280ff01042858509102603cc03680a5171e2c5c60581c300fe017445d830717fd04560528b8f1772010458b811505d22f4403f882a8233029402080c702322de447288b9041a02f406188eb0246204c0b2c10b06aa23b2091c50911d6218444981a101f2142c06d80f300da00dc08d82cb11cd046e033871307e62c9c2a7411980822c5c25b84ab0402142c05282570a12128c25a8119112e22f45b28863105a083405e81eb00ce091440380e5018615841a589050be61bdc2b8833b023623c41f98abf120104660208b17096e12ac100850b014a095c37c8bd905a2030c08a81050232014402f8123009d046602080a5162e12dc25582010a16095c37c82d1017a030c1068037054a0b2c5ec8115020a01ac2a785530be6178c2d185650246042c0b280db023201ec3fe880b101e20441f5830d00ce1fca0b2c10516c607ac44e8355113d048e280881301b2036c03c811880d701ac02788bf00ce219a08cc1050a9e154c2f985e30ae2159405481eb111a215c5ae8c0c822b2c5c40b881f01f6019c122804f0a9e17cc2b8811b022a20d41f680db106e042c40940e580f602a2052c0a50082039447288cb171e229408c8489116104660638b79041a01cc05e880300f6030c4758037054a218407c8b8f114a239c2dc82e107e604645c5845d00160594350807f0216238c1ac88ec823307a405485610be62fba072c0a5036a2e3c0208b170a1612dc2558507023209540fd8b9f16122e2c0ac8199000e002c21680e500de00dc35080c5054a016407a810b05920afc46a86f905a2217c46c88d111ba01a42ac8bb28233029402081191716001c00586a100a200dc1658041014a04645c5800b0d42042c58b800700a2030c07a850101ae048c416890502930d544834123806e0a9406d8b8f090e2ed40914119814a2e3c0208b1703d201cc1068037017a04645b288ab105a201c0d4807b0152159c2ec855505962c5c5b287f9120223dc027411980e601041068037059602940398041041a080c5cf80bd018600dc1528b8f162e142c284850109fe141c2048487176a1144163814902320f740cc8049020a036c091c1230366216422e8bae8367115c0d9844100d230220d9c04f0a9e17cc2b885a3022e2ecc1f6890c814b010405288e50a161424280838f174a06cc0b7800b01ae03cc05e88ca871f08340398037054a21840638b7901f22fcc452845d02ca122447385b905c2013c2a785f30b46232c17080c311d604761f9830c814b010458b84b70956080428585090a0202945d281b3071d02960208b17096e12ac10084871786142c052825502390836010820c823b2c5c08e88d4814b01cc05e80a51596083628585090a022e1208ecc050a3604720a4c50b0a1214040a281490016062c5c140a5817a01cc106801f006e0294039801f17f10836285850901e6204c08580f5162e142c284850109fe083407980d700f214ec44b8863121220b440389070fc207ac28e80e30c7114ee6028457009e154c2f185650152146e0f5888b08ba22821c7c16f0016035c0798b7f017a0a66411811d03d6224208ec38f0de904662848409094612d41a58831102e1fbc41a882707e60cec3ba40a588a6082a020c041171e02944248b6b00fe211c174826302322e3c422883b01f601fc42388410352210c033804f0aa6178c2b2859b0a9e17cc2b88245038612dc255851b024a04740a9815503f6) (ReplayFast.packedGroup 6 0x191c1d9877493cf0ec41da864a84d3044c13449c385ae252617a8948937f111c365499385ea0b5a4c8c4eb069d26261b6878892fb09b417e82d692f72a3c54482a7150917f62078465083f17f420f4971838a124a4b7c48506a1256e3f583f491ff016411f459189a623fa125c591049523b603a803689b7136c11285208baf104426885df0bad17a62f4860a8baf179c279435b899e23b42eb433d867a0d6c15383f492a3138c2ed494d801205124a4c301092525160ea819a8c0b18142784943852e10c24a0c127053124f613d8ade923726244c9851d132117a62f48b7a9227130426286d4922311042f38b7a921b133c559490589c60d3a436c90507d60fcc4364909899e1be2483cb8709ed241643483ef1229240610588da91ff0d9c37c45bf80c216fa47ec10f0161171603085c4807f005c01f484f88ca213a276c07109d91596032803c8077005401d41ab80d215920a8c1ab02a108ee260823a918f0b8446348a7802a229a42fc10d10bd23de1128af0902701c4409487380e621ca461c50101ae003406a805905ba0424020408d8216023221cc4391185215e00f885691e30c1c0df805c856b0c0c15a48ef813a0592476c5e909e523ae257814891cf08b442d48e5827611a43f848e3836a0562470c00b000a051246ec12502ad236625e81fc91ab01c45a743e3860e044429583e291a300b405148b3875a0ed432448179166205c4e1439b80ee101a046c08d073516e603685b891970cb41a646a3899e1a8a463c26105a517ae11e85eb046d2316309813b0c590a3e1df828e918712b425284b3097204bc45fc1b502a90ca61d6832906791a8e351851e8b8b00542e248bd95fa13da45dc39d01a522e60a08298916f0e9412b48b381c603744a245918a6e1642458c8a507c122b613d8361152922ae11188969153134c3e6c35b0a661f32215c3270855229e0718061007922963ea8286914715542b745c581c617122d8c01500c216c2450c4b902c900fe0bc803e913f0a5c51d489d878a100a44cc4910811225e3028b7a856314b41584893881e119420f45b181c616c2446c88d137e03844a6488d81c603744a047db89921f6a445c4cf0a3d22261118afe910f0cb41dc80c102c9098e13182d28b6300f42d88092884311a42104883864e2bea440c21703ae096a43dc46f0a3121d6193833c90e3089457882470c23153c308486f87761462215c4dd08562bea435c44f0289219e25c84bd026d218e1e081b290c30c1414e485f83822f8a2ccc05500a6166242dc4eb071d0e6e1cd80d882a704bc0a9485984ea12fa044c0890161215e03680368e8b1d1427b40e781ce1f9242ac30104ea0b5a428c47709d20d42427c27b1097103c20e4849877e1012423c4eb045a0d3a422c51504ad210e112824890830ddc3ea483f944628c422e8a38907b0dec0a443a189d20e8241dc17912b5108609d84209073079c25f483786fe052241ac35d018920c6298833c905b0f7c1cf482b92f625bc06f8928904f103c20f4437886e12fa40fc42d0a36107240ec81f103a25f40708948903f207c4dd482581c603744a1445788ae0cf2411c51704b5207e4b880e31279207606e80df1255205e0708950837706ec09681548f8f06d440a458588ce11cc3e3444988ce058c2248585042104d60998135097d205609281549027127c10d8048902320441f583f313cd204654d83ef13c9203e26b852090170c1415046058c0a1792304cab109e50e463048390900f06dc11b457d803a15f2401c1bd00b913b6236804a882f105c27684be8ffb016c02a81550ff3001c01b4087820e021c05847f3821206f411b47f1881a107a3f7c4fd0b811fae29b860e8fd30ef40d947e5810603423f0c32d03651f6e23585188faf131c147c21b08da1462142c28500120a3a22bc53108ad1f561dc832d06951f3e19681648427088c10947cd8bde13c23e4c415082600423e2c32d05a11f0e0e88be88f8311ec23c805d064210123a3c47b00b91d165c882488e2b02741a5471386c61be237fc1d709251be65c384f08d430be4190805c8d0b00140a042b584ca0ad414d465f8056012232dc02d028918f600a80610076039447085448077038c01d461589920512303c3bf01e5180e083808701a118061be84068b7f00ec2df81168bff01cc2fdc025158917e606880d5011a0b422fac2f907c917ce1e085188bd713ac1a845e384e209bc25f45e183fe0a1a2eec2f70539176e23c83508bb3043402e45d3859a03122e8c05b0645173e08882368b9b009c02445c7822216e2040c0810161171608b803d0b7f151c2b945bd86060a8a2dcc1c5159d16d618182a08b6315542a445a986060a6a18ac4b50629168617b829a8b3f0fcc08b459d85ee0c8a2cdc48b0a3106360c7818d0a31166629584808b2b003c1444593898e14622c4c01f00da2b2a2bfc553164915f619d8092832b065411b4577805201220a3c12b028d15b6295823c832b07141a84191832a14540c8442b8a6610aa2b5c0290acf01c4024449f80e2012a135c265051509a624f854f049107fe1358269097d07de0fb84b103fd15961728bb281cb03e40724561805a0502279c4c109e513de26084f6867b131419e44218986108220ec4c30839107e261841e8abf17ac2e745598bd61712220c5fb088115562f1855e8aa7)))) (q (q (ReplayFast.packedGroup 6 0x299c28e8a6882e705cc521895f02ee27fa0b9c95502e605e44ae495592aa05d44fb494988d625244844b1f805a03ca489c519173a03ba484c8b905ad150e02d8542920f130448446dd87820efc3af86dc8e7f058c108458589821cfc5ef85848dbb0efc22483c107760ea436e479b80a22e0236ec79b0d5a088c36e48b79412259c0bc8a4c8d07015c590454380aa0772224c85708d6132410c8449077e222c07780f30a862d9c5b944498432215c23584c908920f0428c88b708d60f042a1456591720b722b0c0190ac9150e26482190a3212cc34185610531112610c885708d6132422485430a32158445bc1d71666095a44bc12702d9158610c80ef01e62c7c2b045438892215c2a1821908d6075c0cb813d116d150e3af85428f331be4052478b80a6016c3a446f9821203622a1c3bb0752086448984470a86095410f88968a87244c1d482030a861be43cb468580161a12224c21910ae11ac26484490a3212cc14c868381de03cc58f808316ce00bc020826700211616345891088930eec1d4846b10ae086424d844716ba095410f8913120e1cfc3c58bdf0d0611242c28798920f244c44bc9070dbb244c5ee8913112e1b725aec75f16b91e2e34589110f152f7e1b68b6312212d7642b8b5d08d6086424d89130752241e34989070f2d2d761018bde912f225c1e48b5c956f001c0078ab697bf11ac42b82190936150e48983a917ba0ea41dd854312262426565890897bb2f743c545439226150c36ec4490db9150e113870a8937075c0cd4449968e1a441e485430936112237cc6930df12f763458908963f003c005850101b22c7c02c8be1008102ee0fc80bb04012f660e0815497ab07142404bd386060a723d6c7ad0dc92f460378bc28f371cfc3cd869315221e5a5e6c22304912f263cf8674819f0eec19a80cf17922f2e5b6831697930eec1a680cf00210336066834c8dbf1b7c36347ad879211cc36d476d844623d22c2c36b0b0a1db23cdc79b0f592f16029805104792f0e5e0849296b72934504817314891eee1bb84088df32d6c37c469783c61eea24fc02b093d1a0e341869b06d61a5a5e0c05300aa12022ebc4c10bad1eee0f280108f530be41914767838605523a4c32309251d061e08aa7002202641a5473f8f522f043b3472d8e5a1cbc3a0836b0e911cb639f836f06da1cb23d4c7710f520dac3dd4bc186de0db43b441ff83ce07fa37bc2270ded2efe06c80a4977b0eec16847b7829e1eda5dcc04301dd2c662798b7b16312ede111823a91170efc28c45e98bd2222a5dac21b008607540cb4bb386660b5a395c3690e5508fe0298051047d2ebe0db823e86fb0df45ba4adb95b628525d6c25b018210225d5c6110a410e4626c83cd06560e4428f4ba984f61d6a5d2c3d5073d1f061df87c106a12e7e1e0834a8b2313042c84b3f95ca096a583c279167d2ac62078465160d18162678604904f1194413453b8a7613da413c4f10a772ac4413415d8b9614ec0ae47ad8f5a1e825c8c90517160f7a3cdc3b107561e6a5c6c09d06f60d2a230c40f08c110ce0a7843297172bac183890497130bfc1ef4b8584f61ada5c1c5e3054517f626185fc970301641914b7f80b606fc4164b79898224221c3c2ff05b10d6e1c3835a96a72d4c18b4b718016003c19b4871839621c25b7c3b10d852db617f82d696d711c41a84b5d96ba2422389c4d30e252bfe1e2834e8dff2bfc37f4b6588ce19e25b1c4670d0d2d7e003800f050d2d7623386888d17119c34547678f420dc43b1473f8ece1cfa3cfc1cb048d1d9e1b8872a8ebf1d7c1af836716b91d7e3af83630ecd1d7e3cf83690ebd1d9e1b0876696bb0d943b04b5b899e1354268872696af0bfc1808af096a70bfc1f246df87960f1c36f4b4d878e1b12548c4c1120d278e1d586c493bf277c54883f313c5277e1f683eb13bd27864f08a8f07de2a4a5a5c0930aba045a5a4c26705ad1a4e233869296770f0459d4b4788ce1a421bcc3c1013a0de41064b43813a03ca59fc32503650e1e5bd89110bca2aac1c38b08967b04ac0a04b3b86f62cde04e820c965f08945b848ef8f0a0eac3c546d980de124a315c3c111dd18a6314862b075e1b62314c3ab076618a2596c4c117112c9e26086f8964b2ac42784b2387720cb40d987d504ce00bc144435b86b62b3a55fc46b157d2c763a483b30c7d2c6e2678b1989a21e5233fc4650cfd2c5e3c483b30c992c3e36383b30c4d00c61dc832d006200b40b248b988d622e255cc1cb157120c62398acf1632203a37fc8310ee5163e2c7816885b711ac16c82db05ea0c0437f88b8928311b437f460988ca1824425483187561dd22e4c27b109e20c42e4458f882a25022acc5590b1d2c361d686c4961311cc26b851e960f04ec5594b0192920b6257fc3ad07621dfa3d6c3ad07621eb233fc4670cfd180618e8600944f0f2c28f494388e61b2a218c29706d213c42f6852f08611e760a78297144d14ce2088473128514c61b3879c867b14dc299853109b20c9c1e5833c88af131422b4afd923219da578c4e306a12bb62618b88957f22e455f4adf80520132568c07303b921661398858957f2afc16b4ac588ca2b1245cc00f001222e255fc05b00aa2afa567c41108e6117a565c4670cd52b16233868c957f07744a448b984ea099c45c4ab7853211441434a9b93ce) (ReplayFast.packedGroup 6 0x111606187d8834f069c0a881d702e220bc248887f088a1b943ef88290c7a2012372c069023a16942a383570dc921fe05e8b96905f1284254808f0af602f40fe411d85c604720d3c151034e02f4061849102e215ec404c50f0fdb1024055457b8fce20cc31e880c888b1f8c404863d105d069e28784a1095207640b881fd0fb2208431e87ff004202fc01b88db06fa0af446b83f30e0d05463f68183090e12440a8801f17f505460d3850f0992129425084c7088a11541be82cd0156054229ac07b0a69054645788f9121620cc0a882e300d203e42bd47ed890e143c42b82cd06fa02ac48b41a7834e06bc45a47cb81a20d3216fc2df02161f0a372c7ed00761f2a047c4c7120101e6002800b0a1e07640e881d7006e12442438873089a0b340aa808f0f860b7c03c837d0dab02ac46d407980f2143c263820b016e07a41be80ab121620cc48b889b10d206bc03480f90a690d7e40c835710fd02ae26384cb01560d7c1b386d48157131c372890e811f128425484c7094e02ac605820b017a023c1004c0b91b62e5e4108357119d023e084808e91f720a447d88f885470c1415146e586c61b925bacb97061d1d0e26484cb05091c4604580d087231c441108742819303241c84ae9840e07da552c3b50ef125d61df837c89eb13d45748aa4902f205c4ba437386e62dd247bc3bf180917de26785f69087210c47b4947835214d2134c3b304d1223644689469813267c0f589ec9077058c41d4c0781be045a592c00f001a079a425cb251095301627f85189807066403780489757088c5d58bcc98032e143644bff898e132c3af466f8dc204ec3374bfd81c62312359c4c90046051409381430a22143442b86b297f7144428682c110e6215c0cb490f89961b42432c547114d0fb61ae886d10ca0fb41f9890e97f30c84204426b804a09aa169cbed05a5097e00e825e91f70d5c1aa88fa842b058c10a443389be10ca5fbc043033517ce265821b0be52fd609d8892873309cc1cc82dc8b2b001c2ca41ed829e07b25f9c22d04b12fc62658501077214625f4c37704192d2e03d80f916952b9e1db83bf01a526e62898517032d161600f8584909f213c1b78b24927721d41938ae68423089c0f082108e9f1d3c4dc893a97cf0f040b249bd8a22143c076474f81c624ea37ec74f044e1bf24c2c1bf02dd244e26f814f1225260617b82a092971cac1a748438c22210a49fc93f01c203744a5493f927e038c4de4947928e24ba4bfc5a112f3002401b4975926a25e406f898492e725cc06f897e928f260406f89749277251c06e893a937303844dc46eb82761baa5f2c6a90276199232dc12b0cb503be10c80ee978f04d40b4412d825a2f1a4ccc0fb13312f8e16782d08f770ef43dd4bdf800a2f7a5f0c10b01a12f7e006828883ff003c00681fe97bb2c1420449e1945e07ac52d44ab895615322cfc0690b3d277e4ef89e0979310e43e38298823b0aac08e4bb184ce2db2054c46d01512e861db83d106992e760e181588a3f1344239851e971b12e41a6831704ea2db2570c50115c12e0628b834a96e708ac12c460d8a5e18325b3c21716e52d760978156968701d40888bb0967f01f407b80ca84bf097c1548b37867609f2590c2c900ea2c361fe87a891970ee44654aff86f62b22570c3bb0b252ade2368ad49487087c57f471587821c52520c3f5061625024fbc0c91741278e243825683db07840f6497187822b824a2c4bb095a07f23f7c7ef0869244e0f0822103d92286450829891570f045c6446188ca11823edc4ff0fb5212e232884a8b7304442dc403f80c600fa01dc06100751f861dc87e0906f139c10388368fd7008c57941d587ea1fac29141cf83aa073c02e46e7876e1b9a23fc4e908fe0e3a420cae5167e1454249474788f21d1a3a0c1b712e11cb61ea85da8e5708c4117805c8dcf0f4420243f782260ecc1fb46dd80862512017c02b005e0292303ca7b06b229b2056c0ad03f91616036804a8a43278c363435b8b0a1cd2143c2190c0d0606196833101b1025642b835b043602541e08b42812b0d6c10d885708d6132414381970336049c29080950301162e0f280d88a43215c235835b04360a1c0cd8197024e0efc2c54287822a0a1c1ad821b10ae148204ac88b0c0e03bc4898501012a1be402c82d900811ace08a8196830306042c546af882a25722c5c19702de014c02d81bf0e911486235819903360a640e8841502dd0a1e1ad821b10ae11ac143800f08521252143c35b0436215c2358287000e04fc24ac199033607440b74449813a0ddc20180a5011a0d2a1adc4470d9a1b3c24a872b0a42112436e858b06ba1254373867d08ce1304359835b0d5d1cae24a858b06ba1b7422486e70e130d8c39546ff961a1b0a373c403078a22aa2c2c3ad0e6512562c584950f2e0d9c3734495892a16142c5835d013a1f522c2c75f0b151256224858b06ba1b742c28b3709291616224858b092a0a0c13f858b10ae1bfc1ae858500161d0237fc09d0149161638480d8892b1cb437f858509291eb61bb84028b171b3c3668449099e13c42f8854f0cd627dc3564521813a210224acb4711de088c520858d0b16110455584950a421eb42914a4184462f224fbc2230f3d05f60b1817c92bb11ac55b49558a86124a41dca41107627ca28eca45149a05d44b3417794b2)) (q (ReplayFast.packedGroup 6 0xb761c282dc941b03b440980a4936b2a2c4da49ff86ee1fa24fcc4e5029126964d28a5506ae295a4eaca0513da10bc50649b3951626ca1b9c3bd06e527261968aa8925706f449549a793f213ec4ff4983878208324b4c021006d253e4a780e101be260a4a7c12d01ba253a4b0c3b7077a0cda067c53d019d20464088a9884830d44120437d84ca0ae41be463d93aa269c31e896088b7008c22d803700a620540928bce8cc727744b480df1391197633183cd0cb92a2e545835906aa2a22545ca8b06ae2a4a22dc45108b52a7604b81cc93770cd4199801087cf0e3c1f3499d8c8e1944459871293330b8c17382e115392346011814488b7008c22d4085810a234241ec20709ce20f24cbc3210925041614b888c8203040407f80f9020a26ea080c99701ee04044ce49979332265a3c7c1090e211d663ac877904f61e3a3dac3cd0f692af609d86769577124c1a8807505961ea2513c0a501e60eec37c49b186a60d544d849eb843619424bfc10b01a923761a78537078a0fda44eca09149a056c51a474184160312320c89d111108f63a0823c8c7305540dd81b50321071e46e81c683831c9c0e088d88c6718e432082270c6518e611182210c7125f60898bcc901f2aac407495d897622524a3c71115c6034249cc1131755215628b8515171a0a620d4c1ad0352288a168c85505a103961118604819b033407249378596124a495c4b1095212dc25e843a924b206c18b47cd89a60cac1e387cc812f025c04f8010924303dc492433d86c20cf208ec069023905f626c8a26819f119c0be400b8016033a36ec2190db9129602b892a84c70ba413141f5894a2482086c1f5021902a60eb80a8926b037459f493384062dca24dc46d09351f161dc87c49263041c588492f80e2197a389c4c50e2524b62368494819f00140674449877e1122495c22f16fd126e10b849a9253050c0a2812713711d361ce874c924f00b4579492580c2301a491c24f0a31236625788d8924312b425d84b307a5247e0e0815883ab0f2c0ea45f388da17ca21ac4e1052e10340a7843483db137c0f6491d841222022edc3d90bb5094e1168252867b0ec419e491784322dda308c8e50ab22e6a291c4d904462e64308852292230ddc38a490f89822442481c40d086521ee264887a88630e7c24482568817134c20584ad16d610c2480c46d15a51eb61de87ac91d72b2c59341478062051a391c2170e45234e07e80fb0c0922d62fc8348915f26140c848ab964a178a44ac1fb03fa0704097487f9446083c515487389aa2cb22efc1e10bbd2136455837b11d512ae00c827d095600f2417c143028a11b45d3482b858a0a122b6c1110a560c1c1f2882b0ada08640798485090e2eb22b6c1c5022215b2415c3bb077e0f8a414c43f173911f627483d508fa0d4240dc0d101ae042c16848098bc60a6a402c1c10b9d1fde0bc817513d506560ca834e821b04340e082368e63088411387308abb167c2ae857c8dcb085c37240d38106034a2b3c0270acd0f4e2f1829e80ff0f4c03f47ed87ba04441d047df843603b23d5c3cb0f551f4e28b82548e9b042c5c44727895e12f40fd472383ae094a37ec72d17f20172049c55501251bee10d86e588da2fc22d4c11107c9168e25d84ad03f10a4603382908af7086412b456982120292222c2a502310e662958bd4825f04bc0aa430f80ea0e62148c1a5168904b6148891d025a0c3c497412d858204b44948291123a0d54222412d825a24da2b1c07512fd152e17f839d05b90df602a829a85bf03f41be412d8b52002423a800910e6249c096892100ce09b44988265125a003449982e105be24d41f982ad061a16942d18bed0aa60d7c46380f712560e1437c891e89470afc08c430f86ae0c3a222c0c3126910ee09a816e85770aec08c4437821a02c21ccc2bd12f22af21bec2e515850d7e07d81a30aa506861368aba825b06740cf81a1034a2494491812d12710c4e17f8398861f24d416fc0c312510a4605b892884bb10ec21b41f38436010c079418386961c543f2415180ba1d1c14885da82631d3c41541218dfa088439340e58e4608843a640cd8446089c37d408f84461bf203fc3bb019901e6007813112ba0a32001c00300f2030c222886880f3000c42e401b86be2212001c079098e132c0ec81d7000607a4105801b004202cc01b80a3017e208415280db011e03e424888d700d20fcc2cf8579096a047418988cf05c225f4469401b8922075c263800303d2082c3ff817100361f6428788d700fe208405c87ed011d01fe01d854d096a152c25180e3002a0184263820b099603e42df859f07d2023c1c182bf054a233c171830e8037075c00181e90a1e076442b801f06fa02ac03f808e8007054400d80030a220764236807f003e2e3c0cc401b8046069a001c4910a1e102436a8491017a000c404880c800702f426381d702a2082c0f781f302e21114419857b11d203e403d80e50306062c42b85630ad222bc44282a5096a0484107801b0006213412e86e5121601a40d5894705be2452372c4891326245c22e8902888b124440441a78992116a0a8c17102a2069c44d888f017a02dc3fb881b0c7a0d5c3e988950582215a0d3c0c3111d05460a880b9034e02dc36a41a78a1e1024201831b021e1f0a0a8c17102a2069c22280c3104218f405f80c30ffd) (q (ReplayFast.packedGroup 6 0x2c541c740d581aa0424085834e8e7b22cc39e478395c61d1a3bcc779075a1e0a38ec4d109aa1c72454cb23180d1bd65e0899682cb145c0b2465986c21962296ca5b115214b2215c40d0855089e11382230de925ee4bd899d15060aac540499d85520ab454348ff81e6012c02880d890df016c47f4277897a09da3dcc50110dd1eae2c280f28f4b1eac3dc477b9806064a37bc77b133a1e921c8c39104461bda4cec27b0f211dee13d877a922714045d2477f875e0ecc3bf441f8986107a3d8cb5306991eae3d583c70f611ee63d587b891ef11ac14c48a984f62962450c42908a921ee0d9851305311d962358415053110c63958430819303243b2487380120a7a425c3c715f5181e11781508b57181c4d64277897609da27ec5b510162bc224ec13b019d115e27e85aa885b016c5ac441d898a10b428d827b083a127422b48278a020eec43d40a1850602843e747298e5214cc39c473d954a191a36ccae309d60edc1e88a99116a0c0416b86d9001a034238cc4eb1531133e26884cf0e790dce1b986a48dc3134c27946df90ae066a219c41108e610ca368c4c911ee1ae64ba80948d331f0c5fb805c8caf140c4ce44b189622614495838e8c8b145c28a88a08bbf0da41b186b88a5b195c14b864489eb215c2ff819a86e71ab41b984d509e617942c18913137d0abe27985ed0a5a0a5c15743f186c60d9c368437386e60fc436483b5184d0fc636483f106e625d426a8bfb0d6d0fc6364837309aa11941d3c70716590dce35683a709ea0dcc26a84f30be2153c2ef869908ce2e6c43983f10dc1177e26a8465081e2acc1b3866e89eb13d40158c310d9113d61d386ad0bbe13d426a8465104e1c6443945df8bbe13d627a8670874f0e9c1b983a718520d7404e8983058e30b21d3c4ef04161b7c1bb83bd005630bc43983a717c62a4c3c043a789aa13cc2f385c30bca13040f083a68dbf1b243568c2b09aa13cc2f28aab182a308460a809d09aa13cc2f28aab10962e8413c83790c561f3c36383250dbe2cbc45485bb054e1b021b9c373185930c61bb84d508ca212c43982790fc22e5a617c4650d9130b61b486b6985330a4615cb0f184d30a61b38788984f119443945df89aa13cc2f384c1081e212c13c862b064a177a5d0c4d51096148413c87ce960f2e8425f43a7881e107458383a691970cb45e588ca984b238c5ce84928133028404c87c89847238c0ac8b9d0f15302e1e08451181530863768b2f0dc1307e1d98a90983b04ec3334c1b88ce19f260ac4ff0be50eae1d5864897e7080c5f94bb9842e2ee23e6c3670f9901e60928078974312c45d0400b801a002a283c50b0a0e12521afc4c10c61060e033835e80f3001c03c41818302060a5fdc84f0d852e5e31383af0d892e3e5c782d700b21f945cb4ba1897a2fec5d0470386d21c0a143c3bf050e020c0774bab813a0f043ef47818f02193234cc3670d312676459899d154b0ebc3b943ab8756192a4eecaa50c9d0ed631383b50d85090617c82fb0481266e4ee89d906b2266a5b7c4d509a21c823d0c21708da2eac054412186c61e82047c08f0241262660a87768a63262429848d58a5623523d5c3cd0f551cf63d3836d0f711c7638e836d0e1d1c1e5b786c68e0b088439e43b18e0e0ec43824c198ca60ed43be4c178e660ed431d4c15876a1932609c705076a18d2168c3b705a1303e5d5819285a312b41684c0b8fb60252603cb8f0fa91a06233868097f70f443c7834e97db01c40cb4781875e1e02492c3b712492f8e11c80cd14b913d60b184f497ab08cc27583bd15c60ddc37e42d189720f441688a98979f086c43d420f841e29122dec2a30b7a0d425e6c1cf042e095a58fc029163d08ce119847b10b52ece5de8602959f2b3c1e28be2849b093428c45d986420c6c2ec422b85020de2057c203045602bc0fb47a186ce1e825d6c68b06da2d8a5d5c577032d2ea61e583f695df105404b4ae389d608d45714a4387ee290c5774ba5876e14625ccc1bb102a064a393c727025d2e5e46582ff171d05a6007816891db031401088ec971f0cb41dc8b89924a020c18b4719918a0ecc337431f8996140419684be86330c6418f805c83f31c640fc4b7f805202925bbc23300b92dce0018682808b00140228a2696d72b142204147865a051a444c08301ad210e1e688888ec7211c18388e6815b07940564753845a2dda0a3c4cb0a02051a3a8c22b00b91cc63a98642894f129c3a8470386c61d8a1e4c3c910851bce38187310de51c0e11082230e052cfe1ed89050212232a4b8c4cb12e111860b1846096232a9c1a54a93877a2a4a3a9c3af0ea51d5632183b30ea92bce37c80d915c70f5c1a74ad381b203ba488c279130507fe0ff828890131a5c0fe4449964a2022015c3c10892244404e837713061024201802b011a283246ac3d704ae076c46a4ac38742115246acae50e8e2e92422c4d3165901be0378b4e82bb04ec47281cb02b9184608986108db30f445d08bb30691123e46a86d9169d01fe10c83bb07a2212403f8c05091e0c8418d872b1089129e1da864280ff0f4425384a100fe1f0248bc22d122d2aa60b78985037a0e3a067c893019e172a3b5c21704b51d863b08ba90ed52a661e8835095270f442014a8b8432096a52bc3270bbd27364e68a0b07de281a52ac0a9074a2d9a3e7c3b90f9d) (ReplayFast.packedGroup 6 0xabe60d82af0c2d102e10980e517aa027a013c0270b9903b626084f7152203b42f342af94861a2a109c45104260abc35d437785321d9425c841315390abe1098451055e0da43ae42af81ca114458d83bd04260d74037840b16f5084e072845108d6084c1bb82af04f20a643b284130f1a1e543ae82970f9a0eac3c342af96360aba1bbc21301ca11441bb8b1b04f20abe3ca82af0eb90dde2358299097227fa109cb1b09e217bc29b85ed0a5e1144037837704261ca21bbcb1b01ca0ef4228806f06ee13c4205c5e5155617b429786410e510fc61bb82428757025c3e740ed8efe0eaa072c6c301ca027c27780ed13ce0e9e36c865681db0d8c07680e508de13dc2f385e50b5a16cc193887504f2114414c86b70d961ec420540e581ca0fc458d806f01ca13cc2f785370d5a1b3c109c6c71752189a072cb1b00de039427985e51556084c1d387730dae210c21c43a786ba0edc1d386410873114438443a788a21c0a109c36301cb2c6c072806f0d5a13c42f28aab0d8a210c36740e5874e2c6c03780e510aa031c1da84f10bce161c59386ad0d9e088c109845911e903960378439074e145c03786ad0efa03941e28b05080910e658d8439182e277460c84730ed910e613c84f10bce16b443a43a781da1abc5c9892c81db114407684ef0ebe10e2076c3a7013e1b6425980ed09a6123a259c4ef0cae0ec21d3c451074d123e39e8b2c874f0e9c54d8439099e2eb4596443995360ec65658a90874f2c6c03784ef074e195c1d880ed16590ec62778657120e23fa1d3c46b09920874489430980b62c0a04cc4b901322f9a16dc4b909662572037c45100dd094e101872280df027c037816d91ce0256116848714a901be277809502da075c0374243980e1f543f08267171d01be04f806f0486094c223820308d60b6c0b68309049e17fc1d3430987622fc412a8a93043e0c22129c243153205b2121c06f09de1d7c03780ed00de0d740b6870311320ea4487416d89de025404f825300de027c0b6824306ba0ec416d8949180e2a4c48743b186ce0da43b4430996aa17dc23987a485b72a9434542438406090a0b6c09f02da07d610c81f082db13bc037875f013e01bc1ae820303e2145c204840311da0be430186e3160a2152037c09f00de245c03780af89de0252037c44702da027c285809f02da01bc54c820308d60ec414c84390922121c05785a303ea093c5f882db07ba0c24420406f82da075c0b6809f0a1601bc58d8a9b11d50e9e12a851505322f242d1406f874e123c0b6806f013e11ac35781d30532142c0aa8491097612b405785a3015a07f4068821f0172101c1e2860515a6194a285c48711cd123e0b683b183b62ab20c0cb5f0ec905b622384ef02da0ec404f818104a7080c3b5424392660ef41bb87ad0f760be42ec86e317621f820c0c09f17e605b404f846b074e096c0c082430d1202d628584c911ee191425c84bb016a2252121c46b095a1a2447b4181813e05b41d3894904b6145c49985d908d6094c2478243180e06041ee85808bb30ddc3d687bb180e2f6a2c0cb5b149a259c5228a73138e29ec031819f05d6040c2c0425382d62ad43c54173817e1eaa0b6c4ef013e05b41d3821904a602520b6c09f02da11bc10b819304061abc1d2872282db13bc04f83a70d5e05b423585d907062fcc24781730c2e1b4426488f7097212cc25d84ad112a180c569c0b3102d1b462358689960a1a22143c3bf050e2b4a2ecc46b0da20a6425984ad099212e404f84bb074e225452a825b0452145c05c85d908111b4604f8bf30da1295610182588da311ac37a8aac8bef13042fb46bd845a09521d3c203013f13bc04f83a706e60ec610c8c0a874f1af404f837304321324277846b0d5e1ee41d386d101510e9e1d384470d7a0ec45b2871c874f027c27783a70436302c1b983a70d5e29521d3c09f06e60e9c10c8afa894b12940b54afb89de302a1d3c6bd09aa2b2c1d341e189aa13cc2f3858703c219aa559c4ef137d1af604f84ef0d7a08641b946d1937e12940b746bd88d61b4204fc09f0d861af404f86af06e6295456546bd813e0d8c1da8a9088630c6c218436d86da307a04fc451013e0dcc42b849a813f027c5598acb088e1af42688b0f16592ace04f8acb09ee179c5878aa789821102552c3710d01027e228809e953312443dd409f877a1eec1bb8321155a00dc04f820c8dc7100c5b082588d7b1af41b886e295270da439847b1878a2bea3bfc77f08811bce38887b08d770d9c35d408f8de60a5c0474a478a2e066a35dc3690d7528065008a2b02b6291a2e6c77b0b9a014c0b749bf88a20252344c5ff17862ab2247cb4f1782123a194c46716c60ca434448ff98321a4c59340ed8d020dbc5b1402981da03cc01488fe826f12fc09b8aa6935b08d45bb456b8ad626e24cecad703ba05423f7c51509260c7422a421585f60be41cf41e183c2085234cc46d0d311c7638e8a9089bf137c0a787ef11c91e1627f813515511c965dd8aa888ff08bc23f471d8e3a2cb232ac46d00a607440de8c0e875f19441d7878486570c9c195865489c304ec20f4319845e08c418c894089bb138426e872480ef01dc191469b8c3e0ecc34d47e5852e1dc23b0cb8905ae2db402c87e506991bde37b876092e714543e48298927f24fc4b9812c92df25bc20248b3956a))))) (q (q (q (ReplayFast.packedGroup 6 0x175e1d48503159e147a2e8c3611105173643389ba87cf200c47883e68b7b0ef45f443018982114422383010d022e1a270c4e1136516b61e5895b02f90b7616e80ca86b7130c1ad456d8b7215b21eec38507b914ee58f814089a31bac33a439f888e2f021cac11110050b7e239846505bd09d613a8722860313cc5bd84d10edd09d65b3820a84e704fc09e8010841f1144235818d05322c142ff8492831b03ac08a8492830b0e8427f846b099214ec007800d04ce09d4139845105320c0422782ff070e24241ce839507b60f4403787db031a1f0c0c2839f0466205410780bd01861f3c3af88170c4d083e0fb80b904861d7c52e820f138d0e7e27f81e7097e14940758492860311ac14c85ad027a114429d8273001a0e7c1808985090e0b640378b93030e26e402887ca8a7714ec16b45ad8a82242429dcb6d06020e7a26fcc1d0d61084641484de81cb027401582110df600ac04e852108ca0392108c41b158a08441ae87d50a420392108c41b158a16b429d40e58422039454845ad827619aa224c7af029e1c5a14dc4490535168e0298051046d164621e880a82572dc409545819476056c50c450b8bc616f2270c9b11369137e575880515e1135656b87a8899f014c02882371721131602985d0897725b450c817914a512ce48f8b9d15d50bce17982f114dd12c62da880b06a1126614f8a6c891f263c4c582a71319117e4c082a11016255216dc4ad05b5116649f888d054e10ee4a789c1129e20944bb4439927e205c154888c882b11bc20a813d053104d6095813488630f2c209407988d62f2403c815488271364584860d0a6500c61968501099600c459e433d867a183a205c02301722022097c15516e204ba1f8c4bd0de50d6e26286d2824b04941ad43b5827619a21d3c2170d790e8e27384c70e4e07da1cdc51504b50e263b183df108d0dde20d8758826b04d43bd436d8fca1efa1adc7670f8e124a18cc05700b21202145c02505150b46007894c850f0b44277841b050e028419381d70af608bc118835b09d2149c18c845486b711b40eb8151176a049c5544287814204e4367828716f50ca620d832782860282192c46909c10c6e2a88bee85bf1fc440785c085a31a9426a82af842604e427982878bce170c4494213805e084c3644027804e1252109c21308ca091e58785910d8d084e14382af0426119436784ff0d9e13ac1238b9710890a1e1578465050e243a157c2af0c4e1b0c363846506d90abe10984ef055e0b441d38c1885a31b0c2328712855f0ed4232890e850f0fc45cb424789960cb41688b06842702841b9421189822bb424c881e83e3103426f4133826612c20f0c3b91195075627f8970821b230c4a340ff80d20b7a076c1d70f41011610d8044818f03fc59c40b589b20752050c0b50142245c01780b5014213bc063846d03ae1b742bd8231045e1d1c0a8831909d21152063c02f014203b410c8ac509a61a94596870703c2031c1d140ed805e02d4050807f89de01fc10c88d503e101fe086807f01da08c42c2828683e308644248321086103b61d080ec82bf08b45b340a181422e4c24d410d842e043423b88d50c021152086c1d708da25044cb831b063a1cac56140a189a60282076c39f07aa0f5c57287ef04ad02860508ab10cd503961ae8910816b1b3c05a81d7042e07c4054815f16f6179c2c382110d4902d636780a10cd62dec2f385c317e902be2778454814300bc364409f970a1b0a04ccb2510b1025e221839a80df086c413402f888e11440578097005e13fc2f986af0436215c496402f88d6025c05a802f01320a62017c0b5050600bc04b809f015e13ac2778c0b014208cc0b5806f08d61324076835d0e2a12e425e80e481db02d404b802f013e02bc27584ef1816028456585211521039604e823309d613fc09b84bf067e10ec4ce8991021a07bc06240a1801602843e48973063e09fc34b40b5805e13bc3af8707076102be0578096805f00bc4ba8096805f00bc0158096805f025c23580b5013e13ac57180e50d5e08cc1df84ff179e01bc017829902aa25bc25d80ed06ba1bf2076c4f70bce130407684eb0e5a08cc571805d0dfa02ec10f8599117a07244cb40ed98360d6c220402f812e02d41df84c908d6027c2758ae301ca1cb411984ff179e01bc260827915ba036401785e103be017437e835d09ee179c2d68329088203b4268877881db13dc2f385ad06521754596835b0ef210442eb80ed08e2216c4cb821f039222f2076c45f07120c9c3b940e587a21f0205acab3012f091c205809f01ca084c235809709d603b41218bf10696221c05a4097812e091e228840b0d75025e2058213013e08cc07284f70be2153c2f785370bce16dc23184eb00de119c157832506961d9414c816f02aa12ec20980bb0756025c10f86450326072412387370c7627dc39a434b850609fc19f834a864b118c072832506ed0d2e27584ff09921a5c21184be864b027c072821308a2102c12184eb08c608cc03784f70bde14dc2f8854f08ce0abc21c851704fe0a0c2f285b309fe1a5c1a5832508b21924325864f1096190a22cc09f00de13ac27b85ef0a6e17c42a78467055e090c27f8463046610e428b827f05061a5c1a58343013e13ac06a8b93102d10ee0288aac8697132425f8aef069510e614184ff09921f6c3bd83410875) (ReplayFast.packedGroup 6 0x34447889106a6021c51782f70b420a8413784171766162a035c07d01ba0e342be88a31269017e0cf8000809f0af416480f6808f1244242818280030034518800105d228bc1708a3305da28e415e85908077034c0624001807628e402f8a2b009e28dc069803f008e00040d488f1021e0312023c06900ce020a000ca37007628e4183805f145603ec0278a3501a6261c01f85570aa614fc2b8800112ae007c04980db01ba011c4e28171021601740dc806b1449024e07d85530ae205a42cf8083944a1224519400181f6034c4c380e3000205a4041403b8126255c00080d3130e038c030805f145606c407d8ba30a8e03ac08c803a8127024c516805f145606c40278a35146e00fc4478891020628cc17c849f125e0b0c10d846d15820c8a081c0fb007e01a41f9857f01b6197a049c05f145603ec0d880d3130e024c065895700c221945d140cb854a215a049c04f146a017c515809300d20184519858912ad024e0068a3101f606c413080d3130e0cec00e8b450b2e09f202fca37007e017c2e38a3880bf28dc088803f00be0be4401800d14621174511405f8002255c0278a35146628dc069898700be28bc0498a2d023a097a049c2c70029017e181805e809f0b3402780158002005202fc00d007e16e40888803107d013e51b82cd007e2c32000c0d3130e038c000404b80c2005642b8956801b034c4c38015139e00344ab80e300960002006c00d05fe013a006c04f002a034c5c9858500be0fe400687de80bf16145c9804f01a61d343ef83bb05b1013e00a804f094628ba027c19f146d012e15d804a802b034c00a8957003e045c0278a2d0572024a027c25d01b6045c13682fd00be27140658a370206034c4c3807d146a15f42ad804f05b9045e0658a3701ef058451a40cb802a255c00f8bb1145a00544ab803f0092036c4e780d3130e28d402f89c500fa15f42aa80f70aba28cc065810f0341017e51a805f146e0e7408b89a106ae098a08ec5970b4e047208bc05f034a28da02fc19d146628d41f581c5139e03f403481170af212d402f81aa84bb00545c98956838b00544ab80db172506760068a3705ea28d416b826d02c30d4c517400d873a042c2a5800d01b1005651a80d3130e00544e7806101c605840008a37033a27141ce83e1145a0cec0d289a116960fa43a641a5873a24c20cec9cf02c228dc069898701c6000451a81a1021e032c2aa81a4819715d4065416181a6261c51a80e300020d4c0ce411993da05e45128491000103861de82848127099c4528ad880bf0aac2228a2e800328cc03280d3130e00540708a3500be28b4156833b0ac212ac2a480010125017e0708a35146601940698987002a00fc0b08265023228c4170803d00be153415284b50622009429c83eb17a628da08cc161057204620b0c0e1146a28cc0698987002a28bc15582e300bd03fe171816081c328cc03280d3130e00540708a2f057e046451882e1007a15142a68551096a0c440e282b501fd07161f482bf023228c45198a2d118e0e140e280ff81fe28da0e2c5b506061fb41ef40e19466034c4c3801505c603845168161854e017a070c03f058a2ab2025ca2f05ea00fc447889101c20b245908323146e05844ab801f00960a3c5c940e1945e271417a80d3007e0b245908323146e0ffc0708957003e283402441a581a6261c06e807d146a15f40d28a2c819700fc58982f5019628945f581b710fd032e069898700fa03dc2b780cb070a00fc58981c514720974131cad9145d097607b82f1052107160dc81c5144a05a451541a584ce009416188b08343034c41a419d834228ba0b4c067181905861f489cf05de034c4c3803f01fa0184071857f033a2c4c0838359134103860698987002a0bbc1f4807d020603844e78061124216fc2bf857302e2067459a80cb070a058416a81691445067e1a983590bc628d20c1ca39034a289206fc44f0509034e069803f12d1034e05f8a350582097451740838912289202fc06516ea00f201fc19f146a00fc0c180751466017c028806d12ae273c1f98263145a0b9406d80e301be261c4e2808301a628c41c282e10636231a172c06d12ae01d45198263145a067c51a89cf07e6060c02f8561062a1532131c26306fa28ba131c0751466273c0368957033e28d408e85a50a8e229c4c3825d86ae02cc4d0419f859a060c35b403f807e28dc03a8a3301ff0fbc4e7403f946e01b44ab89cf00ea28cc0c180ff04c601d451982e500e628940cf8a2304ba16942a3803f13da049c4c242639472098c03a8a330306069407f89ce84c701cc512425d830601d4519805f0619060e03a8a3300aa0a940c18a35055a0aac5168b95145d060e0c182a50b2228e403a8a3305ce017c039806d0172273c5128957134217840d280f916a1060e03a8a3300be28bc039806d05c628944ab89cf0bc2151c0c18a39034a17ca0c1c073144a01d451982e3139e01b44ab85e10a8a060c515854d096a15442a3805f062628dc12e8a3104c60e141f183e9159909760398a25139e060c515805f111e224412e8a23033e17ce5d180f90bc702e44d0431380da255c03a8a33139e17842a684b505c6017c608425d92560c4c12e85988bc3229c05f89868107036c06f89c5010622ea2e7c4e315e2173c1c745d98a821a1419b45598ab223922c3c5870e7d)) (q (ReplayFast.packedGroup 6 0x113c08189f915ea012c0d286c7079622040a18097035210340d883650356053c332862317ca11a41d9841e83631d541928668835728fc4f785b5113e0ed20d4c6a90eae053c14b8365147616d451f40d388a6113c08189f915922bd436086ab0dda0a5c0a781f101a619da081c9f90d95025e48f88e304b1012e5648af502060edc3e98823012e012a0d2caf504322df412d8073009506860028bbe8083171c12b402b805621140208465007e1b220cec465108901061b386c6805701040ce802b12ea177a015c041005606760ce819f89a60aba0cec19d06d21cc42288780833b0d741218041033a00fc4c4419d808202ec2818213183204e4207890c80830104314804106ba090c38340418e0e0ea41ae819d013a083413c84d30c1201041b48756833b0d9c383822b06f2134c13c86090f11060e3a3805d071e06dc249416987de26ba0b0c2b10b5d05362368142827f2d5c16b40ff8ab21e7a02cc05901fd04f6269884e823302ec579411189a61372087c2c709e9041e10d869881ff016c1204019803203fa081c37f106e102420182cb08ea23b400288fc81fb121426a835081af1edc38f40d38e46247c00040c9840a0e9a063c2350f8502ee1db86e707a2100c1e88851063a0dfc22a803f889e00fc366404f889e26fa01fc4c908d600fc489804f04320dcc05d86e70e320c843c140bb809e13bc35c404f805e1324235803f1226013c2238451017604f409f821706e61b6406386ad01a61b3a063cb1b018e2dec48785e70bca27742ea8aab1376175a063cc190e062c9a05dc447009e13bc01f83b701760dcc36c80c708060d740818acb1636111c26084f10bce17b429780c918321102064cb2d0a662772063c03f01760dcc36c8447009e13041e28b1b09e6179c2f28aab018e11042338693123217a2063cc190a3e277205dc451088e013c01f80bb078a0f4458d85df09e2031c2f28c1913ba2aac28f40bb807e0edc01786850a8202ec49284af009e111c2028403116a25bc248835d163624cc27885ed0a5e032448386ce81933064609843313b9031e3678b790d46119c48c40bb807e0edc5b689930809013e01f832d13fe0106214802e807f010401f846b089e111c0278429030e03ac0c6811508b61bd420284071602145c06180b91016096c05d84eb03fa09dc20540bb86e6005600a8792809f113c0278485007e083c2568351137e11ac223804101fa2c1423a8021000a00bc42b80bb0186035c35f84390ca102ee0178793007e035c08e81310cba29fa027c44f005e010442b803f080a1eec2038849017e030c02785fb15ba01445738079826218c2027c03f080a101c06180b90a12111c227802f0f2611ac2648299097212b416d8b5d002b005400040418c0200fe2358169089e1144223803f02220f5c18c8b6700820ff4249818303390106227803f07ae26fc1c38111008205a45b384470632043c02884510b6a058423584c9009e124c5608079030e00ba03cc3af0f2627ac39d89a500f20db414b80c880f327a41228a8c809f113c01f83d7088e0c64087810b00ae11442da8161070e12440c1879308120ef403c875b052e27a454f8a3d139626dc4cc8069029a053c063403f807e2f5c0b48bdb1282111c235819f0306113c3c98451009d00fe2238451089e05a423584c909fe0f5414787c3020e124c23d87470a4a14ac5e6803f0232145c20487bb09fe16d41c384c9025e02ec09981e503422e4c0c841a1885209dc1394119899211ac0b484930a4a13fc147846b17261c940cb403f86e6082c5ce803f002a1e4a083c169089e13fc223845109920c841fd810712020dcc385820b02321e4c0a78000833f2f5c5ed849282d3113c36681a5088e06a40d08169033d06a622381a5075205841e283730bd206a458d8693165906a601781a50a12132427586850a8225843f541a5834206941b98447005e11ac26484ff07aa0f5c6028107046613ac204805d102a06a42cc8183092506a62a0868501b202ec10e84bd0d2e249c5bf41a5888e00bc235889703420f541eb8169034a0c844cb84090a56030c12c41a58e8e1cac02e88e7038d0686228802f0886061a0cfc46b0a2e0fec12b800d0925067602787928307114408a802e82d30f541eb8ae482c311c40a9846b08a206340174153889e1b3208ec4730de1046622381178ff2055a083c3d704661a82081c9bf08a2129c180875a81fb177415982710531013e0e483c5009e104c3cb404f809e1dc207bc4590ca1037640b843b055a24fa069c223047611cc23286cb088e1b22062cabd0dd9024e26888788107231403ec66f0226137a035c33d165d017e089874509ee087c46e85ee809f148c397404b88a600dc0028021086e0312023c2b70d3d00ee0ac84e902a500761518b25170500560a7870a800300044e7400d860e0e62000c00100760052000c001007628cc1f78069001a28c417580d3130e0a9402f8a2f008e28b400e8261061a169c15f8597166e28d2023c05f057228ba01dc03b0592000407e80d3130e011c0258957078e1712025c0010096067c5174047801a28c45828a2d04c2000417582d3008d012e01f888f1122168400484ed0b3a0124409888a808f011c0068a3100020bac07e804b174500ee000804f146a034c4c3800d146200045828a2d00d6271401d8107078a) (q (ReplayFast.packedGroup 6 0xc741e78601064e145c46a894081d3098410940af815e022e1d0847708fe13a410983271656085c23681d712822fb40e3406f80de022c07680e90dca03dc2928147042503de01580bb0d8e01bc473828701da02ec58b808b09a613c42f7853704860f141fa830b0926118c59340e981160f1403780bb0e0e03a40af828709a614c436384f10bde2d9c29b852b148103b60458243011601bc1dd821907b215ec12d872b064e02f40f940e980de0c9a045c847050e1b24037c08b0061005626984c1002a119c208866514ae19b202fc0c30815013e01f805b02a60dcc37086c70bca16cc027802b09d61144223805f00de1b2c0748c1500bf1ab402f862681d31adc3618b4d0ba1013e01f805b089e013c22380e90f2603b437840e9963217c42a780e90d8d03b626b86c70c621ad408e893881d3081436786ad08e62eda073c64b0796194a06bc3db1321031e42d80c7092502d61b280b480b7035c074805b03ca094a02dc46f03ae039c249805b073d03a623781d701ce124c02d804f042e0154024cc0f130a001c02481c481cf114402d804f03ae085c01f846f01da105426280e700aa05bc60740e788a2075c10b803f08de0c8c5b380711661035e074894101da1054073803f08a2035a076c05b009e10a4497849a81d32d9c02d844701ce10b41c540e780b6075c10b846f0152065c027857716162d9a045c45100de11bc26482170a02146402d81d7011626e407680e90455022e10b86e500de2d9c32a808a81af13140b7405b80f2016c227827480b7039c237803f08a2016c10b80d70852043a06bc1d709922adc20a816f01ad03a60eb856b0151039e26486e5045e114455b81d70116035e42b89b881170e945958180810f0f1c0f640158ce6119c2778845007e1b1c38383b30c5e00544df4081982a005203cc15f0061013607d81a3024500ee11984eb00ba05443b1854280630054228803f089e1d7c38383b10d9900562288081089e0074006846b007e111c22f8abf0076035c0438685006203f4249812508f6163c026808b0252039c2c2818715ae0d3c10f801500f202f437c8983087218a41af80e9168e18fc55c861e81d300fc314802b076101e62c281fd016624c44c1848f00f21d3c015851d0c2d039e061840b002b0dcc00a408b80460502026c5210099021e2358447001a117c55f803b01ae0204227801d007e00bc14c8765010e0eac07e84930ece02e406189450029021e25c8a9c80770034227808100761614223846b08be2284017803f0eb61e4c34886c7052e0d9425d403b868a1f6c27f801d0992108c19f844f007e111c450802f0f26003455f846b08be02041a5820b16ba08744598001007623bc026814f052e19ec2c28a4b04be258a01dc447062e1f14043803b0ada083a040c01d001a11ac01f8487157e150c341838f06a20f7c0db83b9065a2fc418b821d01ce08dc315834b173d013634088450eb5007623584e9001a114422f84eb06e6138c257803f157e00741dc83170f8a021c2948c230077082c3c9800100760a5c0a78700807726a44f0870a803b003423584e9095a114422f84eb09c6082c1b9803f041e13a4271879309d614945ce875b00020a5c11d8a6e801b00341408283007e13fc2648447089e108c450801d095e12f4196805b094a04dc0ac88e70712121c499401d803a111c227800d0502228401787930d3e11ac0ea8283009a00ec04080d50d7e04143284081801a0074211820f0bfe149c12c825701862e0201dc00d084611ac0ea827f17e200ec04087c50a4a083a040c46b1386093c0c2403b84fe07841dc831f0bb6022c5a4881a803b11ac0ea800d089e0a0422388a1005e132413f803f050601341a383430ec22284556888900b6129427f81db17e600ec05e81f100022b5c11d8662801b11ac0ea800d07720cb43e78b8911722e3a006c18d090a063423c856508d60ac4118845115ca13fc0b28447099208b400e81d501aa113c0068823017a111c06b846b007e208c04082990eca12e40618a9c810304443148adf055e03dc35f400d856208b4223803f08d6113c08884ff02ca13240ea80d50fb60934006808081af0cbc07440818c52191456f82af00f1003627f82b1099211ac126822d088e063423c803f0462113c0888c2503aa18a42288165003a003404080bf055e1afc00085ab06ca035a158c451031a00fc0b2834f15ae061c01b80210c8a278a0b2c18d095e149c243825904ae02f40b242af805623aa0c6c18d089e109401786cc831b11ac228818d11ed016e02b805b045e11ec41642a586e21dd2151c14304250a461b5841c84fb0c1c29585a884f30f541f34277886a115c49e427386f6012a138c04b09f60962137c10902162412136c3d709f6101a04bc857012d07b635381ed0db5099e19187a912a109960ad8a4a84c70284130c15f0285097e0ba817913e909760e288d084870f641ed8ae484831ecc0a7871a847711241e380d68457111c5e8422986fe012a102c7390c9e25f43ca40db81b6084a0f8c83b0c3d07961148750838f08c40eb846d0c0d07165d3819a802b082c00a41b99496296c12289d883631ffc4008518835708340128b108353131c27f84e30a15069650c8a15054e28720a6c14f0cf1040e494819a81a7109c0a6404b8412012a04bc19b004624a2025c0d308a6) (ReplayFast.packedGroup 6 0x32c50982a9142d032e15582ad1421006e00d809d86fe02ec27184ff004603ac20483bd013a21aa00dc01b09c60dfc564849104da1cb43e1401b89c6006c0c880c10196036c1bf840281b702ec1eb82788197006c060837f17f1006e06580d8802f001c0028009002e079c19b801a81b3114c35b40c18a26291a04cc0e10811020604089be8007000c04c40b3800607fa057c003026902ae00188aa8143000c241409d800604aa049c00305350246001812e8117000c3c2408780060f4a03fc0030f7101e6001810c80df000c49140658006196a031c003178d016600187ea8083000c2cd403d80062b5201ac003158100be00185188037000c25f4017800e002420c4003802e00f4020802f017a1acc35b803506ba000c23a80b710ae004c02c88770fa2006c40c87f510a6018c1f4836101c62d2a02cc511008202f4001850d10ae143c07986b303361324263821309a1010635b80350082235c02c88cf05522c1446640598082158c46b40418d6e00d415582ad119e0164466403d8006143449b4035805e01d416580eb0006143c26485110a1a215c01b819b004200f40618065110a1f9c01a8868807b143400185110336143c264887903621f6442e803581e62ff2017c017000614342494017807a00d405b80c3005e0b0447d801710660d6448a402f807a1434288802f0992050c0118615017a000c0e280b700da116c01a84a10952171c1008040805f00d41668017005e01bc0488035007a000c2648511098e143444282cb058223e4268819b032601b405b81bf10d220cc07c8359122a171c03f843f173101be01e801700cb030c0374017806a0b2c00b80aa806b000c288850d0d661b7c42b803d017a030c35b802f0a1e144426384cb01e600d4032807910a61f4444280e30cb101e601784c9098e1342032c0030fea1fec0bc812c806b131c33a402f80ca00bc0488079008200f401a80b7060e128425485c70402116c0e1805d021626f41094041806a00f405b80c30006144426380410e8101e635b8369007a000c26484c70186230422a86b3087e22140ad889a805f00f428784cb00f21adc06180bd101a00bc242840880f30b3401e80bd101a01941e284cb001a11c428785e905961024090406f817a2032032c06f059600f4061803d00de0194043808b00f2132c19d83ed0ee9022e05e880d07da1b1a043c4cb010e0fb41b18774810f0b1c479406f80ca132c01e86b7005e01bc0618079921621b4363406f80ea0bec1914065807a143c0618402807b00f403282c7119a0b3446d82c1119e0b2c46b850f0a22132c286885d07e61dd419d81b101660d5c4104065890a01942c888ce80cb235c35b8743054e233202cc4c9099609aa01ec4850a1e00f41668059119e10f42da840480b300f416686b711ae132426582a71056233201ec50f081100b615686b680372ffc44240178a1e0f3a001c003002e006c35b84c9098e132c3438691027a1a3200bc4c902e2050c00b817100361adc28784c90a22131c26584910bfe215c3ee87e30dee0ab410981730fcd005e248803902e200f4016801711ad00f60b8801b0a1e132426384cb08121c1c3af888502f62a44268401780ca006c263848702e200e4265838307d200b4037887911be005c17383110b4a151c06d803c805b006c26384cb0a1e132428880c101e60a1410984d10dee21f200dc07900b2080c00d851104aa1d4c42f85d3005a028403c80590406000c037402d805a069a03cc01b00f211340ac401b80b2143c16582cd079e000c0458093099201640018143090e143c16583cf059a0b0425084c704a202dc043838f0036031405584d111a621a2049c4c9099601bc46d82870a61022e10186d4810f016412880b705960b3405e80ab00ff20cc434890b113623a447c880d03d601a40d682e30a6901e60e9805980b206d40018ad080b3000c56884a1095206dc00181f900b101be26484c70286024a02ccb73098e082c26484cb028621e426884df17ca00345d780c5044a2322021c47512f500ae05f885702610036006804f005500be1b782a4801b0034383819d0d9100ae260800d0e0e1b842f3803116d50036015800d0dc2179c017823315c600a4396803f077e13fc10d8107051e000c02e8b1f008620ba017c03f01762b1437f8aa6805700fc10981390dc2179c2e188930d9100a627184eb0d9a00360068372803b12f43888b251795005642b81151371003602c805b00b200fc02c801500de003422380790c522b2c38e400d801a016200ac05900f20164017842500de01640178015099213fc01489710d0a0072014c06f00b200bc3428219002a132427f8513005214ec04e812a803b13fc09585d91071005602c803f099a00ac27885e700b200743838b27003a13ac274801480b301641188b67064d016619380af061601fc131808b00de03a4076821f0df22eac02c8707099a13a401584f10d8e17942dd8583010d016604580af01da028413180590a260362076c215039e15ea02cc22f00b22cac5da872a81b3022c074806f01b2028410c80ef1772063c076860704ad02be5b380af00aa1d1c4a040ed83160282074c8e1014102be04581cf0e56010c045821904b602f401980a1125203ca03fc07f011702bc045806f0d8a03a41438b6f005613c436385e70b6e27dc31640af815e)))) (q (q (ReplayFast.packedGroup 6 0x14f4333816308c2033c4f9817f039207bc01c87f709fa10bc0724031800605b422786b1000605b4227867f10b611c401484df0fe2170428284610ccd00a606f8738802f020422786c8801b1ab436586a502ba19aa005c003002e037c018800d0052121c005822d04e21152005c00b09fe00a40508017043900a627f801b01be005c018800d10b6002c473821d01022b14020821f007600f426f88c5005201f424b82490ce2161c2c6403d82861adc275883d040e0a1450384b100ba280a01dc01b002e00c4006885b11ce020401d8ac5043e130c01485fc80771c1c314837b115100a633784df04d22312006c0170062037c00d845301b6003406c802910b6239c2fe821f017603fc04e4029802e002c27f80a1012a0872005c01700620ea4014845300160032014c513002e08cc275801b0052216c4738351046a00ec2ed803d01c201cc249403d803607743a4403b80362b5c01d4029890e121400b84eb007a037c018845509f622cc00d8029017200d411a852b00860e5c03c402981be005c018802908a9010e0a18b69005620ec30d88c5139900f606f8017006213ac57c8454806b08cc06f84ff09f60e8a014c01b107a0f0a00bc029002e000a019c637029e198200bc0810466013c06f801b09fe114c35b883d040e0d6c564835d002e1b1406a8091017200ac0fe864f0c96193432381df078e10aa00bcb930066176c01a80750066014400b804f040e2b24119846d01be13fc06380b9074614ac45a82d7001e0b444574035907a013c28b845308da006c1e18017012d00ce27585db046600d200bc1d909d6176c4d680d70f8500562298594801703642fe40038102138c00d800b000613fc06f844f002a005c2678453006d00560408aff01020dec04084e30006006c00a8b9104de241456b80df08a613f42278aad0065005604080770016168c2298003002a0cc437c8aad09c6037c22984fd089e00ce59d86b7003603f45c980bd030e00dc22c820d0196001c2898517092a231200ac077002a02f40e640158102002c2d184531559002e040804b06f60204025800b002a030c54540158006020427180d5003a113c005804b01be006c27f84fb07362aec02c848510ae0a1435b8707017e03b2005c081003a000c00d84ff03b612342438aeb046201bc1e18857006e00840d040038102114c0408003002a113c06f801b0d6e13f401e81430016014459f826f07b61e6c14283490196215c01b8021077601c2005c08109c600f402580df09fa0054227800b15d612143a381430d6e13fc01980b30086032c5f2822109bd002e04084e3007a012c0ca8015089e050c10880df000613f435b80490bb6006c2d182670306144c28a800b065a02342e682850196215c01080f100e30374462400b862e01e40058857006e0084513403d8102138c2ed803d00e22bac0428ae5100d021604084fb00e22bac271801b00ee02142d1839b1575021600d80df0102138c001844f050a1c1c00a8143096601c4578803d09fa1adc02485db04ce060c2898515010a02342e68857004203c40764085862e05cc03c407786f60202038c0150102113c06f81430092121c27d84b310ae000441d814d0d1d00f606f808109c6000c27e86b7002a01242ed844f0036014459f826f07b61e6c4a58707050a046c1a483bb0422050c5a785cd004203b2001c4e309fe000c09f4015802a00762298080802b005400d846d0092020427185db04ce01dc2628071137200f424285ce802b007404084e301be13fc051845300b2005200ec08109c6113c06f8c15065a0ee459f8079171a0d3400e831e80b302ac43040158102113c236804909c613fc04582d111c2215c09f8187007e005402c808500a2086c04685f8814711b40408941092607442e740858102113c47082d1050a006c38386b701be11b427184ff007e016410d808501d9022e0248857015202040c881d1090e173a024c08109c6176c22780df003613fc04588b302662aa419a8333065a11b40d48007024e059c383804915d624141ed8393011a041c2c980a303120a3424284530d6e03b622c80e98c8e193431a82770c9d012604084e30116006c4598aa902ce24742e7827d0fe6168c2368333027e0d2428b83bb090e0122072c9f512a605d44fe40e1898a2d0a06fc44b0101016e1d685c88037006c040402f842e075c02d846d16ce037c01788571665037e10b8096801b00343c840db801a1e4a06cc00d09a102ee006869a813b003458e4081801a1b32033c00d0e75017e22d805e80bb0a9c502404d80ce013201fc857022a0972006c03f001a013c565403f89de00fc006805d108a0204383405d848e00fe01f800c806b26b406b805c801b1b2400680e5033d003600686e10bce170c09c8892801b0034232809c801b0034109821b0069003619480d90176039400640bb8d5a1b3c11180ba81b3106c15140bb96f617c42a7879f0cd502960f482270e09027637f88448127113c3d9407f86c21ada01ac46d00fd006e1bf84530036037c00d83bd17b9006e27184ff00360b0441b84b108fa024a00dcac90096006c27f809d059611d405e8857000a02ec052848509162bc410e80348177138c08c409d88120efc20380bb013a006c2c28ac9017a25fc06d409d8036027422788c4813b027406580d881b710e406c40cb834a) (ReplayFast.packedGroup 6 0xc02180df053a01e45858029017a0054145802e802b00a405e801f002a0832014c043009612bc014801f0b2a06ca014c0df00aa01d403c80031616003c14e8043051600a4019402f806601bc017807f152e265454a8a5113ca25ac17180e3009900ce0198a89151e00e4542403380f62a1c0198a8280f700b401a8a8080f30174030804a80a3021403d870c806300c4028402f80de2e1403c400b80160202006c02f0019005600a8080805300bc0144085805e0292041c02f061101f61d1808080f700bc1134013805e004a03cc02f019901c601784de80df00bc1c8406b95d20202033cac9010101960178bc480c700bc57b4061840e020202ec4e70101016e272808080b300bc3564051805e1892027c02f0471012e0a48080809300bc33e40458702020201fc84d0101006e00d8400807b02042298081089e020401e837b017202fc42b89ab131e276c03d882b14c6259460085b0807b0204225803d00420a7c02a8978807b29ac0408a750066298c564844f02922f7c2fd84e700a2015404c83e5016229dc1aa89aa80770dfc04040318062000c3674031803a037c018802f0d8e00f4238817d0c1e1ab429b803a807b0204227803f08da1b1c5878045128600f2022c02f0616124c35681c90226092c01d403f805e1b1c35686c90d961844335403181020ef41ba8409000b0014040402f8102114c040844f005e1b0c040844b000600fc01782290d8e1c1c025835d00620204114802f0e0e0824025835d10ea16bc28d8421110219aa01fc02f013e1b22018c6e90dda13641e58030805f09cc040402794d229e401c8a708043020422582a0803f020422980810a2e144c01f844f003e05242578021004e0a24168810e803f020441e844f008a00fc28484f9003e00840598026803f02042258509097a021c0408341003e0ef400183dd000a0f1c0178811154200e45514045877a1b1a01fc0450102012400f83bd00060f741e0804b107a144c225844f08be050c1e3803f0102286c5108035000a287a024c081003e0ef400183dd107a144c225844f184609040a1866f0f6a27c2022c081009620f4225800c804f06cc0e688630042009c02185670a2e144c2488102804f02040d987e9004e011422980810292139c272801f15920f74025818700aa08fc15086c701022b2402589df011e00bc53640458102009c0e681b30a1213e40278064804f00740d985170a26008401384ad10f62b1c04b4027839a06cc01088630a2e144c28480af004d008601280210399010e227808080831204249403f89be19bc0628be501060f22018c031127500f601785ac80770f2c01783f680730a9c35b403585561ada019c2a90d6d00c614b86b6805f0d9435b401f87721b1200dc3b70d89005622780148027000c11e400580ea0c2c0018b0500160014225830f090a1244165847501d61adc42b80070012008400d804b002616f459d8a9d06461ea43cd8089139221bc21c863309c1004e1858b0500160014225830f090a124416580eb08ea001c00d804b02ae004c42b86b7089e00bc00f889d016e00c44d389d314a628a44af89a3023e2f9403082950526052c07c80a7165100c602580310ce6072c56d827b0e9500c639981cb0d29007e35b844f06c2007c399402f80960a5c017858106c21ccc0e5866c805f0a5c3ce8be513f9007e34a87a30276072c1bb89fa8037055c35b835d09f602e41bd837f0002006c4ea829704c9006e383844f0006006c39080930f461ef405a806b043e09643a5401b8e0e006c34a87a70e1e1dd409d8c090169006e49e827b02c100160b8800b089e000c2258491059611d40758857005e001c00280130042030431c85070fae006c0d58b05061e00a411c88570d6e007c383879b01a2207407440298d6e023c1c888ad0199007e1f48857140202dc2018be10202207400f89590b7e274200fc033013e283c0ad8a4e803711d400282cb06fe13ec1bd830f160a000400f802b17c2006a00fc2390d6e18cc2968032803708e43cd80d10056039c3198a5e8017139c2258491059611d400580eb10ae001c10381910c72052405c83a515d1002e010801f089e050c27381e90006112c242849105960c3c41b8207029202e400580570bea00a4062801b123607dc12c81bb09be20ec111863c8037000c05c81c100ae17d435b8021003e00140a1821f037a20ec00d8bbf177a1b1c16780c5006210c434e403188ca2af44188672805328144cf83591415006e068802b0c4218bc46282df0c39002e10384e7029202e41ae8837107a1adc00f8005000e050c0aa8ae903fa23645a08b4300c620ec00585eb03ea208c06883f100561b14195861900b61872005c021003e04242b4802b0c25000e0058acb0005002e040801b17160154229800b006e026c022401b810213fc00587d70436000c2318453089e00fc42b80970332121c0ec8aeb072a2bc2001c0030466020422984e30016037c27f801b08da086c60a8ae1040e2b2404880b9006a02b442b80bf0f31006e00d8081089e00a441e87768053006c0408029107a19b2014c0290396127200dc08108a61adc018801b089e0ce438382910d9100c600d86c6805300a4033800b122e000a014c0290d5a0324001402988a6113c06f8003046605b4014803109be050c0b5867f0d621fc42e085cb0a0a)) (q (ReplayFast.packedGroup 4 0x19401b800700ba2f640fe80bf0a261454079878f08da12340158b151076185a007c043000a0034168805d00bd00260dc8039003d001606f800d00ee01140218285000a00f40018015006e002414f804f001d005601e805516160a84007c051001d00464c6812d0032262a007ca590072296a006c00501be007401e800d004200945578014801b00f400e802f001e00b4018802900862f94038801b10e20034338400f830e15043428023001e0042016ca09006a00b4502869f1405006e1e283cd003500be00e80df000a00f401f8033005d00fe0218047007e0082023c1870046003c0a2403f800a215c0608408806700b401a8073155e00dc4398a60805300a402d804a8053019c37780290066014c00e804b00ba045a019c02902b200c602e804a805300040a78067009601743554021804a001401e8029002b00d4016804b00ba019c5308021085a0052014c067004a001401e80350096017406f80430bf6011c1428b0b007e06e4018402581be010c00e804b00ba00bc01484850b2220a401e8a6d007229942fd8025001e051444e402f803a124401e8073155e00dc532800900721262014ca7d003a019c42b8005092611b406988b715f9007e52c8a49048a275a00ac03514c20c141818a6702ee0fac3c6400f801e015403a807300da) (q (ReplayFast.packedGroup 2 0x215c007805d000201ac0fd87fd037612dc0f182a100fa22fc31c805310762ab4005803d00120122000c01500ca00340228083064600f442b800501722ab401b800717b200041508063017e07a4009805701ea04240158011133601a40208487004e0bcc0d7857f0a6a05a200ac00f001a011442b80050172) (ReplayFast.packedGroup 1 0x1700061b3c000800500b2037c35284db0c16157c48186ca800b037c4a1400180c2000c006803b01be001400680b9008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19675 : (runProg 6 (evenMask 217) (s19675,get4 s19675 0) p19675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h93 h102 h107 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4269 u26 26) u38 38) u90 90) u102 102)
  have u67 := (R (R (R (R Z4270 u26 26) u38 38) u90 90) u102 102)
  have u5 := (R (R (R (R Z4271 u26 26) u38 38) u90 90) u102 102)
  have u69 := (R (R (R (R Z4272 u26 26) u38 38) u90 90) u102 102)
  have u20 := (R (R (R (R (R Z5077 u26 26) u38 38) u84 84) u90 90) u102 102)
  have u29 := (R (R (R (R (R Z5329 u26 26) u38 38) u90 90) u93 93) u102 102)
  have u43 := (R (R (R (R (R Z5364 u26 26) u38 38) u90 90) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5369 u26 26) u38 38) u90 90) u102 102) u117 117)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s19675 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6132 u28 28),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1393,(R Z7522 u28 28),Z1393,Z1393⟩,(R Z2501 u128 128),Z3878⟩,⟨⟨(R u65 Z415 65),Z6380,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1752,Z7769,Z1752,Z1752⟩,(R Z2877 u117 117),(R (R Z5247 u38 38) u102 102)⟩,⟨⟨(R u7 Z719 7),Z6656,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2019 71),(R u126 (R u121 Z3156 121) 126),Z5452⟩,⟨⟨Z1103,(R Z7075 u80 80),Z1103,Z1103⟩,(R u76 Z2288 76),Z3550,(R (R Z5726 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z6194 u28 28),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u29 Z1554 29),Z7561,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2586 u52 52),Z4936⟩,⟨⟨Z484,Z6448,Z484,Z484⟩,⟨(R (R Z1816 u67 67) u107 107),Z7827,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u121 Z2949 121),Z5306⟩,⟨⟨(R u1 Z817 1),(R Z6886 u80 80),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u120 Z2076 120),(R (R Z3233 u61 61) u64 64),Z5494⟩,⟨⟨(R u7 Z1135 7),(R Z7217 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2344,Z3663,Z5773⟩⟩,⟨⟨⟨(R Z273 u38 38),Z6248,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1605 u93 93),(R Z7633 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u116 Z2649 116),Z4990⟩,⟨⟨(R u76 Z588 76),Z6518,(R u76 Z588 76),(R u76 Z588 76)⟩,(R u116 (R u68 Z1854 68) 116),(R u62 (R u57 Z2966 57) 62),(R (R Z5362 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6925,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2167,Z3333,Z5615⟩,⟨⟨(R u71 Z1172 71),(R Z7302 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2393 126),Z3775,Z5906⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6316 u80 80),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1666 1),(R Z7741 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u53 Z2741 53) u61 61),Z5042⟩,⟨⟨Z657,(R Z6568 u28 28),Z657,Z657⟩,(R u7 Z1981 7),(R u57 (R u43 Z3034 43) 57),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨(R u29 Z1025 29),(R Z6992 u28 28),(R u29 Z1025 29),(R u29 Z1025 29)⟩,(R u43 Z2244 43),Z3422,Z5670⟩,⟨⟨(R u57 (R u29 Z1248 29) 57),(R Z7457 u80 80),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,(R Z2450 u107 107),Z3840,Z6080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6150,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z1439 76),(R Z7527 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2506 u80 80) u128 128),Z3882⟩,⟨⟨(R u65 Z428 65),Z6400,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1761 u102 102),Z7778,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u120 Z2914 120),(R (R Z5260 u38 38) u102 102)⟩,⟨⟨(R u71 Z745 71),Z6672,(R u71 Z745 71),(R u71 Z745 71)⟩,Z2024,(R u126 Z3198 126),(R (R Z5459 u38 38) u102 102)⟩,⟨⟨Z1110,(R Z7128 u28 28),Z1110,Z1110⟩,Z2300,Z3613,(R (R Z5732 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6206,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1584,Z7584,Z1584,Z1584⟩,(R u116 Z2602 116),(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6468,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,Z1820,(R u121 Z2953 121),(R (R Z5321 u26 26) u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z6891 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u57 Z2089 57),Z3256,(R (R Z5587 u38 38) u102 102)⟩,⟨⟨(R u7 Z1143 7),(R Z7250 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2348,Z3696,Z5788⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6272,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7689 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u116 Z2695 116),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R u29 Z609 29),(R Z6534 u28 28),(R u29 Z609 29),(R u29 Z609 29)⟩,(R u68 Z1862 68),(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z5367 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6937 u80 80),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2183,Z3375,Z5636⟩,⟨⟨Z1182,(R Z7359 u28 28),Z1182,Z1182⟩,Z2404,Z3782,Z6032⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z6334 u80 80),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1694 65),(R Z7747 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 Z2790 62),(R (R Z5196 u26 26) u90 90)⟩,⟨⟨(R Z699 u80 80),Z6586,(R Z699 u80 80),(R Z699 u80 80)⟩,(R u7 Z1990 7),(R u121 Z3055 121),(R (R Z5403 u26 26) u90 90)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z6998 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u43 Z2250 43),Z3430,Z5692⟩,⟨⟨Z1341,(R Z7473 u80 80),Z1341,Z1341⟩,Z2454,Z3860,Z6092⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6160,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z7539,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,(R u57 (R u53 Z2518 53) 57),Z3886⟩,⟨⟨Z440,(R Z6412 u28 28),Z440,Z440⟩,⟨Z1765,Z7788,Z1765,Z1765⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨(R u71 Z751 71),Z6680,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z2054 u38 38) u56 56),(R u126 Z3206 126),Z5472⟩,⟨⟨Z1123,(R Z7134 u28 28),Z1123,Z1123⟩,(R Z2318 u61 61),Z3618,(R (R Z5741 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6216,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1589,(R Z7591 u28 28),Z1589,Z1589⟩,(R Z2634 u52 52),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6480,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,(R (R Z1844 u4 4) u52 52),(R u121 Z2957 121),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),Z6895,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2119 121),(R Z3260 u128 128),Z5597⟩,⟨⟨(R u7 Z1149 7),Z7258,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 Z2360 62),Z3713,Z5831⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6292,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1637,Z7708,Z1637,Z1637⟩,(R u120 (R u116 Z2704 116) 120),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z6544 u28 28),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R u53 Z1885 53),(R u57 Z3020 57),(R (R Z5375 u26 26) u90 90)⟩,⟨⟨(R Z943 u3 3),(R Z6942 u80 80),(R Z943 u3 3),(R Z943 u3 3)⟩,Z2188,Z3384,(R (R Z5653 u38 38) u102 102)⟩,⟨⟨(R u120 Z1212 120),(R Z7414 u80 80),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2430,Z3789,Z6046⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z6348 u80 80),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1701 65),(R Z7753 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2825,(R (R Z5202 u26 26) u90 90)⟩,⟨⟨Z703,Z6608,Z703,Z703⟩,(R u7 Z1996 7),(R (R Z3092 u52 52) u64 64),(R (R Z5417 u26 26) u90 90)⟩,⟨⟨Z1076,Z7059,Z1076,Z1076⟩,Z2259,Z3469,Z5707⟩,⟨⟨Z1373,Z7498,Z1373,Z1373⟩,Z2467,Z3864,Z6108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6178,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u126 Z1542 126),Z7548,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2556 u117 117),Z4927⟩,⟨⟨Z473,Z6432,Z473,Z473⟩,⟨(R Z1788 u3 3),Z7809,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u57 Z2939 57),Z5292⟩,⟨⟨Z782,Z6700,Z782,Z782⟩,(R u120 Z2062 120),(R (R u126 Z3210 126) u128 128),Z5487⟩,⟨⟨Z1127,Z7179,Z1127,Z1127⟩,Z2332,Z3641,Z5766⟩⟩,⟨⟨⟨Z247,Z6232,Z247,Z247⟩,⟨(R Z1601 u93 93),(R Z7596 u28 28),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u116 Z2643 116),Z4965⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z6500,(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,(R u68 Z1848 68),(R u121 Z2961 121),(R (R Z5353 u26 26) u90 90)⟩,⟨⟨Z864,Z6900,Z864,Z864⟩,Z2136,Z3320,(R (R Z5603 u38 38) u102 102)⟩,⟨⟨(R u71 Z1165 71),(R (R Z7297 u28 28) u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 Z2380 126),Z3754,Z5846⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6304 u80 80),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z7733 u28 28),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u53 Z2723 53),Z5019⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z6552 u28 28),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R u57 (R u43 Z3030 43) 57),(R (R Z5390 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6962,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u43 Z2207 43),Z3390,(R (R Z5658 u38 38) u102 102)⟩,⟨⟨(R u120 Z1224 120),(R (R Z7446 u28 28) u80 80),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2441,Z3823,(R Z6062 u28 28)⟩⟩,⟨⟨⟨Z387,(R Z6362 u28 28),Z387,Z387⟩,⟨Z1712,(R Z7762 u28 28),Z1712,Z1712⟩,(R u120 Z2859 120),(R (R Z5211 u38 38) u102 102)⟩,⟨⟨(R u7 Z710 7),Z6638,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2012 71),(R u116 Z3106 116),Z5435⟩,⟨⟨Z1088,Z7064,Z1088,Z1088⟩,(R u76 Z2283 76),Z3475,(R (R Z5712 u38 38) u102 102)⟩,⟨⟨Z1389,(R Z7512 u28 28),Z1389,Z1389⟩,Z2481,Z3874,Z6124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6136,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u76 Z1426 76),(R Z7523 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2503 u80 80) u128 128),Z3879⟩,⟨⟨(R u65 Z418 65),Z6384,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1758,Z7771,Z1758,Z1758⟩,(R u120 (R u116 Z2905 116) 120),Z5256⟩,⟨⟨(R u7 Z720 7),Z6658,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2021 71),(R u62 Z3191 62),Z5453⟩,⟨⟨Z1105,(R Z7077 u80 80),Z1105,Z1105⟩,(R Z2289 u107 107),Z3572,(R (R Z5727 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z6196 u28 28),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u29 Z1557 29),(R Z7568 u28 28),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u116 Z2589 116),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R Z491 u90 90),Z6452,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1817 u67 67) u107 107),Z7843,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u121 Z2950 121),Z5312⟩,⟨⟨(R u1 Z823 1),Z6888,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2078 u102 102),(R (R Z3234 u61 61) u64 64),Z5498⟩,⟨⟨(R u7 Z1137 7),Z7244,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2345,Z3689,Z5774⟩⟩,⟨⟨⟨Z287,Z6252,Z287,Z287⟩,⟨Z1606,Z7639,Z1606,Z1606⟩,Z2658,(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z6520,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,(R u68 Z1857 68),(R u62 (R u57 Z2970 57) 62),(R (R (R (R Z5363 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6927,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2171,Z3341,Z5616⟩,⟨⟨(R u71 Z1174 71),(R Z7303 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2396 u102 102),Z3776,Z5910⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6328 u80 80),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1672 1),(R Z7743 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2772,Z5056⟩,⟨⟨Z663,Z6576,Z663,Z663⟩,(R u7 Z1984 7),(R u121 Z3045 121),(R (R Z5398 u26 26) u90 90)⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),(R Z6994 u28 28),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,(R u43 Z2245 43),Z3424,Z5671⟩,⟨⟨(R u121 Z1276 121),(R Z7458 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2451,Z3854,Z6082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6152,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7528 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2507,Z3883⟩,⟨⟨(R u65 Z430 65),Z6404,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1762,Z7779,Z1762,Z1762⟩,(R u120 (R u116 Z2916 116) 120),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R u71 Z746 71),Z6674,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2030,(R u126 Z3199 126),(R (R Z5462 u38 38) u102 102)⟩,⟨⟨Z1114,(R Z7129 u28 28),Z1114,Z1114⟩,Z2304,Z3614,(R (R Z5736 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6208,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1585,(R Z7588 u28 28),Z1585,Z1585⟩,Z2611,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R u76 Z520 76),Z6472,(R u76 Z520 76),(R u76 Z520 76)⟩,Z1823,(R u121 Z2954 121),(R (R Z5326 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),Z6892,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u57 (R u43 Z2095 43) 57),Z3257,Z5588⟩,⟨⟨(R u7 Z1145 7),(R Z7252 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 Z2351 62),Z3707,Z5818⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6276,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7690 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R Z621 u5 5),(R Z6536 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u116 (R u68 Z1863 68) 116),(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z5368 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u20 Z922 20),(R Z6938 u80 80),(R u20 Z922 20),(R u20 Z922 20)⟩,Z2185,Z3376,Z5638⟩,⟨⟨(R u20 Z1193 20),Z7382,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u43 Z2407 43),Z3783,Z6034⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z6336 u80 80),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1695 65),(R Z7749 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u120 Z2809 120) 126),(R (R (R (R Z5197 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z700 u80 80),Z6588,(R Z700 u80 80),(R Z700 u80 80)⟩,(R u7 Z1992 7),(R u121 Z3057 121),(R (R Z5406 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z7012,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,Z2253,Z3441,Z5696⟩,⟨⟨Z1358,Z7489,Z1358,Z1358⟩,Z2459,Z3861,Z6100⟩⟩⟩,⟨⟨⟨⟨Z35,Z6168,Z35,Z35⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z7541,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,(R u121 Z2541 121),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R Z462 u12 12),Z6416,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u43 Z1767 43),Z7791,(R u43 Z1767 43),(R u43 Z1767 43)⟩,(R (R u120 Z2928 120) u128 128),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨Z774,Z6688,Z774,Z774⟩,(R Z2055 u56 56),(R u126 Z3207 126),Z5481⟩,⟨⟨Z1124,(R Z7136 u28 28),Z1124,Z1124⟩,Z2322,Z3619,(R (R Z5745 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z6218,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1597,(R Z7592 u28 28),Z1597,Z1597⟩,(R Z2635 u52 52),Z4953⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z6484,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,Z1845,(R u121 Z2958 121),(R (R Z5347 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),Z6896,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2126 121),(R Z3261 u128 128),(R (R Z5598 u38 38) u102 102)⟩,⟨⟨(R u71 Z1158 71),Z7261,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 Z2364 62),Z3716,Z5838⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6294 u80 80),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1654 u128 128),Z7714,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u120 (R u116 Z2709 116) 120),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R Z647 u69 69),(R Z6546 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1893 u5 5) u38 38),(R u57 (R u43 Z3021 43) 57),(R (R Z5376 u26 26) u90 90)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6952,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u43 Z2194 43),Z3385,(R (R Z5655 u38 38) u102 102)⟩,⟨⟨(R u120 Z1217 120),(R Z7440 u80 80),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2431,Z3801,Z6050⟩⟩,⟨⟨⟨(R u71 (R u68 Z366 68) 71),Z6352,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u65 Z1703 65),(R Z7755 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2836 53),(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R Z704 u80 80),Z6614,(R Z704 u80 80),(R Z704 u80 80)⟩,(R u7 Z1997 7),(R (R (R Z3093 u28 28) u52 52) u64 64),Z5431⟩,⟨⟨Z1077,Z7060,Z1077,Z1077⟩,Z2279,Z3470,(R (R Z5709 u38 38) u102 102)⟩,⟨⟨Z1375,(R Z7502 u28 28),Z1375,Z1375⟩,Z2472,Z3866,(R Z6112 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6182,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u126 Z1546 126),Z7549,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2560,Z4930⟩,⟨⟨(R u76 Z477 76),Z6434,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1813 u67 67) u107 107),Z7812,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u57 Z2941 57),Z5296⟩,⟨⟨(R Z783 u12 12),Z6708,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u120 Z2064 120),Z3229,Z5488⟩,⟨⟨Z1128,(R (R Z7192 u28 28) u80 80),Z1128,Z1128⟩,Z2334,Z3645,Z5767⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6236 u80 80),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1602 u93 93),Z7614,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u116 Z2644 116),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨(R u76 Z582 76),Z6508,(R u76 Z582 76),(R u76 Z582 76)⟩,Z1849,(R u121 Z2962 121),(R (R Z5356 u26 26) u90 90)⟩,⟨⟨(R u20 Z877 20),(R Z6922 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2151,Z3321,(R (R Z5606 u38 38) u102 102)⟩,⟨⟨(R u71 Z1167 71),(R Z7298 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2384 126),Z3760,Z5852⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6308 u80 80),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z7734 u28 28),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u53 Z2731 53),Z5031⟩,⟨⟨Z652,(R Z6554 u28 28),Z652,Z652⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R u57 Z3031 57),(R (R Z5392 u26 26) u90 90)⟩,⟨⟨(R u20 Z971 20),(R Z6972 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u43 Z2210 43),Z3412,(R (R Z5661 u38 38) u102 102)⟩,⟨⟨(R u120 Z1228 120),(R (R Z7448 u28 28) u80 80),(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2443,Z3830,Z6068⟩⟩,⟨⟨⟨(R u1 Z389 1),Z6368,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1726,(R Z7763 u28 28),Z1726,Z1726⟩,(R u120 Z2860 120),Z5220⟩,⟨⟨(R u7 Z713 7),Z6642,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2013 71),(R u116 Z3117 116),Z5437⟩,⟨⟨Z1095,(R (R Z7072 u28 28) u80 80),Z1095,Z1095⟩,(R u76 Z2284 76),Z3505,(R (R Z5715 u38 38) u102 102)⟩,⟨⟨Z1390,Z7514,Z1390,Z1390⟩,Z2482,Z3875,Z6126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6142,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1427,(R Z7524 u28 28),Z1427,Z1427⟩,(R (R Z2504 u80 80) u128 128),Z3880⟩,⟨⟨(R u65 Z422 65),Z6386,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1759 u102 102),Z7772,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u120 (R u116 Z2910 116) 120),Z5257⟩,⟨⟨(R u7 Z722 7),Z6660,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2022 71),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5454 u38 38) u102 102)⟩,⟨⟨Z1107,(R Z7078 u80 80),Z1107,Z1107⟩,Z2295,Z3589,(R (R Z5730 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6200,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1560,(R Z7578 u28 28),Z1560,Z1560⟩,(R u116 Z2590 116),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z493,Z6460,Z493,Z493⟩,Z1818,(R u121 Z2951 121),(R (R (R (R Z5316 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u65 Z840 65),Z6889,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2083,Z3254,Z5501⟩,⟨⟨(R u7 Z1139 7),Z7247,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2346,Z3690,Z5777⟩⟩,⟨⟨⟨Z290,Z6260,Z290,Z290⟩,⟨Z1614,(R Z7648 u28 28),Z1614,Z1614⟩,Z2665,Z4992⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z6524,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,(R u68 Z1859 68),(R u62 (R u57 Z2971 57) 62),(R (R (R (R Z5365 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6928,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2173,Z3372,Z5625⟩,⟨⟨(R u71 Z1175 71),(R Z7322 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2401,Z3778,Z5942⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6330 u80 80),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1689 65),(R Z7744 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z5193 u26 26) u90 90)⟩,⟨⟨Z683,Z6580,Z683,Z683⟩,(R u7 Z1986 7),(R u121 Z3046 121),(R (R Z5401 u26 26) u90 90)⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),(R Z6996 u28 28),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,(R u43 Z2247 43),Z3425,Z5685⟩,⟨⟨(R u121 Z1277 121),(R Z7464 u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2452 u107 107),Z3858,Z6084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6154,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1459 29),(R Z7530 u28 28),(R u29 Z1459 29),(R u29 Z1459 29)⟩,(R u57 Z2509 57),Z3884⟩,⟨⟨(R u65 Z431 65),Z6408,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1763 u102 102),Z7781,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨(R u71 Z748 71),Z6676,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z2052 u38 38),(R u126 Z3204 126),(R (R Z5463 u38 38) u102 102)⟩,⟨⟨Z1119,(R Z7130 u28 28),Z1119,Z1119⟩,Z2310,Z3615,(R (R Z5737 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6212,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1586,(R Z7589 u28 28),Z1586,Z1586⟩,Z2613,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R u76 Z522 76),Z6476,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1829,(R u121 Z2955 121),(R (R (R (R Z5341 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u65 Z849 65),Z6893,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2115 121),(R Z3258 u128 128),Z5591⟩,⟨⟨(R u7 Z1146 7),(R Z7253 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2354 62),Z3708,Z5822⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6278,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1633,(R Z7693 u28 28),Z1633,Z1633⟩,(R u120 (R u116 Z2698 116) 120),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨Z629,(R Z6538 u28 28),Z629,Z629⟩,(R u116 (R u68 Z1864 68) 116),Z3018,(R (R (R (R Z5371 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u20 Z924 20),(R Z6939 u80 80),(R u20 Z924 20),(R u20 Z924 20)⟩,Z2186,Z3380,Z5642⟩,⟨⟨(R Z1206 u56 56),(R (R Z7401 u28 28) u80 80),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u43 Z2413 43),Z3784,Z6040⟩⟩,⟨⟨⟨(R u71 (R u68 Z361 68) 71),(R Z6338 u80 80),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u65 Z1698 65),(R Z7750 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z5198 u26 26) u90 90)⟩,⟨⟨(R Z701 u80 80),Z6592,(R Z701 u80 80),(R Z701 u80 80)⟩,(R u7 Z1993 7),(R u121 Z3059 121),(R (R Z5407 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z7018,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,Z2254,Z3443,Z5700⟩,⟨⟨(R Z1363 u28 28),(R Z7491 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2461,Z3862,Z6102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6172,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z7542,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,(R u121 Z2542 121),Z4924⟩,⟨⟨(R u76 Z467 76),Z6422,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u43 Z1770 43),Z7799,(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u57 Z2933 57),Z5272⟩,⟨⟨(R Z779 u12 12),Z6690,(R Z779 u12 12),(R Z779 u12 12)⟩,(R (R Z2056 u38 38) u56 56),(R u126 Z3208 126),Z5483⟩,⟨⟨Z1125,Z7148,Z1125,Z1125⟩,Z2323,Z3620,(R (R Z5746 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z6220,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1598,(R Z7593 u28 28),Z1598,Z1598⟩,(R Z2637 u52 52),(R (R Z4955 u38 38) u102 102)⟩,⟨⟨(R u76 Z576 76),Z6490,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1846,(R u121 Z2959 121),(R (R Z5350 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),Z6897,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2128 121),Z3318,(R (R Z5600 u38 38) u102 102)⟩,⟨⟨(R u71 Z1161 71),Z7262,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2367 62),Z3722,Z5842⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6296 u80 80),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1655 u80 80) u128 128),Z7717,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u116 (R Z2716 u84 84) 116),Z5013⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z6548 u28 28),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R (R Z1919 u69 69) u102 102),(R u57 Z3022 57),(R (R Z5380 u26 26) u90 90)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6955,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u43 Z2196 43),Z3386,(R (R Z5656 u38 38) u102 102)⟩,⟨⟨Z1222,(R (R Z7444 u28 28) u80 80),Z1222,Z1222⟩,Z2435,Z3803,Z6052⟩⟩,⟨⟨⟨(R u71 (R u68 Z367 68) 71),Z6356,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u65 Z1704 65),(R Z7759 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u53 Z2839 53),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨Z705,Z6628,Z705,Z705⟩,(R u71 Z2007 71),(R (R Z3094 u28 28) u64 64),(R (R Z5432 u38 38) u102 102)⟩,⟨⟨Z1079,Z7061,Z1079,Z1079⟩,Z2280,Z3471,(R (R Z5710 u38 38) u102 102)⟩,⟨⟨Z1384,Z7505,Z1384,Z1384⟩,(R Z2475 u64 64),Z3868,Z6114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6188,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1547 u90 90) u93 93),Z7557,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R Z2581 u52 52),Z4931⟩,⟨⟨(R u76 Z479 76),Z6436,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1814 u67 67),Z7822,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u57 Z2945 57),Z5298⟩,⟨⟨Z811,Z6884,Z811,Z811⟩,(R u120 Z2073 120),Z3231,Z5489⟩,⟨⟨Z1129,(R Z7193 u80 80),Z1129,Z1129⟩,Z2336,Z3656,Z5768⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z6240,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R Z1603 u93 93),Z7617,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u116 Z2645 116),Z4983⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z6512,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,(R u68 Z1851 68),(R u121 Z2963 121),(R (R Z5358 u26 26) u90 90)⟩,⟨⟨Z897,Z6923,Z897,Z897⟩,Z2157,Z3324,(R (R Z5607 u38 38) u102 102)⟩,⟨⟨(R u71 Z1169 71),(R Z7299 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 Z2386 126),Z3762,Z5856⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z6310 u28 28) u80 80),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1659,(R Z7737 u28 28),Z1659,Z1659⟩,(R u53 Z2735 53),Z5034⟩,⟨⟨Z653,(R Z6560 u28 28),Z653,Z653⟩,(R (R Z1923 u69 69) u117 117),(R u57 (R u43 Z3032 43) 57),(R (R Z5395 u26 26) u90 90)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z6978,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,Z2242,Z3413,(R (R Z5662 u38 38) u102 102)⟩,⟨⟨(R Z1229 u84 84),(R (R Z7450 u28 28) u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2448 u107 107),Z3833,Z6070⟩⟩,⟨⟨⟨(R u1 Z392 1),Z6370,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1734 u38 38),(R Z7765 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2868,(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R u7 Z714 7),Z6644,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2016 71),(R Z3120 u128 128),Z5438⟩,⟨⟨(R Z1098 u30 30),(R Z7073 u80 80),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u76 Z2286 76),Z3515,(R (R Z5716 u38 38) u102 102)⟩,⟨⟨Z1391,Z7515,Z1391,Z1391⟩,Z2485,Z3876,Z6128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6148,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z1430 76),(R Z7526 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R Z2505 u80 80) u128 128),Z3881⟩,⟨⟨(R u65 Z424 65),Z6392,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1760 u102 102),Z7777,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R u71 Z742 71),Z6664,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2023 71),(R u126 Z3197 126),(R (R Z5457 u38 38) u102 102)⟩,⟨⟨Z1108,(R Z7097 u28 28),Z1108,Z1108⟩,Z2297,Z3591,(R (R Z5731 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6204,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1566 29),Z7581,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u116 Z2599 116),(R (R (R (R Z4941 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u43 Z509 43),Z6464,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1819,(R u121 Z2952 121),(R (R Z5319 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),Z6890,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 (R u43 Z2086 43) 57),Z3255,Z5502⟩,⟨⟨(R u7 Z1141 7),(R Z7248 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2347,Z3691,Z5782⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6268,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7688 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2693 116) 120),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨Z599,Z6532,Z599,Z599⟩,(R u116 (R u68 Z1860 68) 116),(R u126 (R u121 Z2992 121) 126),(R (R (R (R Z5366 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z915 u90 90),(R (R Z6936 u28 28) u80 80),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2180,Z3373,Z5631⟩,⟨⟨Z1177,(R Z7358 u28 28),Z1177,Z1177⟩,(R u43 Z2402 43),Z3780,Z5950⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6332 u80 80),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1692 65),(R Z7745 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z684,Z6584,Z684,Z684⟩,(R u7 Z1987 7),(R u121 Z3048 121),(R (R Z5402 u26 26) u90 90)⟩,⟨⟨Z1050,(R Z6997 u28 28),Z1050,Z1050⟩,(R u43 Z2248 43),Z3427,Z5691⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z7465 u80 80),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R Z2453 u107 107),Z3859,Z6086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6156,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u29 Z1461 29),Z7531,(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R u57 (R u53 Z2512 53) 57),Z3885⟩,⟨⟨Z436,(R Z6410 u28 28),Z436,Z436⟩,⟨(R Z1764 u102 102),Z7787,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u120 Z2920 120),(R (R Z5263 u38 38) u102 102)⟩,⟨⟨(R u71 Z749 71),Z6678,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z2053 u38 38) u56 56),(R u126 Z3205 126),Z5468⟩,⟨⟨Z1121,(R Z7132 u28 28),Z1121,Z1121⟩,Z2313,Z3616,(R (R Z5738 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6214,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1588,(R Z7590 u28 28),Z1588,Z1588⟩,Z2632,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R u76 Z525 76),Z6478,(R u76 Z525 76),(R u76 Z525 76)⟩,(R (R Z1842 u4 4) u52 52),(R u121 Z2956 121),(R (R Z5344 u26 26) u90 90)⟩,⟨⟨(R u65 Z851 65),Z6894,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2117 121),(R Z3259 u128 128),Z5596⟩,⟨⟨(R u7 Z1148 7),(R Z7254 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2358 62),Z3712,Z5830⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6280,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1634,Z7697,Z1634,Z1634⟩,(R u120 (R u116 Z2703 116) 120),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨Z632,(R Z6542 u28 28),Z632,Z632⟩,Z1871,(R u57 Z3019 57),(R (R (R (R Z5372 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u20 Z926 20),(R Z6941 u80 80),(R u20 Z926 20),(R u20 Z926 20)⟩,Z2187,Z3382,Z5646⟩,⟨⟨Z1210,(R (R Z7413 u28 28) u80 80),Z1210,Z1210⟩,Z2425,Z3787,(R Z6044 u80 80)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z6340 u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1700 65),(R Z7751 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2816 126),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R Z702 u80 80),Z6600,(R Z702 u80 80),(R Z702 u80 80)⟩,(R u7 Z1995 7),Z3071,(R (R Z5411 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z7058 u28 28),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,Z2256,Z3445,Z5701⟩,⟨⟨Z1372,Z7497,Z1372,Z1372⟩,Z2463,Z3863,Z6104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6176 u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u126 Z1541 126),Z7547,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2547 121),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R u76 Z470 76),Z6428,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u43 Z1773 43),Z7808,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u57 Z2937 57),Z5275⟩,⟨⟨(R Z780 u12 12),Z6698,(R Z780 u12 12),(R Z780 u12 12)⟩,Z2061,(R u126 Z3209 126),Z5486⟩,⟨⟨Z1126,(R Z7173 u80 80),Z1126,Z1126⟩,Z2328,Z3635,(R (R Z5752 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z6224,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z1600 u93 93),(R Z7594 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u116 Z2640 116),Z4960⟩,⟨⟨(R u76 (R u68 Z580 68) 76),Z6492,(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,(R u116 Z1847 116),(R u121 Z2960 121),(R (R (R (R Z5352 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z859,Z6898,Z859,Z859⟩,(R Z2131 u107 107),Z3319,(R (R Z5601 u38 38) u102 102)⟩,⟨⟨(R u71 Z1163 71),Z7277,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 Z2377 126),Z3735,Z5845⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6300 u80 80),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1656 u80 80) u128 128),Z7729,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u53 Z2722 53),Z5016⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z6550 u28 28),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),(R u57 Z3029 57),(R (R Z5381 u26 26) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6961 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u43 Z2198 43),Z3388,(R (R Z5657 u38 38) u102 102)⟩,⟨⟨(R u120 Z1223 120),(R (R Z7445 u28 28) u80 80),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2437,Z3805,Z6056⟩⟩,⟨⟨⟨(R u71 Z370 71),Z6358,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1706,(R Z7760 u28 28),Z1706,Z1706⟩,(R u120 Z2856 120),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R u7 Z707 7),Z6632,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2010 71),(R (R (R Z3097 u28 28) u52 52) u64 64),Z5433⟩,⟨⟨Z1082,Z7063,Z1082,Z1082⟩,(R u76 Z2281 76),Z3472,(R (R Z5711 u38 38) u102 102)⟩,⟨⟨Z1388,Z7508,Z1388,Z1388⟩,(R Z2477 u64 64),Z3873,Z6118⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6192,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1553,Z7558,Z1553,Z1553⟩,(R Z2582 u52 52),Z4935⟩,⟨⟨(R u76 Z481 76),Z6440,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1815 u67 67) u107 107),Z7826,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R (R u57 Z2948 57) u61 61),Z5305⟩,⟨⟨(R u1 Z814 1),Z6885,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u120 Z2075 120),(R (R Z3232 u61 61) u64 64),Z5492⟩,⟨⟨(R u7 Z1132 7),(R Z7205 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2342,Z3661,Z5772⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z6244,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1604,Z7627,Z1604,Z1604⟩,(R u116 Z2646 116),Z4989⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z6516,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,(R u68 Z1853 68),(R u121 Z2964 121),(R (R Z5361 u26 26) u90 90)⟩,⟨⟨Z909,Z6924,Z909,Z909⟩,Z2164,Z3326,Z5610⟩,⟨⟨(R u71 Z1171 71),(R Z7300 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2390 126),Z3763,Z5868⟩⟩,⟨⟨⟨Z334,(R (R Z6312 u28 28) u80 80),Z334,Z334⟩,⟨(R u1 Z1663 1),(R Z7738 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u53 Z2740 53) u61 61),Z5035⟩,⟨⟨Z654,(R Z6566 u28 28),Z654,Z654⟩,Z1977,(R u57 Z3033 57),(R (R Z5396 u26 26) u90 90)⟩,⟨⟨Z1023,Z6988,Z1023,Z1023⟩,(R u43 Z2243 43),Z3415,Z5665⟩,⟨⟨Z1235,(R Z7456 u80 80),Z1235,Z1235⟩,(R Z2449 u107 107),Z3835,Z6074⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6374,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1746,(R Z7767 u28 28),Z1746,Z1746⟩,Z2869,Z5241⟩,⟨⟨(R u7 Z716 7),Z6652,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2018 71),(R u126 (R u121 Z3151 121) 126),Z5442⟩,⟨⟨(R Z1101 u30 30),(R Z7074 u80 80),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u76 Z2287 76),Z3534,(R (R Z5725 u38 38) u102 102)⟩,⟨⟨Z1392,Z7518,Z1392,Z1392⟩,Z2491,Z3877,(R Z6130 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19675 ok19675)
