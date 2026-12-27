import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s37434 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 57349) (lf 57349)) (node (lf 6375858207) (lf 981894679258415176) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 981896874993221684) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 1044928581433901068) (lf 15772442787) (lf 15772442787))) (node (node (lf 9731907717) (lf 3539325) (lf 9731907717) (lf 9731907717)) (node (lf 56628003282983) (lf 6715389547731715719196) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595147973) (lf 9150485882748046737466) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960527) (lf 828755799991205910) (lf 7449960527) (lf 7449960527))) (node (node (lf 139277) (lf 128652189450280) (lf 139277) (lf 139277)) (node (lf 6936768500368374268044) (lf 116553870114856) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 647245) (lf 8634085144969901506636) (lf 647245) (lf 647245)) (node (lf 17248821441) (lf 999900283084193824) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416458901) (lf 918834388870463542) (lf 12416458901) (lf 12416458901)) (node (lf 11437512784544503578662) (lf 8043618180232095678508) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 1044931879700398088) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 8781532981377116962864) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 10625756950164884652048) (lf 1035940071326973963) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 1117021358502264884) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219142) (lf 1044917586854330388) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 42334217805837) (lf 837755301658050588) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786663433) (lf 7379517370382741323804) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509478091) (lf 7822320312737077985344) (lf 129206509478091) (lf 129206509478091)) (node (lf 958563) (lf 6125039693076896153626) (lf 958563) (lf 958563))) (node (node (lf 1812111379) (lf 954857688331354156) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 1008908577555300392) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 9150639022727563657306) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 1044931881579446308) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 1116992772206690358) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 7822338316140471222316) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 127552476348424) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 127556906319946) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630585349) (lf 3359083) (lf 4630585349) (lf 4630585349)) (node (lf 12953329809) (lf 1117009265149542484) (lf 12953329809) (lf 12953329809)) (node (lf 117111747322053) (lf 7822320307239519846454) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071984270166999206) (lf 7305631310497920057364) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7527046286980976582794) (lf 1035913685531148316) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129205167038635) (lf 8486367050803601473564) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495237412451287052) (lf 9150566950839874437184) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 958517) (lf 7453232287984164061210) (lf 958517) (lf 958517))) (node (node (lf 46732801187861) (lf 102263909990452) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477609) (lf 954875276826345512) (lf 4362477609) (lf 4362477609)) (node (lf 117112149942421) (lf 5682263782215928414216) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178773) (lf 101166210334758) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 1035930178205564986) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 9150620983040286703660) (lf 12953559197) (lf 12953559197)) (node (lf 1827035) (lf 1044916486805815308) (lf 1827035) (lf 1827035)) (node (lf 3506491) (lf 1044957172628963398) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15235080355) (lf 1117015862219309152) (lf 15235080355) (lf 15235080355)) (node (lf 13490512067) (lf 8486484158687564480566) (lf 13490512067) (lf 13490512067)) (node (lf 131407411962027) (lf 1071938082557116436) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433745) (lf 105562444922920) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458380) (lf 8634085118581622439964) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 778319) (lf 9150539933640156676168) (lf 778319) (lf 778319)) (node (lf 2105565) (lf 101165405241370) (lf 2105565) (lf 2105565))) (node (node (lf 12282159251) (lf 126450682724363) (lf 12282159251) (lf 12282159251)) (node (lf 3959840803) (lf 1117021358502264872) (lf 3959840803) (lf 3959840803)) (node (lf 53332287332425) (lf 6272631650169745866760) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391773) (lf 909828291207708714) (lf 3391773) (lf 3391773))) (node (node (lf 6936696433977169445004) (lf 1008911876090232839) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175926223028256) (lf 1116994970222805044) (lf 175926223028256) (lf 175926223028256)) (node (lf 140752589668512) (lf 6125039685380314759180) (lf 140752589668512) (lf 140752589668512)) (lf 3227973)))) (node (node (node (node (lf 548869) (lf 3424597) (lf 548869) (lf 548869)) (node (lf 10671579287) (lf 1035937874518523976) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 981901273039798324) (lf 5570617411) (lf 5570617411)) (node (lf 15235326117) (lf 792710506137124876) (lf 15235326117) (lf 15235326117))) (node (node (lf 1138699) (lf 100064618266635) (lf 1138699) (lf 1138699)) (node (lf 88859811084653856798556166) (lf 9150359765465805717532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127556839325892) (lf 8043735281518988918842) (lf 127556839325892) (lf 127556839325892)) (node (lf 61030076833839) (lf 792716003695263766) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288604689) (lf 94561490010123) (lf 3288604689) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 136347495333928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 794701) (lf 8265123246295321624660) (lf 794701) (lf 794701)) (node (lf 3227907) (lf 8781532972581023940640) (lf 3227907) (lf 3227907))) (node (node (lf 87970997764232) (lf 954863185889493046) (lf 87970997764232) (lf 87970997764232)) (node (lf 101717107859607) (lf 7527136367765052981292) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867210) (lf 101164197281800) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408169) (lf 127555160703024) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597575) (lf 3244383) (lf 1597575) (lf 1597575)) (node (lf 10625756967207516209168) (lf 1117004867103031372) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 46734412161093) (lf 7822257256844736544822) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012120989734) (lf 6272586620770541846548) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 81000834017453136196747268) (lf 900805696441352220) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1333091880732491784) (lf 8633895967397272535068) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129207314800843) (lf 8633977051981774651456) (lf 129207314800843) (lf 129207314800843)) (node (lf 974931) (lf 7305631313796454940698) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 1008900880973791243) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 954868679756480552) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 666609718516678668) (lf 1728707) (lf 1728707)) (node (lf 3326217) (lf 891802892078989348) (lf 3326217) (lf 3326217))) (node (node (lf 120407060603027) (lf 864793392365174842) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 8043735273822407524396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 5903624713299868942348) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 1071964470836232254) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3506539) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671624773776) (lf 1035947767908483083) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13490495621) (lf 8633977046484216512566) (lf 13490495621) (lf 13490495621)) (node (lf 15638257865) (lf 765693304674533396) (lf 15638257865) (lf 15638257865))) (node (node (lf 253969) (lf 1116978477548142603) (lf 253969) (lf 253969)) (node (lf 6862972516324592599178) (lf 8043681221830785957916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 9150620994035402981440) (lf 121509793849485) (lf 121509793849485)) (node (lf 2039929) (lf 765696603209416730) (lf 2039929) (lf 2039929))) (node (node (lf 14295408787) (lf 109960223064116) (lf 14295408787) (lf 14295408787)) (node (lf 106114751783085) (lf 1117004865827602472) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112082825364) (lf 7305586267904576503816) (lf 117112082825364) (lf 117112082825364)) (node (lf 3326229) (lf 101166210547750) (lf 3326229) (lf 3326229))) (node (node (lf 1279038238836817932) (lf 1116994970222805003) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244527) (lf 900819985864507444) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827023) (lf 5903651734897633214476) (lf 1827023) (lf 1827023)) (lf 3277119))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 1117019160754192486) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 9150593966940080570422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986469458690218) (lf 127553281654804) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695883) (lf 112159514787880) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 819749693805658152) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 9150566955237920948296) (lf 7449731147) (lf 7449731147)) (node (lf 1810621) (lf 84668301426714) (lf 1810621) (lf 1810621))) (node (node (lf 1499287) (lf 136348502523956) (lf 1499287) (lf 1499287)) (node (lf 12282388627) (lf 954857684640104492) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054346960968) (lf 6272640657369000624136) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3522845) (lf 8781532978078582079530) (lf 3522845) (lf 3522845))) (node (node (lf 8117414155484147122316) (lf 1035933476740448320) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171361) (lf 981890277923356724) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913024067) (lf 7305631306099873546252) (lf 6913024067) (lf 6913024067)) (lf 3211591)))) (node (node (node (node (lf 548875) (lf 3211609) (lf 548875) (lf 548875)) (node (lf 1318945) (lf 1117002667811340360) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1117009263874179124) (lf 13356277955) (lf 13356277955)) (node (lf 129757943185604) (lf 909828289194442764) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 614411) (lf 85771235426332) (lf 614411) (lf 614411)) (node (lf 127005875364007) (lf 900805692213329948) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 8265123232001670463546) (lf 1663051) (lf 1663051)) (node (lf 131407411994799) (lf 127553415659542) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805715085) (lf 864785690750451723) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 954863182198259752) (lf 3288719399) (lf 3288719399)) (node (lf 12396644405983100600336) (lf 8634085149367948017748) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3318163) (lf 6272640672762163413028) (lf 3318163) (lf 3318163))) (node (node (lf 101165808386184) (lf 1008906378532012043) (lf 101165808386184) (lf 101165808386184)) (node (lf 828762948696850582) (lf 9150449846254446313516) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 999919527894007962) (lf 74772696776712) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195179) (lf 15570763838) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 15100813471) (lf 1008922873824018516) (lf 15100813471) (lf 15100813471)) (node (lf 11953868501719538221060) (lf 7379562420672666271798) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407277777095) (lf 7305604288900155785236) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552868493) (lf 954848892238331932) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831861283) (lf 7822257242551085383708) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058124478226456714) (lf 8486421113790339317824) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 679987) (lf 6125057707475405668378) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1053936880133685292) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 1116998268757737512) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 101166210785318) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 765703200279183398) (lf 3260685) (lf 3260685))) (node (node (lf 8043492070650799079562) (lf 954865381221548043) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103366643826842) (lf 9150539918246993887276) (lf 103366643826842) (lf 103366643826842)) (node (lf 12913153249393756454942) (lf 6493920523659648335884) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522869) (lf 15569977406) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3408241) (lf 11074084997) (lf 11074084997)) (node (lf 6644080675) (lf 1117012563684425818) (lf 6644080675) (lf 6644080675)) (node (lf 14295801989) (lf 8265060179407863906358) (lf 14295801989) (lf 14295801989)) (node (lf 1925227) (lf 1044931880505704468) (lf 1925227) (lf 1925227))) (node (node (lf 647179) (lf 9060122664) (lf 647179) (lf 647179)) (node (lf 8633913991695749628042) (lf 9150503880653881835548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 990904631520952460) (lf 8265060189303468556360) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307144792) (lf 765696604954247194) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14295408773) (lf 116557292929076) (lf 14295408773) (lf 14295408773)) (node (lf 97318457409680) (lf 1117009263874179112) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967005335) (lf 6272586614173472079880) (lf 14967005335) (lf 14967005335)) (node (lf 3277079) (lf 891803991590617126) (lf 3277079) (lf 3277079))) (node (node (lf 103914654638235) (lf 918839882200645643) (lf 103914654638235) (lf 103914654638235)) (node (lf 34638576148527) (lf 1008906378532012084) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018337) (lf 6493947545257412608012) (lf 53332690018337) (lf 53332690018337)) (lf 3408193))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 29140078338053) (lf 837755296490520604) (lf 29140078338053) (lf 29140078338053)) (node (lf 40136939708425) (lf 7822284280641524072506) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941739) (lf 6272586621870053474326) (lf 1941739) (lf 1941739))) (node (node (lf 1433759) (lf 119852807553035) (lf 1433759) (lf 1433759)) (node (lf 103915460059277) (lf 954857684640038952) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 9150639012831959007304) (lf 13893198023) (lf 13893198023)) (node (lf 2097390) (lf 6272631663363885400096) (lf 2097390) (lf 2097390))) (node (node (lf 12282224791) (lf 837769595577647158) (lf 12282224791) (lf 12282224791)) (node (lf 1387172460461703204) (lf 7084369473998944649260) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909840411) (lf 1044926382142177288) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 1071950177185234986) (lf 3277089) (lf 3277089))) (node (node (lf 2214846487) (lf 1116998270033264704) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695649) (lf 918844280247222324) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892579) (lf 738667308863750156) (lf 1892579) (lf 1892579)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528777233) (lf 981896878013235276) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 1035951066443415604) (lf 13624729795) (lf 13624729795)) (node (lf 129757942939812) (lf 891789697939456012) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1663115) (lf 85765396856843) (lf 1663115) (lf 1663115)) (node (lf 1035927981531652230) (lf 1035913683047710748) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99739700883462732043010058) (lf 9150593969139103825978) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 1044946174291296278) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 918828891312324652) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 1116992771199516712) (lf 4228243499) (lf 4228243499)) (node (lf 5704933395) (lf 8486511200076538052698) (lf 5704933395) (lf 5704933395)) (node (lf 3482023) (lf 765702100767555620) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 1035927979182309430) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184567) (lf 8265042159511796252716) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 7453376393276635529224) (lf 14832853149) (lf 14832853149)) (node (lf 3391789) (lf 127556503666756) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (node (lf 15100813469) (lf 1053958870366240852) (lf 15100813469) (lf 15100813469)) (node (lf 13490495683) (lf 8265006136212335362102) (lf 13490495683) (lf 13490495683)) (node (lf 131407143526567) (lf 6125039689778361270292) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552966797) (lf 1008892084880637959) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082665643) (lf 7379562406379015110684) (lf 102816082665643) (lf 102816082665643)) (node (lf 5167996997) (lf 8486457142587358347328) (lf 5167996997) (lf 5167996997)) (node (lf 1728691) (lf 7453223280784909303834) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 100064618266676) (lf 1220629) (lf 1220629)) (node (lf 4362477615) (lf 1008916274136809512) (lf 4362477615) (lf 4362477615)) (node (lf 12544308436063486623764) (lf 5903588682303826657288) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3244303) (lf 7305703377987562766374) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 1008908577555300359) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 9150566939844758159404) (lf 12953559227) (lf 12953559227)) (node (lf 1843423) (lf 7305577262904345001996) (lf 1843423) (lf 1843423)) (node (lf 3522871) (lf 127556502880324) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 12013838499) (lf 1053965467436007520) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 8486457137089800208438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545428901930) (lf 101165002588180) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81605370723245044590002182) (lf 100059182333963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 8265123215508996046876) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097415308) (lf 8043735289215570313288) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16712007864) (lf 792718202718519322) (lf 16712007864) (lf 16712007864))) (node (node (lf 1252017190627065862) (lf 119852807651339) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3691421747) (lf 1117012562409111592) (lf 3691421747) (lf 3691421747)) (node (lf 14899888278) (lf 693629115311538184) (lf 14899888278) (lf 14899888278)) (node (lf 3195163) (lf 828759099868315690) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230797) (lf 954868679756480523) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732412989545260630046) (lf 864793387331960884) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345490593) (lf 7453178237092054122508) (lf 141302345490593) (lf 141302345490593)) (lf 3522881))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11611185285) (lf 981870486713860124) (lf 11611185285) (lf 11611185285)) (node (lf 5973286981) (lf 7527172404258653405242) (lf 5973286981) (lf 5973286981)) (node (lf 1941677) (lf 1044923084546768918) (lf 1941677) (lf 1941677))) (node (node (lf 1187857) (lf 123151745089547) (lf 1187857) (lf 1187857)) (node (lf 130304007577765) (lf 100059182432296) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 9150539935839179931724) (lf 16040714439) (lf 16040714439)) (node (lf 2105569) (lf 101165807681568) (lf 2105569) (lf 2105569))) (node (node (lf 10805764233) (lf 900819990092513334) (lf 10805764233) (lf 10805764233)) (node (lf 1499191) (lf 8264961094718503436332) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 828759097586614280) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 101166881636400) (lf 3227941) (lf 3227941))) (node (node (lf 4228112411) (lf 954873081225707592) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620096901280) (lf 1035937872303685684) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15772475619) (lf 828755799320117260) (lf 15772475619) (lf 15772475619)) (lf 3375437))))) (node (node (node (node (node (lf 90117) (lf 3260753) (lf 90117) (lf 90117)) (node (lf 10805829787) (lf 1008916274136809479) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 1008918473160097844) (lf 5033730115) (lf 5033730115)) (node (lf 15638225093) (lf 828759097855049740) (lf 15638225093) (lf 15638225093))) (node (node (lf 13490004101) (lf 3383707) (lf 13490004101) (lf 13490004101)) (node (lf 56628540153895) (lf 7084324429206577840156) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514274869385) (lf 8043699252721969889338) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960495) (lf 7453250300183650320406) (lf 7449960495) (lf 7449960495))) (node (node (lf 2214731785) (lf 136348502523944) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488486564) (lf 119852807651368) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510190665) (lf 9150593979034708475980) (lf 6510190665) (lf 6510190665)) (node (lf 3162371) (lf 127555698163744) (lf 3162371) (lf 3162371))) (node (node (lf 12416360585) (lf 954863182198259719) (lf 12416360585) (lf 12416360585)) (node (lf 11437512784544503578646) (lf 8264979109117012951084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 882806691161735176) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 891809489148756016) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 10625756967207516225564) (lf 1053954470104891403) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8338874188302428700867) (lf 7084387493895012302902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219110) (lf 5903651739295679725588) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 80999653353768227677749252) (lf 837755301926486044) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786647049) (lf 7822239228152575868956) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 8043681241621995257920) (lf 120410282221763) (lf 120410282221763)) (node (lf 958547) (lf 6272613645666841002010) (lf 958547) (lf 958547))) (node (node (lf 5570207763) (lf 981879282806915079) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 1116994970222805032) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 9150621011627589025888) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 101166076117028) (lf 3227913) (lf 3227913))) (node (node (lf 102815008792731) (lf 1116992771199516683) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 8043699245025388494892) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 1071984263790706696) (lf 14832803997) (lf 14832803997)) (node (lf 3260721) (lf 15570763864) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1409392645) (lf 3391851) (lf 1409392645) (lf 1409392645)) (node (lf 15100813457) (lf 1008926169741606919) (lf 15100813457) (lf 15100813457)) (node (lf 13758963909) (lf 8043681236124437119030) (lf 13758963909) (lf 13758963909)) (node (lf 1044962122311188646) (lf 720657310145576980) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7527046286980775231620) (lf 1053928084040663068) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 102816082649251) (lf 8633941003393546321948) (lf 102816082649251) (lf 102816082649251)) (node (lf 121509793849541) (lf 8486511185782886891584) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147495) (lf 747682206444732442) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122309) (lf 105562176487476) (lf 46732801122309) (lf 46732801122309)) (node (lf 3288670225) (lf 981896874993221672) (lf 3288670225) (lf 3288670225)) (node (lf 121510330671253) (lf 5903624711100845686792) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195157) (lf 882806693175001126) (lf 3195157) (lf 3195157))) (node (node (lf 10477894764999764770828) (lf 1053944574500093963) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12684992669) (lf 9150638997438796218412) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 8781316788803793485836) (lf 14967070879) (lf 14967070879)) (node (lf 3522875) (lf 1071984267951456326) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 12013887651) (lf 1053968763756265483) (lf 12013887651) (lf 12013887651)) (node (lf 13893181639) (lf 9150566945342316298294) (lf 13893181639) (lf 13893181639)) (node (lf 131407411765419) (lf 891794095985967124) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 109955994943495) (lf 1695889) (lf 1695889)) (node (lf 1351104630041640972) (lf 9150593952646429409308) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 909391) (lf 8265123239698251857992) (lf 909391) (lf 909391)) (node (lf 2105533) (lf 999900282681540634) (lf 2105533) (lf 2105533))) (node (node (lf 1237139) (lf 126453166161972) (lf 1237139) (lf 1237139)) (node (lf 3959840787) (lf 819749693805723692) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769429) (lf 828752500516749320) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440925) (lf 101166478983210) (lf 3440925) (lf 3440925))) (node (node (lf 8117288054694580748428) (lf 1008911876090232843) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1441187619047604256) (lf 900825483422728244) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140752589652128) (lf 6272613637970259607564) (lf 140752589652128) (lf 140752589652128)) (lf 3260741)))) (node (node (node (node (lf 155655) (lf 3490133) (lf 155655) (lf 155655)) (node (lf 14966579355) (lf 1035937872303685643) (lf 14966579355) (lf 14966579355)) (node (lf 6644359235) (lf 1008922871206674484) (lf 6644359235) (lf 6644359235)) (node (lf 15906709701) (lf 1044931879968833548) (lf 15906709701) (lf 15906709701))) (node (node (lf 106507) (lf 102263909990407) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 819740897712701468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514207752328) (lf 8265096210403906191418) (lf 110514207752328) (lf 110514207752328)) (node (lf 13503516619794991923246) (lf 1044931880639922198) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 270353) (lf 94567328546860) (lf 270353) (lf 270353)) (node (lf 8707709976289488437388) (lf 837769590141796392) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 794697) (lf 8486484175180238897236) (lf 794697) (lf 794697)) (node (lf 3252619) (lf 891800693055733792) (lf 3252619) (lf 3252619))) (node (node (lf 101165808402580) (lf 981884780365135883) (lf 101165808402580) (lf 101165808402580)) (node (lf 100617327796375) (lf 7822284272944942678060) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867162) (lf 127555697967112) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424553) (lf 1071953475720118320) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1204363) (lf 3277151) (lf 1204363) (lf 1204363)) (node (lf 10805829789) (lf 981901276059746388) (lf 10805829789) (lf 10805829789)) (node (lf 46734412128261) (lf 8043618185729653817398) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407277777123) (lf 6493947549655459119124) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95117487743109) (lf 900805696709787676) (lf 95117487743109) (lf 95117487743109)) (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 9150485886046581620800) (lf 129207314768067) (lf 129207314768067)) (node (lf 974899) (lf 7453205266386399789082) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 1008900883859898412) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 981890277923356712) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 765696606900404250) (lf 1728659) (lf 1728659)) (node (lf 3178765) (lf 1071984265669754916) (lf 3178765) (lf 3178765))) (node (node (lf 120409073885339) (lf 900822189384204346) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399583387) (lf 8265096202707324796972) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034719) (lf 6051198665889813790732) (lf 53332690034719) (lf 53332690034719)) (node (lf 3424565) (lf 108857557303358) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 1053962168901124186) (lf 1335331) (lf 1335331)) (node (lf 14295867589) (lf 9150485880549023481910) (lf 14295867589) (lf 14295867589)) (node (lf 136904835915977) (lf 765693306419363860) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647185) (lf 1116978478823964700) (lf 647185) (lf 647185)) (node (lf 8633859947400709554314) (lf 8265042150715703230492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 9150639008433912496192) (lf 121509793800333) (lf 121509793800333)) (node (lf 1693419988264583256) (lf 7231889373497756303386) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117108525670547) (lf 109955995041803) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766673) (lf 981901273039798312) (lf 106114751766673) (lf 106114751766673)) (node (lf 990909030104334484) (lf 675614716802023432) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3162391) (lf 999900283486847014) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305586188) (lf 1116994971498381370) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356244511) (lf 918834384642424884) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 6051225687487578062860) (lf 1826975) (lf 1826975)) (lf 3309887))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (node (lf 29139809902627) (lf 1117021359777448042) (lf 29139809902627) (lf 29139809902627)) (node (lf 1646665) (lf 9150620988537844842550) (lf 1646665) (lf 1646665)) (node (lf 1071986469458493610) (lf 1071938082557329428) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302663) (lf 116557292929064) (lf 1302663) (lf 1302663)) (node (lf 130304007577771) (lf 837764092583575592) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 8486511190180933402696) (lf 6375989319) (lf 6375989319)) (node (lf 140753327849660) (lf 7453376403172240179226) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 100615985488019) (lf 136347495333899) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824099) (lf 981879282806980652) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248956297288) (lf 828753600028393480) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3178785) (lf 1044943976610185258) (lf 3178785) (lf 3178785))) (node (node (lf 8117414157133615890572) (lf 1053947873035026443) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557105825) (lf 1008911876090232884) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024035) (lf 720652912099065868) (lf 6913024035) (lf 6913024035)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 35736342749213) (lf 1117002666804314123) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624713411) (lf 1008926169741606964) (lf 13624713411) (lf 13624713411)) (node (lf 129757943185572) (lf 101164465717260) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 1155211) (lf 774704900767711243) (lf 1155211) (lf 1155211)) (node (lf 819750800901554310) (lf 954848888547082268) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 9150566947541339553850) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943823) (lf 1044942875756363798) (lf 16040943823) (lf 16040943823))) (node (node (lf 11879456909) (lf 864785695783780396) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 981884780365135912) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 9150593983432754987092) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 828753601907441700) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 1008906381418037302) (lf 1269787) (lf 1269787)) (node (lf 101167352037526) (lf 7527172396562072010796) (lf 101167352037526) (lf 101167352037526)) (node (lf 15101305051) (lf 7305793433487435923464) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 891820490707484740) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 123708011454623) (lf 1008922871206674443) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953868503918762827780) (lf 7527136373262611120182) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 131407277777063) (lf 693635712381304852) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293049477) (lf 981870489734168604) (lf 95118293049477) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 8043618171436002656284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 9150503900445091135552) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13651122103079349665842) (lf 6272631660065350516762) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12013756563) (lf 1116987274648551468) (lf 12013756563) (lf 12013756563)) (node (lf 26941189365801) (lf 918844280247222312) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972369429) (lf 127555160940592) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326221) (lf 7453250308979743342630) (lf 3326221) (lf 3326221))) (node (node (lf 8043618172539944263818) (lf 954865384912748602) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103366643761306) (lf 8265123224305089069100) (lf 103366643761306) (lf 103366643761306)) (node (lf 1576312652513787934) (lf 828743704692031500) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3359031) (lf 130849266401342) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3441009) (lf 13221568645) (lf 13221568645)) (node (lf 2886000675) (lf 1035951068658057312) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 9150503894947532996662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076604459) (lf 101165002375188) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 3489988619) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 8265096193911231774748) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 8486421118188385828936) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303956185273) (lf 1044928582373425178) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 954848892909928580) (lf 116553870114827) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105564995960976) (lf 1008926169741606952) (lf 105564995960976) (lf 105564995960976)) (node (lf 14161600663) (lf 828747002958528520) (lf 14161600663) (lf 14161600663)) (node (lf 3293463) (lf 1044943976341749798) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 918839886428602432) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148511) (lf 1035927976698888244) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510338081) (lf 828747003226963980) (lf 6510338081) (lf 6510338081)) (lf 3440961))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 88253503491431971867082756) (lf 864776894657396764) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286983) (lf 8043645209526441345082) (lf 5973286983) (lf 5973286983)) (node (lf 15906726093) (lf 828747003898052630) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695903) (lf 119856096297000) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 981879282806915112) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 8265096220299510841420) (lf 14966972619) (lf 14966972619)) (node (lf 2097374) (lf 828753601639006240) (lf 2097374) (lf 2097374))) (node (node (lf 10805764245) (lf 864791188308672523) (lf 10805764245) (lf 10805764245)) (node (lf 1387172460461703188) (lf 7379517379178834346028) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1558297154224275530) (lf 6494019600652427411464) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293473) (lf 882806693846089776) (lf 3293473) (lf 3293473))) (node (node (lf 4228128799) (lf 918844280247222279) (lf 4228128799) (lf 4228128799)) (node (lf 141300197630113) (lf 954873077803057204) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925347) (lf 1044925282898968588) (lf 1925347) (lf 1925347)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 53330676293661) (lf 981896874993221643) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 1053965465221333044) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1044943974596919308) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 85771235524636) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 1116978477548339228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 9150620990736868098106) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1076488969238724782) (lf 127553415872534) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 792721505079361672) (lf 954857684640038919) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7449468971) (lf 900822184887795752) (lf 7449468971) (lf 7449468971)) (node (lf 6107586627) (lf 8634085152666482901082) (lf 6107586627) (lf 6107586627)) (node (lf 3547567) (lf 1044928583044513828) (lf 3547567) (lf 3547567))) (node (node (lf 50031738740763) (lf 1053942375476805643) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 8486403088396713525292) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 891787498916200456) (lf 15101305045) (lf 15101305045)) (node (lf 3440941) (lf 1071964475802632260) (lf 3440941) (lf 3440941)))) (node (node (node (lf 872488965) (lf 3408231) (lf 872488965) (lf 872488965)) (node (lf 106113677893777) (lf 1117009263874179079) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289283) (lf 8633941017687197483062) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 6272613642368306118676) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 1008892084880637963) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 7822284264148849655836) (lf 129204361732267) (lf 129204361732267)) (node (lf 5167996941) (lf 8634031095177303195712) (lf 5167996941) (lf 5167996941)) (node (lf 15168323762) (lf 738675007189975066) (lf 15168323762) (lf 15168323762))) (node (node (lf 29139004465171) (lf 100059182432267) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605737) (lf 1035937872303685672) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308434414017740820) (lf 6272523563778688778248) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260687) (lf 7453277330577507614758) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 1008908577555300363) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 8486511174787770613804) (lf 12685107373) (lf 12685107373)) (node (lf 15101321375) (lf 7453151215494289850380) (lf 15101321375) (lf 15101321375)) (node (lf 3359035) (lf 1044946177512521798) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 1117015860944044039) (lf 15235063971) (lf 15235063971)) (node (lf 12027736542807803314182) (lf 8634031089679745056822) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1630361895557480490) (lf 127555698065428) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187979) (lf 100064886702120) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 8486484144393913319452) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 8265096218100487585864) (lf 1695823) (lf 1695823)) (node (lf 140754200363192) (lf 101165405028378) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1252030384766599174) (lf 119856096297012) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 3959857203) (lf 1035951066443415592) (lf 3959857203) (lf 3959857203)) (node (lf 14094483606) (lf 6272613635771236352008) (lf 14094483606) (lf 14094483606)) (node (lf 3244315) (lf 792726997066711082) (lf 3244315) (lf 3244315))) (node (node (lf 88521223348365) (lf 954868683447631936) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 900822184887795764) (lf 1581121) (lf 1581121)) (node (lf 140752589668572) (lf 693631314334793740) (lf 140752589668572) (lf 140752589668572)) (lf 3547567))) (node (node (node (lf 9740205138888510980100) (lf 3441021) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 94569074278532) (lf 1008892084880736284) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899512329) (lf 7822320309438543102010) (lf 4899512329) (lf 4899512329)) (node (lf 15906480301) (lf 6272631657866327261206) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140957193) (lf 123154631229480) (lf 1140957193) (lf 1140957193)) (node (lf 103915728511117) (lf 102258474123304) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 8265123241897275113548) (lf 16040845519) (lf 16040845519)) (node (lf 2105537) (lf 891813892027105312) (lf 2105537) (lf 2105537))) (node (node (lf 12416458903) (lf 900819985864507403) (lf 12416458903) (lf 12416458903)) (node (lf 34638307680279) (lf 8633895976193365557292) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765570287405265141786) (lf 7231916385199915925512) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309861) (lf 127555698294832) (lf 3309861) (lf 3309861))) (node (node (lf 6375596059) (lf 954873077803057163) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620096835744) (lf 1053952271081603124) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15504007363) (lf 765688906628022284) (lf 15504007363) (lf 15504007363)) (lf 3490125))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 10805829783) (lf 1008916276754251848) (lf 10805829783) (lf 10805829783)) (node (lf 5570601027) (lf 1053954470104891444) (lf 5570601027) (lf 5570601027)) (node (lf 15638225061) (lf 792710504392294412) (lf 15638225061) (lf 15638225061))) (node (node (lf 13490069641) (lf 9060024331) (lf 13490069641) (lf 13490069641)) (node (lf 56628540203047) (lf 8043555121041219354652) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147913) (lf 8265060181606887161914) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927759) (lf 1044928582104989718) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473609) (lf 136347495235595) (lf 3288473609) (lf 3288473609)) (node (lf 8707655931444491223180) (lf 123151745187880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 630857) (lf 9150621000632472748108) (lf 630857) (lf 630857)) (node (lf 3187075) (lf 882793492458749984) (lf 3187075) (lf 3187075))) (node (node (lf 12416458889) (lf 954863185621057590) (lf 12416458889) (lf 12416458889)) (node (lf 11437512780695877238806) (lf 9150422824656682041388) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 891813890416492552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 1044943977012838448) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919820304) (lf 1053954472319729740) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 7379535399074901999670) (lf 1613893) (lf 1613893)) (node (lf 13208364209366475784230) (lf 6051225691885624573972) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 81000833945388945089052676) (lf 864776894657298443) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1333091880732508196) (lf 8043600157037493141532) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129206375243971) (lf 8265042170506912530496) (lf 129206375243971) (lf 129206375243971)) (node (lf 958515) (lf 828750302701420570) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 981879282806915083) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 900825483422728232) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 9150639026026098540640) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 101166076330020) (lf 3260681) (lf 3260681))) (node (node (lf 120407194837147) (lf 1116992772475125814) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629418) (lf 8265060173910305767468) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832738461) (lf 5534689831825006821388) (lf 14832738461) (lf 14832738461)) (node (lf 3309873) (lf 127558248497246) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 3441003) (lf 2483134469) (lf 2483134469)) (node (lf 15101075617) (lf 1008926169741606923) (lf 15101075617) (lf 15101075617)) (node (lf 14295834821) (lf 8265042165009354391606) (lf 14295834821) (lf 14295834821)) (node (lf 1071983720075411622) (lf 828752501322055700) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 139275) (lf 1116978477548142599) (lf 139275) (lf 139275)) (node (lf 129205167055019) (lf 9150449837458353291292) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886871749) (lf 8634085138372831739968) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147447) (lf 6494019610548032061466) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 105557411659787) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362477585) (lf 1008918473160097832) (lf 4362477585) (lf 4362477585)) (node (lf 120960574963908) (lf 6493920521460625080328) (lf 120960574963908) (lf 120960574963908)) (node (lf 3227925) (lf 891813892429758502) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305635348) (lf 1053944576715079738) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864795044787617948) (lf 837769590141796404) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14967070927) (lf 5682272791614206427148) (lf 14967070927) (lf 14967070927)) (node (lf 3162431) (lf 127556905533514) (lf 3162431) (lf 3162431)))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 15235113123) (lf 1117019159478976519) (lf 15235113123) (lf 15235113123)) (node (lf 15503794375) (lf 8486511180285328752694) (lf 15503794375) (lf 15503794375)) (node (lf 129207851638955) (lf 1044943975133790228) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302667) (lf 109960223064104) (lf 1302667) (lf 1302667)) (node (lf 1351106279510409228) (lf 9150620974244193681436) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5302214727) (lf 8486484168583169130568) (lf 5302214727) (lf 5302214727)) (node (lf 1941725) (lf 127555698114586) (lf 1941725) (lf 1941725))) (node (node (lf 12282224791) (lf 128649974415371) (lf 12282224791) (lf 12282224791)) (node (lf 12550856883) (lf 900814488306352172) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865737) (lf 7305649318299359805448) (lf 66526426865737) (lf 66526426865737)) (node (lf 3473693) (lf 127555698245674) (lf 3473693) (lf 3473693))) (node (node (lf 8117414157133615939732) (lf 1008911878976176192) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926222913568) (lf 918839882200645684) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 828750301761896460) (lf 1859683) (lf 1859683)) (lf 3342661)))) (node (node (node (node (lf 155659) (lf 3539285) (lf 155659) (lf 155659)) (node (lf 14966579351) (lf 1053952273296474184) (lf 14966579351) (lf 14966579351)) (node (lf 5570650179) (lf 1035944469373550644) (lf 5570650179) (lf 5570650179)) (node (lf 15637979301) (lf 101164465504268) (lf 15637979301) (lf 15637979301))) (node (node (lf 221195) (lf 116557561364487) (lf 221195) (lf 221195)) (node (lf 100617059360931) (lf 837755296490618908) (lf 100617059360931) (lf 100617059360931)) (node (lf 127556839325832) (lf 8486457139288823463994) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943847) (lf 999900282413105174) (lf 16040943847) (lf 16040943847))) (node (node (lf 401425) (lf 819749693805658123) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 864791188308672552) (lf 1433647) (lf 1433647)) (node (lf 6510157841) (lf 9150566961834990714964) (lf 6510157841) (lf 6510157841)) (node (lf 3260675) (lf 1044943975939096608) (lf 3260675) (lf 3260675))) (node (node (lf 101165137297544) (lf 981884783653765174) (lf 101165137297544) (lf 101165137297544)) (node (lf 101167352135846) (lf 8043645201829859950636) (lf 101167352135846) (lf 101167352135846)) (node (lf 999920078253801626) (lf 1071957875511640072) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3457321) (lf 1071984266475061296) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 123705863954589) (lf 981901276328181844) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926090784102505085681668) (lf 8264979114614571089974) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 828747003763834900) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 95118293082253) (lf 954848891969896476) (lf 95118293082253) (lf 95118293082253)) (node (lf 58826892337187) (lf 7084387479601361141788) (lf 58826892337187) (lf 58826892337187)) (node (lf 8043708269824413548682) (lf 7822338327135587500096) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 720660608680460314) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1035922479140667403) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 1008911876090232872) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 909811794976522266) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 6494019617145101828134) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 918836587625283642) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 8486457131592242069548) (lf 102816351084699) (lf 102816351084699)) (node (lf 1576312652513886286) (lf 6124985642184786214924) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3473717) (lf 127556636950590) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 2617548835) (lf 1117012562409111559) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 7822338321638029361206) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016073) (lf 1044928581970771988) (lf 16712016073) (lf 16712016073))) (node (node (lf 253963) (lf 94560953106443) (lf 253963) (lf 253963)) (node (lf 8633913991695816810634) (lf 8486403079600620503068) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130305886822541) (lf 7822338331533634011208) (lf 130305886822541) (lf 130305886822541)) (node (lf 206716307161204) (lf 7305676349792728727578) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10537312389) (lf 112155286732811) (lf 10537312389) (lf 10537312389)) (node (lf 864788446912544912) (lf 1008922871206674472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120960574849172) (lf 5903651732698609958920) (lf 120960574849172) (lf 120960574849172)) (node (lf 3211543) (lf 127555698212902) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397525) (lf 900825483422728199) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211759) (lf 954863182198259764) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 6125012663782550487052) (lf 1843297) (lf 1843297)) (lf 3350935))) (node (node (node (lf 1122439) (lf 3506553) (lf 1122439) (lf 1122439)) (node (lf 29140078338083) (lf 85765396955164) (lf 29140078338083) (lf 29140078338083)) (node (lf 4899528773) (lf 9150639002936354357302) (lf 4899528773) (lf 4899528773)) (node (lf 1062978719843958954) (lf 6051225692985136201750) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433735) (lf 116553870016523) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 900814488306286632) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 8634085142770878251080) (lf 7449731143) (lf 7449731143)) (node (lf 17248936159) (lf 1044943975536443418) (lf 17248936159) (lf 17248936159))) (node (node (lf 10671546515) (lf 136348770959412) (lf 10671546515) (lf 10671546515)) (node (lf 12550824083) (lf 1008900880973856812) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 7305658325498614562824) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 1044946175633473578) (lf 3211553) (lf 3211553))) (node (node (lf 1302559) (lf 1053947875249963072) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 1035933474257109044) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459523) (lf 1044923083875680268) (lf 7181459523) (lf 7181459523)) (lf 3260743)))) (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 53328528793629) (lf 1117002668079775816) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161584323) (lf 1035947767908483124) (lf 14161584323) (lf 14161584323)) (node (lf 127558517031076) (lf 127555697999884) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 1269899) (lf 774704907143184412) (lf 1269899) (lf 1269899)) (node (lf 1035923583015338118) (lf 981870486713958428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 8486511182484352008250) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 891795195497594902) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715081) (lf 900814488306286603) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 1008906378532012072) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 9150621005030519259220) (lf 6107603027) (lf 6107603027)) (node (lf 3416479) (lf 1044926384021225508) (lf 3416479) (lf 3416479))) (node (node (lf 50029859676187) (lf 1035927978913873974) (lf 50029859676187) (lf 50029859676187)) (node (lf 100617260679318) (lf 7822320301741961707564) (lf 100617260679318) (lf 100617260679318)) (node (lf 14832853205) (lf 882780299661443080) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 909834889216999492) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 10805813393) (lf 1008922874092453972) (lf 10805813393) (lf 10805813393)) (node (lf 112713432342723) (lf 7822284278442500816950) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608413863) (lf 1044919785877618708) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479093893) (lf 981870486713761803) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 8264979100320919928860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 8043735284817523802176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859795) (lf 6493992588950267789338) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 1116987273641295883) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 954873077803057192) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972254741) (lf 5460866824533992112136) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162383) (lf 828759099599880230) (lf 3162383) (lf 3162383))) (node (node (lf 8043618171440365453450) (lf 981886979388424203) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 846779546229620890) (lf 8486484153190006341676) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321435) (lf 666609714825691148) (lf 15101321435) (lf 15101321435)) (node (lf 3408183) (lf 130857453862974) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 11208532131) (lf 1035951066443415563) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 8043735279319965663286) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 882806691967041556) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647199) (lf 9328558120) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 8486457122796149047324) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464460) (lf 8633995070778330677320) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17181909224) (lf 7231916395095520575514) (lf 17181909224) (lf 17181909224))) (node (node (lf 1237015) (lf 116557561364532) (lf 1237015) (lf 1237015)) (node (lf 105564995944592) (lf 1035947767908483112) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966907031) (lf 7305604282303086018568) (lf 14966907031) (lf 14966907031)) (node (lf 3326231) (lf 127554489614374) (lf 3326231) (lf 3326231))) (node (node (lf 121506572230805) (lf 954868679756480519) (lf 121506572230805) (lf 121506572230805)) (node (lf 96111964126363120197550110) (lf 1053942375476805684) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510288929) (lf 693631312589963276) (lf 6510288929) (lf 6510288929)) (lf 3473729))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 10773096719422698307588) (lf 900805692213231644) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4899528713) (lf 8265006138411358617658) (lf 4899528713) (lf 4899528713)) (node (lf 15906726061) (lf 7453178242589612261398) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695919) (lf 123151745089543) (lf 1695919) (lf 1695919)) (node (lf 103915728511141) (lf 1008900880973791272) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 8486457149184428113996) (lf 16040714443) (lf 16040714443)) (node (lf 1949918) (lf 7305703374689027883040) (lf 1949918) (lf 1949918))) (node (node (lf 10134659209) (lf 864791193341919286) (lf 10134659209) (lf 10134659209)) (node (lf 11363716796102272647188) (lf 7822239236948668891180) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1558297154224275482) (lf 828755799051681800) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326241) (lf 891813893100847152) (lf 3326241) (lf 3326241))) (node (node (lf 6375612447) (lf 918844284206678088) (lf 6375612447) (lf 6375612447)) (node (lf 869298094524989600) (lf 981894675969933364) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1859779) (lf 6494001588452941152268) (lf 1859779) (lf 1859779)) (lf 3195211)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 53330676293649) (lf 1008918475777507404) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 1117015860944044084) (lf 15235342531) (lf 15235342531)) (node (lf 65428391780423) (lf 6493929535256949604372) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 24740957921293) (lf 819740903148535836) (lf 24740957921293) (lf 24740957921293)) (node (lf 26940786663461) (lf 6863008536317934354460) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385855918090) (lf 9150639005135377612858) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 909361) (lf 1071984264730230806) (lf 909361) (lf 909361))) (node (node (lf 1204243) (lf 954857688062918700) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 954865381221548072) (lf 4228243495) (lf 4228243495)) (node (lf 6107586579) (lf 9150593986731289870426) (lf 6107586579) (lf 6107586579)) (node (lf 3383707) (lf 828759099465662500) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 1053942377691824182) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 8633977040986658373676) (lf 16711688377) (lf 16711688377)) (node (lf 15101305037) (lf 8191246156226359771144) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 108863999901766) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3424615) (lf 1409359877) (lf 1409359877)) (node (lf 123705863938193) (lf 1117009264881107028) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758931139) (lf 9150449851752004452406) (lf 13758931139) (lf 13758931139)) (node (lf 131407143297191) (lf 828750302298767380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7526974222789667537028) (lf 1008892087766876188) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102815948431523) (lf 8043645193033766928412) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 9150539929242110165056) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 6272640667264605274138) (lf 991349) (lf 991349))) (node (node (lf 46732801122323) (lf 100064886702132) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703017) (lf 1053952271081603112) (lf 3288703017) (lf 3288703017)) (node (lf 12544308436063486509076) (lf 7305541231908302716936) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3293455) (lf 792724799788285990) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 1008908580441292858) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107357) (lf 8634085127377715462188) (lf 12685107357) (lf 12685107357)) (node (lf 15101321423) (lf 666609716570521612) (lf 15101321423) (lf 15101321423)) (node (lf 3391803) (lf 127556637098054) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (node (lf 11476983971) (lf 1117015861950873696) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 9150539923744552026166) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407546245291) (lf 81369766543380) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187975) (lf 102263909990440) (lf 1187975) (lf 1187975)) (node (lf 11068262641749675245580) (lf 9150566931048665137180) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 647243) (lf 8486457146985404858440) (lf 647243) (lf 647243)) (node (lf 3113076) (lf 891813891624452122) (lf 3113076) (lf 3113076))) (node (node (lf 1252030385236402182) (lf 123151745187847) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 3557187603) (lf 1117015860944044072) (lf 3557187603) (lf 3557187603)) (node (lf 14899789974) (lf 828750301493461000) (lf 14899789974) (lf 14899789974)) (node (lf 3277083) (lf 1044931881982099498) (lf 3277083) (lf 3277083))) (node (node (lf 103914654638221) (lf 981890277923356683) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356162593) (lf 954865381221548084) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095008) (lf 1044919785340747788) (lf 123709958095008) (lf 123709958095008)) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 1053928081825529884) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 8043681238323460374586) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 828753600967917590) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 126450682626059) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577741) (lf 105557411659816) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770998051014) (lf 9150566957436944203852) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17249018081) (lf 909828290536620064) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416376969) (lf 900819990360948790) (lf 12416376969) (lf 12416376969)) (node (lf 34638307581975) (lf 9150404810258172526636) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350219) (lf 7305703361494888349704) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162407) (lf 1071957878195994672) (lf 3162407) (lf 3162407))) (node (node (lf 4228112407) (lf 981894678989979720) (lf 4228112407) (lf 4228112407)) (node (lf 1153027619828400288) (lf 1117002666804314164) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504007331) (lf 7453250294686092181516) (lf 15504007331) (lf 15504007331)) (lf 3178833))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 14966595743) (lf 1008916274136809483) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 1117004865827602484) (lf 5033746499) (lf 5033746499)) (node (lf 15906660549) (lf 7231916387398939181068) (lf 15906660549) (lf 15906660549))) (node (node (lf 900799099506311300) (lf 100064886702087) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 88858040197222780681601030) (lf 8633850931400998748188) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595131529) (lf 9150503897146556252218) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927727) (lf 7231916392896497319958) (lf 7449927727) (lf 7449927727))) (node (node (lf 139273) (lf 136348770959400) (lf 139273) (lf 139273)) (node (lf 8707709976289488486540) (lf 126450682724392) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5167980561) (lf 9150639015030982262860) (lf 5167980561) (lf 5167980561)) (node (lf 3195139) (lf 127554086748192) (lf 3195139) (lf 3195139))) (node (node (lf 828750302433935496) (lf 954863182198259723) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 101717107957927) (lf 7379562415175108132908) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 909828288926007304) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 1044946176036126768) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (node (lf 10625756967207516225552) (lf 1117004865827602443) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 46734412128323) (lf 7527109351664846848054) (lf 46734412128323) (lf 46734412128323)) (node (lf 13208400238163494748198) (lf 6125012668180596998164) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81000834017446539126980612) (lf 864776899690758172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1333088032240467976) (lf 8264961085922410414108) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 129207314784459) (lf 8486403099391829803072) (lf 129207314784459) (lf 129207314784459)) (node (lf 974947) (lf 720660606935629850) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 981879286095626284) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 918839882200645672) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 9150639029324633423974) (lf 1794259) (lf 1794259)) (node (lf 3293449) (lf 127555698196516) (lf 3293449) (lf 3293449))) (node (node (lf 102814874558611) (lf 864793387331960843) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629402) (lf 9150503889449974857772) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8265136760400524181660) (lf 5682263784414951669772) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3375413) (lf 130857454469230) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3457387) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454609) (lf 1008926172627337306) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111478853765) (lf 8486403093894271664182) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712016103) (lf 828753600833699860) (lf 16712016103) (lf 16712016103))) (node (node (lf 139271) (lf 1116978478555529244) (lf 139271) (lf 139271)) (node (lf 129205167022243) (lf 7822320292945868685340) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713566560397) (lf 9150593972437638709312) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 828755800259641370) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 105562444922932) (lf 10537312403) (lf 10537312403)) (node (lf 91880723694654925561987088) (lf 1035940071326973992) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120960574963860) (lf 6272568599774962565128) (lf 120960574963860) (lf 120960574963860)) (node (lf 3277077) (lf 909828290939273254) (lf 3277077) (lf 3277077))) (node (node (lf 1279039888305635340) (lf 1116994971229945914) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244535) (lf 864791188308672564) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 1044917586317459468) (lf 14967070879) (lf 14967070879)) (node (lf 3244351) (lf 130857453863000) (lf 3244351) (lf 3244351)))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 8338730055520019054755) (lf 1117019159478976523) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 8634085132875273601078) (lf 15503777987) (lf 15503777987)) (node (lf 1071986469458690250) (lf 8781541973183208931348) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433739) (lf 109955994943499) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 9150638988642703196188) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 8634058121173113978952) (lf 6375989323) (lf 6375989323)) (node (lf 1941693) (lf 909811792090742810) (lf 1941693) (lf 1941693))) (node (node (lf 1302679) (lf 136347495333895) (lf 1302679) (lf 1302679)) (node (lf 12282388643) (lf 918828887084269612) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 1044925282630533128) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490077) (lf 909820588183765034) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615939724) (lf 1035933474257109003) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171377) (lf 954868679756480564) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181492323) (lf 720652910354235404) (lf 7181492323) (lf 7181492323)) (lf 3162439)))) (node (node (node (node (lf 286731) (lf 3178841) (lf 286731) (lf 286731)) (node (lf 999887088878043286) (lf 1117002666804314119) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 6644392003) (lf 1053958868151468084) (lf 6644392003) (lf 6644392003)) (node (lf 15906414757) (lf 882806691430170636) (lf 15906414757) (lf 15906414757))) (node (node (lf 352267) (lf 85770966990876) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 864776894657495068) (lf 127005875298467) (lf 127005875298467)) (node (lf 127556839309448) (lf 9150539925943575281722) (lf 127556839309448) (lf 127556839309448)) (node (lf 131407411994831) (lf 127555698081814) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9731940489) (lf 819749699509993516) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 900819985864507432) (lf 3288719403) (lf 3288719403)) (node (lf 598033) (lf 8486511196778003169364) (lf 598033) (lf 598033)) (node (lf 3293443) (lf 1071984265401319456) (lf 3293443) (lf 3293443))) (node (node (lf 101165808402568) (lf 1008906381149601846) (lf 101165808402568) (lf 101165808402568)) (node (lf 101167352135830) (lf 8265006130714777223212) (lf 101167352135830) (lf 101167352135830)) (node (lf 990912328639266970) (lf 891787497708175368) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162411) (lf 12348751934) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3342687) (lf 1597579) (lf 1597579)) (node (lf 12953329823) (lf 1008922871206674439) (lf 12953329823) (lf 12953329823)) (node (lf 11953832472922519257092) (lf 9150422830154240180278) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108608643239) (lf 693635710636474388) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112710479126669) (lf 954848888546885643) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831877675) (lf 7379535384781250838556) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634004080183119200394) (lf 8265060184905422045248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 811059) (lf 1044923084815204378) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 1053936877918584843) (lf 10403111059) (lf 10403111059)) (node (lf 1071953480082866342) (lf 1053947873035026472) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14698569875) (lf 792724801734443046) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 828755801064947750) (lf 3244301) (lf 3244301))) (node (node (lf 6862900449933387776138) (lf 954865384644313146) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103366643826858) (lf 8634031084182186917932) (lf 103366643826858) (lf 103366643826858)) (node (lf 12913153249393756454942) (lf 6272559594774731063308) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3506485) (lf 127556905418814) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (node (lf 2885984291) (lf 1117012562409111563) (lf 2885984291) (lf 2885984291)) (node (lf 13758931077) (lf 8043699250522946633782) (lf 13758931077) (lf 13758931077)) (node (lf 136355080093896) (lf 792714902438805524) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385035) (lf 94567328481320) (lf 385035) (lf 385035)) (node (lf 8633913990596238000266) (lf 9150485866255372320796) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062970472097464516) (lf 8043699260418551283784) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1693419988264583256) (lf 7453250302382673575962) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295474325) (lf 112159514787892) (lf 14295474325) (lf 14295474325)) (node (lf 105564995961004) (lf 1053958868151468072) (lf 105564995961004) (lf 105564995961004)) (node (lf 14967005383) (lf 6125012661583527231496) (lf 14967005383) (lf 14967005383)) (node (lf 3227927) (lf 1071957877524906022) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397517) (lf 900825487650652224) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211743) (lf 981884780365135924) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510338137) (lf 6272586616372495335436) (lf 6510338137) (lf 6510338137)) (lf 3375425))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (node (lf 29140078370853) (lf 819740897712603164) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 7379562422871689527354) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071985919098699946) (lf 6125012669280108625942) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695879) (lf 116557561364520) (lf 1695879) (lf 1695879)) (node (lf 130303739125925) (lf 918828887084204072) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 9150593976835685220424) (lf 7449862223) (lf 7449862223)) (node (lf 17181819102) (lf 127553684307994) (lf 17181819102) (lf 17181819102))) (node (node (lf 12282159251) (lf 837769590141796363) (lf 12282159251) (lf 12282159251)) (node (lf 837769598262853778) (lf 1116987273641361452) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232909905995) (lf 747672310840082440) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244321) (lf 127554758049834) (lf 3244321) (lf 3244321))) (node (node (lf 2214846491) (lf 1116998268757737483) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 1116998268757737524) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181459491) (lf 6272631652368769122316) (lf 7181459491) (lf 7181459491)) (lf 3293511)))) (node (node (node (node (lf 548899) (lf 3342681) (lf 548899) (lf 548899)) (node (lf 35736342732817) (lf 954875280248963148) (lf 35736342732817) (lf 35736342732817)) (node (lf 15235326147) (lf 1117012562409111604) (lf 15235326147) (lf 15235326147)) (node (lf 129757540286628) (lf 76971720032268) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 1400971) (lf 85770967089180) (lf 1400971) (lf 1400971)) (node (lf 1035927981061849222) (lf 1008892084880834588) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979607107) (lf 8634085135074296856634) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040911055) (lf 1044943975268007958) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456905) (lf 900814492802809900) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 1035927976698888232) (lf 3154468903) (lf 3154468903)) (node (lf 5704933443) (lf 9150639019429028773972) (lf 5704933443) (lf 5704933443)) (node (lf 3449251) (lf 6494019616045590200356) (lf 3449251) (lf 3449251))) (node (node (lf 50029725442067) (lf 1035927976698888203) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526455) (lf 8043681230626878980140) (lf 12953526455) (lf 12953526455)) (node (lf 14832853197) (lf 1044942874816839688) (lf 14832853197) (lf 14832853197)) (node (lf 3375405) (lf 107764488273988) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 1035944469373550603) (lf 12953329821) (lf 12953329821)) (node (lf 117111478853827) (lf 8043645207327418089526) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526599) (lf 6051252713483388846100) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552835717) (lf 981870490002604060) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 9150422815860589019164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 8265096213702441074752) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 828752501724708890) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 1116987274916986924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719401) (lf 981894675969933352) (lf 3288719401) (lf 3288719401)) (node (lf 12544308436063486623812) (lf 5682227753418909384712) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211535) (lf 7231916401692590342182) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539877081226) (lf 981886982677020730) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816283967642) (lf 8634058105779951190060) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321435) (lf 7231790286609372577804) (lf 15101321435) (lf 15101321435)) (node (lf 3424567) (lf 891820484265033796) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 11476967587) (lf 1053965465221333003) (lf 11476967587) (lf 11476967587)) (node (lf 12027628456416746422278) (lf 8265096208204882935862) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1630363545429098538) (lf 891813891221798932) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647215) (lf 100064618266664) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 9150539909450900865052) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 9150503904843137646664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17181909176) (lf 7453277323980437848090) (lf 17181909176) (lf 17181909176))) (node (node (lf 10256632915856606773254) (lf 119855827861556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466419) (lf 1053962166686400552) (lf 1466419) (lf 1466419)) (node (lf 14899888326) (lf 7453178234893030866952) (lf 14899888326) (lf 14899888326)) (node (lf 3162395) (lf 1071984265803972646) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186381) (lf 954868683179196480) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732417495893667069982) (lf 1116992771199516724) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315872) (lf 7305604284502109274124) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506497))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611185315) (lf 954848888546983964) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 9150449853951027707962) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941709) (lf 1044919786011836438) (lf 1941709) (lf 1941709))) (node (node (lf 7600842271574581133446) (lf 123154362794024) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 1116987273641295912) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 8634031101774372962380) (lf 14966972615) (lf 14966972615)) (node (lf 2105593) (lf 1044931881311010848) (lf 2105593) (lf 2105593))) (node (node (lf 12416376981) (lf 900819985864507399) (lf 12416376981) (lf 12416376981)) (node (lf 1387172460461588500) (lf 8043600165833586163756) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1558297154224209946) (lf 765686707604766728) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195173) (lf 909828291610361904) (lf 3195173) (lf 3195173))) (node (node (lf 2080595991) (lf 918844284475113544) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620096901296) (lf 1008916274136809524) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1859747) (lf 828753600296828940) (lf 1859747) (lf 1859747)) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 10625612834976808796176) (lf 1008918476045942860) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 1117019159478976564) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 828744804740546580) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 24740957888517) (lf 819740903416971292) (lf 24740957888517) (lf 24740957888517)) (node (lf 22542605918217) (lf 7084369465202851627036) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 7527172407557188288576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 24696963120) (lf 6051252716781923729434) (lf 24696963120) (lf 24696963120))) (node (node (lf 1543675923) (lf 954857684640038923) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 981886979388424232) (lf 7449468967) (lf 7449468967)) (node (lf 1745107) (lf 9150621008329054142554) (lf 1745107) (lf 1745107)) (node (lf 3178761) (lf 792723698531827748) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 1116992771199516679) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136352328261814) (lf 9150485875051465343020) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 1044943974328483848) (lf 15101304989) (lf 15101304989)) (node (lf 3506477) (lf 127556637884486) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454621) (lf 1117009263874179083) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295802051) (lf 7527172402059630149686) (lf 14295802051) (lf 14295802051)) (node (lf 1071984270166999238) (lf 720657308400746516) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 7527046280383705464964) (lf 1035913683047514123) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204227498147) (lf 8265006121918684200988) (lf 129204227498147) (lf 129204227498147)) (node (lf 5167947789) (lf 8265123235300205346880) (lf 5167947789) (lf 5167947789)) (node (lf 958549) (lf 828753601236353050) (lf 958549) (lf 958549))) (node (node (lf 29139004465157) (lf 102263641554996) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362477613) (lf 1117002666804314152) (lf 4362477613) (lf 4362477613)) (node (lf 121510330785989) (lf 630578720528236552) (lf 121510330785989) (lf 121510330785989)) (node (lf 3326223) (lf 1044931881713664038) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 1035930175722176523) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559213) (lf 9150593961442522431532) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 8191020978444014092300) (lf 15101321375) (lf 15101321375)) (node (lf 3440955) (lf 1071965570348023878) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3473779) (lf 13221798021) (lf 13221798021)) (node (lf 12013854883) (lf 1117015860944044043) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 8265123229802647207990) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411962059) (lf 127553281441812) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302673) (lf 105557411561483) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458404) (lf 8486511165991677591580) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 647239) (lf 8634031099575349706824) (lf 647239) (lf 647239)) (node (lf 2105581) (lf 909828290133966874) (lf 2105581) (lf 2105581))) (node (node (lf 10256632915856606773254) (lf 123154631229492) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959873587) (lf 1117019159478976552) (lf 3959873587) (lf 3959873587)) (node (lf 122059885166742) (lf 7305631303900850290696) (lf 122059885166742) (lf 122059885166742)) (node (lf 3375389) (lf 101166478770218) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682637) (lf 981890281211904064) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926223028272) (lf 1008908577555300404) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564941984) (lf 6051252709085342334988) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195205))) (node (node (node (lf 9740205152083120300038) (lf 3506557) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 30239724216359) (lf 1116978477548240924) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286921) (lf 8265042167208377647162) (lf 5973286921) (lf 5973286921)) (node (lf 7449960551) (lf 6494019608349008805910) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288473613) (lf 126453166161960) (lf 3288473613) (lf 3288473613)) (node (lf 130303739076749) (lf 109955995041832) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510207053) (lf 8486511192379956658252) (lf 6510207053) (lf 6510207053)) (node (lf 17249018049) (lf 101165807894560) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805747849) (lf 918834388602028086) (lf 10805747849) (lf 10805747849)) (node (lf 65425170161687) (lf 7379535393577343860780) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610379350171) (lf 792708307113869320) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211559) (lf 882802288551772208) (lf 3211559) (lf 3211559))) (node (node (lf 6375596055) (lf 981894675969933323) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 954875276826345524) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 765688908372852748) (lf 15772442819) (lf 15772442819)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p37434 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c43ab512b811603fc16d8045014544a608f8156a24f0c240898352a24b0e5c1a95123825200da890c32506a1447e10280f6a23b05d42ad473b88ca156a06cc0d90e76212c41585ae8f231e4415b4fe5812e3f9288dc06d00a2021a88cc73b01b143ae24280868efb1df4053474f864e0d4a3a3c84b0e8d1ce603280d900ca1ce4430874f21d6055a88bc3dd043d445604790b08fd7036439c88610fd643c2889c7e70e3d1c4603280910e2243ca888c7db0fb20f92887d0cb044d127e203849ea0e70c5c839510d8fd21fd643987f4a217025c19180f689630264258473581b21cd439c887110c21c7c3f5807b0012115a25ac09909694426038832501ed441e23d8510a20b01fc881d0b5044d43f60fc808d21f9440607190ff81ea0d423c2c37d0f0943f609290fb86fa42c287cc03b014d43de0718352a1e71374032840721e543d603290f388ea1162877d0ef01b143c6032847508b943be39c872300f91cfe39f80d8a1db0b4c1a8415980ca056224fc653093d43ae1bc829286ff1c8c400437b86fe0dec7f350e98e6a036283ad0750511216e43c885b0d65439e032829f007e01e284fc1ed01be03c41eb908187b60d4a3c2c065213e20b43c282870026001c840509f80ca1c9c3a9909ea1cb01940ae47c990961f22843c0d9210e089a871c0df01e20d4a846c01901b242343834795905a1e52848c09721211f8643087e0a1c3095c18347f18f9a1fc23bec77d01b1437e02b82ed21bb095c13d47378e6e03627fbc0d90a223fdc39a50db82260d3286cd0b5043d435e03280fb014601ec86ac7230e5d0ace1d182b2a0df01c483750d3811e0aca868c2a5219f1e3443550cd86760f923dec8790f79432e84e876ea19304641a950c7900a1f3439950c582260bdc1a650c3864a0d4a854c09302260bdc85450c1848a178a85fc325052542f636688778dba219443c8876a1771eb43c6c8570f1941be192906e903721e440d505786820f7a3ddd0570f75219e43488668e7b1cf406c480790f2201a85cc6c106b60dca38ec3df0e3a1eea85bc35b06e11d0e3a188730e411c4e0878712a15f1b041ad90ae8f23036484687908f1f21c43c7478190c21e0285ac76f0e47218439150ab80d20a8485550b380ce0562858c06702bd42be1b8904d074d42b644187baa0b71b041b8905b0d9942ae01e80788e5b21cc3964fe78d661b747f38858a153015c05d50a790e61e42850c0692141426e0f781bd01b202943bec73510e21caa389c093009a02ea388c7f101b21c4c39f47058efa1e1438287110e3e1fbc84d50a58e72036284dd09b00f9428e43087eaa143094c144509f80f200140ab470b8e16036284ec8610e9d1c2e3a788610e71057e06c87390e161d3c0af47a58e221e9284dc00908b11d2e438874aa10b019c842509980ce00fc081909780f241c606c90710e3d1d76425875ca0fb41f43be509583ee055a849c8710ef91d664398758a123095c16847e790e21f9a847c0d90e721c2c3f58456a11b21cc39b508b8ed60882844c0d9210f41c43b541b3812a06ca842c1252107036439c870b0e9e05623a8c75110961e0a840c15700f241fe3a5907d90e21c7a83dc76d20f321cc3a1500d8132403283bc7110f09210e43c8842a0eb1e1406c87110e7906de04a81b6a0e7094c14341b7825e06da838c8710e6941be12a829290ab1a7c38cc71910a941b6011803504f521d643a86dca0d702540db506988aa156a833c39702d20d9c1c7506588821ee62d085448e371c6c3dc504da09a1eea831c25f04c21aea325c64b0da941860b48390a0bf02bc26c505d8332071282dc8650f5321e43d4471790ce1c5c3e983dea0b31bfc1cc86d68f9f403c01b471d8e3a1f3a82bc71d0f9e0f8282ac3e10706414e3e787b391061eca828c51f209f168c0a78546a09b220c3d3501186e61eae36e90110f55412e1f090498fa21c5638a88770db9411e1ac82830701217642e86b2901321a440448199032220c3af504582661aea821c821106e1f02820c883103140fe40c888310c540f611f85e2a0771c5c3db8382a0730ec41d9836b059540de3b1903590d21eaa819c26506560b2a818c3c10dd540be19482caa05b168433b844b099d40ae28a851d085a00643ee88710e0540a643388691065409e00f803308a5409612c825707693fd620c8ff4a0470264278841909691b6e37e86daa0430eec1da47c590e21f1280fc6fb203b0efc3754d9f88e6367a000c009000a000426f847308ae056480dc7ed2033212c3a8501788d2405631686baa02703a40778036a02321a443d500f84b2096c35d500d89e612d2805c6b50ab1402637f86da904b21c4412500781ba03ac124500597220eec63b500386a6400607882489fff01b408b80869ffb01b424380869ff704641f683529ff314443f38ff790e21ff27fac09909e212b27f9c6dd07be21dc43c87d09fe316941e186ea9fdf16943754fed89263fae2b98fe98dba20647f3c88310e9197632e8fe586560b327f1c25d05913f8624986589fbf0b7c7eec6dd0f3a215c43e4fdb892615e27ecc13503613f5e35a86430c7e0cb41494fd58d7a159c36846cf8d7a1b1436745258a46149401b4fd38d7a1b3c35583709fa30d7c1e383a49f9f0974194829a9f9b0cfc16f4fcb85060a92365c6bd0d953f26282850b1a05) (ReplayFast.packedGroup 6 0x26fc1dc89e68d4b28848f4808d01221a948fbc57723eb16a437946a5811a023c41190410f8621d435283a90dd60ef44df51f385820eba510c6f30b522884524859723c9288604680910aee208443d85090d7e28842d08a36a3e30ee48f7c9bf12c247b61ad83a8a3d7095c16551e98cee4792422c8671089479e43b86caa3cb142451051e3811a022c8f0c21b038d477e3df88670d95477628a8578a3b701a43f790a320ee42940078288a3b3024427487f2a3af024c08880f6a3ab007c13d51d38dce1ba426751d18b2e163a359c623107e1aca8e7c0590179473639687e8a2271164889807ca397070405151c986260f741ea51c78bf2199a238c04108e211648e2d11300f5470e02680bca383149c2c451bf841204bc0d751bd8cf6135a2f0c5831fb117762f086e10bb945fe051917f04411b6e80486db049146ee08b8ffd80a63ff28dcc1fd06fa055a8dbc5270b2616d42c451b58202011c25f80a6a2fb19c48be484ba01e212a898c601226146ce1be83d8a363168c375441d8b72176a20dc41d08361aea3c8c08f06320e8c3c840198ef600628d7c41708a50fae1f983eb0dd546b628f8544a1cf14542b9507d849a439c83e8286a357120423451a989c21fca1f3c3e70dd5469e37c85b90de5469601d847b097e01ec8d1d0d501494686339866ca33f414c1ef519d8d261bba80bc4eb202d422e3a5908aa33717cc3085199878607a28cbc32706a1447e037911ea32b0c6c85251938df61bc28c8c5a10dd5463e1d183190eae1e3c8c68013056d46361d181f903391de612782b50ef209d28c5c5f90cd9462628f9064a30f175428851858802115a8c1c6750611460611080a522ff1cb43b6517d8be619b28bdc7450e5d45e63ab819ea2ef0d6c1d25175897e02928b9c5a10a8d45c601d8078a2df1c7c3a58304a2db0dc43d487d107bd45ae2ea82208ea342cc3a8828aa2d340643865167842206228b2c35f074e458e8568874a2c31044229515d8fe61cfc38f87f122b9457e23f807ea2bb01f48adc00908ad4566339825aa197432c85951578fe6422a8aac5350289454e812827aa2a306e40a950e9a1d21d028a7c145229b1d1c386514b905616ca875d0eb00fd45261d0819ca28f1c8c03e514589f21044234514388021162182c1f7024a42ca180c3050dce0c0212dc27b04b619b28a0c7fd0a2144fe09686baa27b028c397872300f144ee33a8306a253427485951078b3a092220bc417082a1aea17fc05705fe133405f510583f61fca87ed07f21291b4e369839ea1f31bdc36b50f58df216e437750eb8e3e43a63a590b2a1af1ecc3d347798ef21e4a84dc4852235426628a84290a6d41d684e81568f071e0c80c9094a0571c8c3e3473980e21ce280bc1fb2109400e03291048efb022c3be4d9f80d241d2441c0fd2135220628d902a90ff01cc80b471189ca1c42382c06b0e0921f60f890988567023c1594879820e441a24fc091093d21ce18e90fc90e3022c86b48698232400a430c1f12251217603990ea82b307c40ac485789be43d2426c08b21f1212e02d827a908f11fc6cf407d80ca01f203cc06500f101ee032807a80ff019403f419d811a0672143c069050d029e04580a68153022c05442b5811e0ad20cfc08d033d068604681a088b701ac22d445980d61162051c08b0145126e048849a88af01ac22b445f80d6117a22ec06b08b90a2e034828a851301a4144415b80ce056a0aec06702b9055e03381568933024424c449d81221272052c08b01490dd6360837486e71b041b943778d820dda29ec6bf0a7914ee35f853a8a731afc29c43718d820dc215bc08f056d1b3635e86cc8da31af436845378d7e14da41ec86910b920de434883c8f6f21a43db478b90d21e2a3ccc8790f311d8643c87608e132184384481390c2204a3bcc8610ef11d1643087448fe721c4874470390e21c0a3edc8710fe51f663ed87d88f871f6c3e147b18fb61ec23d0c7db0f411da63ed8768906b20dc41a4821906e2082405c83710151fee41b87fa8ecf20dc3b3484190ae211a41fc857107d1c3e441870e9073220c420482f910620e23e6c7cd105d205e3e68816900b1f3440247e58f9a1f92416c82d10991dee416877a9057212c4154815909620523b8c84b0ee11c1e43987068fbf21cc3ef477790e61dda36ec8810db921ee43f86dc90bf21f436e485990f61b72359c85f0d651c3e42c86b280331c3c00c470d8e1a0062384c70900311c1e38380188e071c0c00c50d98206019486c5139874607e418c83d4a0e701a48395095824a019c84a50bf80e242fa85bc6c1216d40ce04b9032a05f025c817513780be3ff2256c0990959030e04980c2817f024c05f429380e20a4a257c099095d12ce04c84b2853701c414d429780e20a5a14ac07105290a66038829885a3025c16842c9812e0b22165c09705950b3604b82cc9fc7025c7f142cf812e0b3a32ec0970cb911a60398468817b024c05e40bb812602ea060c0930181021e03680869fb302547ec41b1812a06c20d7c095035d06d604a81b49fff01447ff4fcf80e23f3a89ac6f90dd544ce33b86eaa1b3436403c51058baa11fc88251318bfe00da855c7ad0f3b215c3ce41e3820a42aa0f0c1e30dd20782897c67b060544b6189810907ba0d1a3e5c3bb07650ff641687ca87eb0ff437183f48eaf)) (q (ReplayFast.packedGroup 6 0x96e6ae88a313661b9c37183c30782096a6aec093012a05ec0bb81e084b70264049801d012e1b5c4d289f1126e0f1c7af8e0d055e0b64535825b1e4526ce82888a3012602544d98211046e05cc0bd81e90dc21b5c4d28a4113e21afc1e3904a936741440dc8093012a07840f3813902ee05d437085a50b321b5c5148a51148225b428a80990126025c85c87af101614ec214842b22fa29ac2498e111b0e3d8415788709147024c04a8d5d11464a6c0bb81731366272c36b86e10dc6079a4d9cd5d11464a6c4a0897106b204e482889b306e61ec443786cf0ac64a3a94dcd5d114641444d986bf12e2024c04a81e102f608e44de929b0dc61b5c94c89caa537024c04a81e90dc24a6c36b89caa5371afc94cc56324c94a5e169929581ce036c1a852938e32217a948c5630a2a279e4f38858a42f485c29b4f018126025472c4ddd8d7a479a6aecddd1aba3794757c9cb12e237b63628e529bcb1bfc36b4ddd9bba272c1ce8de5135137764b886c512820d640bb817d02f6039c016809511ba0a4c6ee8ded1dfe05040df89b31a9a3a84904829f1d3e18347574ded91ba25040498da91a7237840a0829f1366377c6f6860d241137764a08ddd03763bfa6eec8dd1282024c04a8eff028207044d98dcd1a6e482414f8dcb0c1a377277fc3731dfb1ec443786cc9df738bc0e08dd49df306ec0de8db49bd706fc6f54e538d7a42f26f2c02b02ee05ec4b880e7012600b404a88dd05260dbc37b86f1234e1bcc36a89bd0aa2086c35d862b13820a0c6f08ea1037e38e26aecd5d21f2272a6aec9a912e2026404a8d5d032a164629385c10b2135760dc80e501b6469c12449b79db638340df8e52832b024c948888b078e06544db488b9c1a06f477c4195a52206544458099012602241e691a7137a086c6f28efd037e15c471e8f0102ea15546ae8eff1df603ec2b3840709ca423a948c0951d4a3b6c10d83c7251f469c4de4e599cb2384e77081bf1c254a36194825d05294a2e83f8156a5130c94940528780b202fa942c1690a3e15142ac855b09ee46aa1d2c2af10ea42b41d2528384c6099435d528184aa0a528d5c41123550d3608c83ed069949fe30f845ca4fb024427387f2a4f70c7410090a4a4f30a7c1268272a4ef173c2d9527582260ba405f5273823249c610380f69f2f11ec7cb526f86460d42936c32305ce49ae12b82c8a4d314542ba525b80de496a933c4bb097236da932c8770d9d498e19f8ff2a4c3211432b525f8d3e1c6443551c5a38a115a92ec56b102e1ca292dc0730ab9496601d84bb0149495e2b88498a4ab14547f64ec380f201ec23f8ed905423b0a929c83510f545560259154a4a3408c7fa924f8ce619a2926c5350ad11d0e23e85350e8601ea925c11f024a369a3a1c743028949262dc8558a48f04cc83552458e0e1c82921c7d107c1420e0339082a483047c0df912983ee44a43ad819ca47f017c01b523d8bf61aea91dc30f049e0b5415a522181ea038c14a8021010d1c2e278922086ab07c4385815c869f0d54070834ea47340d43e9523786ca0eba91ac5a5017207aa919c59f0bbd48c637f86eaa45f166c2a2522d825206ba915c64d0da948a62a286b50c21489e2908544a44b1bfc911c39d0dad488620c8468a43f1da40e4521d8d82217a3fcc7f90981486e02c84c70826114a90cc3590f620dc290bc80b10f548562ca85210a8d484e290854aa423022c0479200a41f21d441c8658a41b05a42af520b888a482628f8548a40f1c042ed51fd90be210432d51f18d6a184c308805f082a114a8f7c51f0a8d4796225861694cf05a41c74a638582408252ac5f30ccd1fe641c87f8949305a42ac4a378bee00da510c80b10da1b2a505c81d13cf202429c4833906220cc40388bf90ce14e435486ca8d4b1a9445f90ad0dee299c35e8874932f17dc2fa8036917f22fc4cb85c11491265e35288bf0b521bdc53386bd011a02447f48576917f1a9437b8a670df229540468091117e29244f38a3723ba158c40e8867132d279e45f8a4913ce1a9437b8a670df22954370808d0122288443289970ace15142a38a0b029215642ab90510882059c0bb8ff503623b7a510c6a50dee299c4dfc6bd0e29265e45f8a4913ce1a9437b8a670d7a1b8c367899714421aec8f289bf0dea0ebc33e866114c6480c90351e5811a023c1d486ab0d952886046808f06ae0d948fe49e78d4a1bdc53386bd011a02442898fe90af122fe45f8a630a4e1a9437c8a550dc2162425391e4917f1a9437b8a670d7a1be452a86fb13ce1b840468091011e21ec43a87671072478c32d88bf0d5e0ea44df892d835623f6293858a8d4b1a9451088230f86207c3ce91ef0cf223f449646a5944220843528a550b3628dc35f887aa3df0234045808f0dd647bc49682e1067e47c44f351ef811a023c1dd91ee91fb288440f879d0116023c170833d11f9481e048808f0cb108f61dd86ea845b08f411680f6a4030cfc1704a21a4022882902c1410391480e420885ea4031a9452a9201011a02442bb85a90bb5480604680910b26166c52491dd146d47fe1608668a3fb0ea44df51fb8ed21b728fcc6c123d321d41ad90ad07511a963528a21949225862e086f28d4b28848f486a5117e1bac046809123f215e4410887b0d8225828fcc08d011e1a8c35888750dba42b43b483a923c6) (q (ReplayFast.packedGroup 6 0x3bc273dc7bf10ce1b324d9c9b3118508fe2cf823f03cd22fe35e856310f6216440588be9c1b0f040498095046e41540f081e70272053c2cc8e0d1cdb1af486b4e5986b238be71783729c973c6473d837d1e2138be36087aa9c53124c2b94e238a2a14e26eac5390a2a2632470c099012a165447048b7833226322c8d1b71319096e0ca89cb04b622dc2c888ca916f2694073802d052622dc1e0835f0126025c04a86e50b46290435f8dd5126e0c1c1f681e1027240444b64dd58b3229442d28a290132025c8be8a6b055e124c7b38e8306fa3cca6e4c53906e627c63d8880c92eb024c04b80951b963acc16b8eb491c314842c748b78782024c04a8383846e079a12dc38304b6241c4b6826f215d0e0e12d89a501ce00b404a88b70526241c1c1826f12d922de16988a3803a1c6e016827a84b726941af8937077e25b4360825b04d218ae3d5837084b7024c04b825a87073ac41be8e6c84b719e4184419584b6065447083830c56379438d88ca911b1bec379488b8b5215d238dc093012a22dc76d8173111518ae1ce888d11950e0e470819504b6228c015815501ce036c0498097005a1c6c1af8975111a232c448836f113618ac1c187b50f520dc4134826f112a27a61a983008c571b1c46086f70de21bcc36a85510c561aea4bad0f912ea232a2c8c1990b2229424bac0950b2229440cc8eda8e37039406d889f134a223436b86e10dfa4a7c124871b131922360bd8177111923860ca825b114600ac07280e701b600b404a85911c5238bc0cc8dd5234e09247b189f10dee1bc437986d50dae15442aa817d02ee4a8c149836f0d7618ac725806911c225d449e821b1c46353475484771b9123861e388e1050627a2725c093012a3a8471381c11b9927c64d283c713e1375637d8dd49a57025c04a83a91a56458a42ac85510bd38be44f88cb078e229c94e92229c5329444c6928f078e1b5c1ce89de9c2f024c04b80951b9e3a8c0e08e289bff0c1c07380db06a506560ca86e11bab1bc43798551012e03a40738099005600b48be869b06de29662f886ba949737b444f4a2d90ca1b324dbd2030cad26ce0cc8a4a8b23026404a8590916f024c04a89b6911b024c04a8dd51cb11c6e04a889f12ea264c0cc821b1d4d065694f825b1146065438d88b713664a7c4c691ef14b2469c5238a2d1bce22349514de78126025c1d18dff037e392a52cc09314b237541228a2d1cba06fc70b4dd59df238fc0df8de694b3024c04a8ee91c5e375451681c1048a3a9a4d9c8a304b622dc4c686c506be055404989df078e26cc1c18ef9074e1ef43da471b832a47bc12d88a314b21c6c8d380e501b60924752471b8e363bec8d38f8e9df7055477d8199012602547178dd5038226cc7af4efb8d8a0d7c35e88a7078e0e0c38a87b48e371b141af81551df6229c1e3871a9df70664951817b1e01296652c8edd8e02430272ccefb1d4d29660ca91ef04b6228c049809514b205ec77f8edd2536396276ed1ef02f63bfc95386c506be06640aa903b111b02540bc817b23de0264049808907a20f4c78085630ace223437d86f30aaa354c76f8dd31c5a3b7401e80fb00f613948384eff9e4622f252cc19523de096c4518ea50df62962752c89f253606649514a5987b647bc0aa80e7012600b404a8ea502fa0a4c94c819925463bfc51a895f0aca05046d38d4114b2388c01d80fb00f60f4c8814eff83324a8c362835f23de4a9444689550de615542b38eff1b9302640498089012e025409f813b255237246ec8dcd1a6e373c6eb821924894aa604c8089012e02540e08ea31d5635347508ea901f6491603d8253080e4912951c093012a4a8c71952a58ac6288495252998d7a22f494c88b09d4b4a9c7918199012602547528dd3038238b2953c095117a28d44af8199028238b238dc3830d961c6c437503b874e40ec3df52a58126025428a85630a724a8e75681c11bb54a46015801d02a5256e3e183a6929f16e42ef419582724a7c35e88a3032a26341af901112b506560ca88a302724a8a0cac8a304b605dc9528199129e05cc09c8194929f00ac0bb88a306be4a4412d81390d7a00741df81530a3e151480880950126374c48580a10896253a952c35f02721af4808889aa5234a4412d817302ee04e4451815507f24a8c0ca889b114e0f1c52c419586be4a7c35e81952022251a951c6bd127a4a861ad9010a51f0f1c947529f81320254293858ea53b1bec4534f239162158c7915291813205cc015817704b6007404a81530a3e163c948893d1136065437d8946a52304e470688a2a51f1bec4ef4e0d86b61af48084d5d807601ec86a884c84b7228c0aa8093012a357412d929d1c1a1b84371928ea1af25544af929112b52966362835f06e6435c1c14a2d945a158c5234a399472158c52c4e0d9c1a0f0411b83f8a53b024c04a86e50dce4a3e0f3817303d1383635e90510126025c7918e0d07860c1c82a83311f1e3fcc947529b9312158c4c9528f93b6158c4f25055812602542cf823903cd3836791905120aa38347afc9db0ac6469c4f24e0d8d8a0d7c0498097012a0f1c4d98f5f1c1a0e0c10887b50f6e07843d487d302720f7c1b982d71215415682889890ac6469c4c94f8f9ec6158c4ed83c713113d8e4f283c713253c8e04b80951dc23d8c1d18f8e93671b141af83c720a9) (ReplayFast.packedGroup 6 0x3ac61268eaf863e0a22753c511228e20023fbc7e10fed3a9680984689d4713e42344e818bf219ba73dc635250139b634785f90c7d392e19482eb06a139262638e3d882612b271dc121037e067a2c1c58320d5385e83182929c270ef47f74e0d84020c841ec4e0580ce07fc39e4dfb8222073c05d4df98a52108435d4def81ba036c209805d006d379e2c28ff49bcb0c5c1454de383fa055a6eac10f010d3726228805b0c2d35de35d894f89ea197c21084ae87d71be4479894f02e60faa6b4c841103d354641c87a69a770ee491b4d2b89221952525c06f00da09140c44a3980e20a5401680f6936720640e349a587721baa4cec51f0d752666380901c93271aa43558dc8931b1aac36649898dce1b940f381e500aa02fa45bc5f1116d26062f982bb0cd125f633f85e70ca9256e1e1867b01720c1a49ec439089200da495c0590185249e04c80972315248613489198d823a8a46ac25b1bca039c1c1809d077e096c07480990126025c8be86790d360c1c184833104d22352483cf2f1e8e194c7a748d581ce00b414988d514d226944838a6b050619fc7a748d593321b34432886b0f521e3485b893d12c63f2c46a490f8dfe1b52485c5f1112b119432146b38d8218aa04ec09d07070e0c75743618d7a21da11fcf651c2a0b5c7bd409d84b61acc38086d70d6608fc1b0809d04b624dc46588950b3a242c70b8a50921724dc11f88cb06be06641e98e3b14d5225604980951452028469d8a510332374a359c09d07061acc33b889514c122de3248610912b026404984d30886142c50a48878d8e179c7f346b3813a0e0c2c8ca610a1228a21e8c2830d650e0e37f825b0dad0d8e016829286c3027412d8de51349027e92985d6813b096c0ca8099112a0e0c1e88ded113e264c45b859113121af40cc851510ea410441c91dd0aea139c0cc88870126022404b809507a6267415784971b9e39c4695809d013e07fc357836306c2195c38386830e6d22de470898d03320264049801d012e02547638dd3055e028416c899d1302456475b43eb8a3e49221e9c099012e45f21e8c23f13260fac362823f0782024c04a85a303d204e44af8efd21710e0e049809507a20f4c45b83c1070522de1e88a4a87a70f4c45b85cd07d523be2d284d4916f0f4c36286bd124e22c21f5c35f0d7a024c04a83c1046e079c0f085990272404473643d38b9a1af40498095113e0f041e9929b131221ec405823703ce07842cc81391ba90f4e1e08093012a0e0e2d1838287a3225435e825b032a025c04a88b707a2262436e88e10ed226340cc851f07a60fac76882af13390fae28f8093012e02546ed8ed101420b5c16c89811db23aec2d090650ce60fac7ff818e87a7159c4be9065130202840e481c7027208440c543d1912a096c0ca86c50b9a1af404c80930112025c04a871510ca1b2c2b383d122fa23ba1e8c35f055e0e947638e811bf23d841e983d1013a137484248ef8372024c04a8a39141a238428f89b320ca23bc6e948b784b6158c04980951c2622fa44ac25b121e22dc4908919112a1b14049802b003a02544ad892b1216054c0a082451c7a38b40de8db29a77164c70b495b8d7a249e2b191e692331b141e0823f1256246428a8d690b32249a48cc5630132024c04a86cb10ca201c29c8537027207a42d28919097e12e470848b7921e096c0ca80e7012600b404a88e1124e0a4c4ad88b7121e0d7c3628195012a06647398ebf06fa35424adc8e1124e0d7c35e80950b4622540cc8e731d7e1b741be895a916f22541e0814f03d1096e1ce825b116e34ec6f6890e9ad3026404a85130a2a163c4934d619066175a69dcd3b06620fbc35e87151ab7214434f8d478cfa1bc269dc3bf12eb024c04b8679060d25c61ac8372916f0e7412d88b712ea25c211fc3c10126025411f4a258d8a1b324bac8dd0d8a250413788fb86b2416a479c59b23dd23be0508a2491d340d485b48db9c6e06f46d548b7873a096c0ca8093012e025470688b712ea34ec44888db1bc64a4447085a111e623a40cc80a11b9d236e44880e7005a0a4c1f6818511b6066447985950b264a4447788fb1bf6158c6f34d3b805a0b4c00e827b1a76039c016829305a6025c04a8eb31e22351c6b08f169a8f025404b8eb301ce00b4149834d1c9534ee073802d05260b4c06d809704de37bc7028d3b1ad20a8c1a88f2c9a77039c0498097053e39246a38d3b069a35dc6ad837d037a227a702c1850306378c44d4def85a6039c06d8093012e02547528dce9ac30a846b081851bdd25d607382d301b60d444ba4df1a43e1b726a8ce7b074d266636286c3133125d61698093003a00b44ba83a31c0a09ec6f8497585a60074016897491b7039c0168293012e02547388ebd1d8a3b246a8837d11b5392614f829d1ae5236e15088da9bf7024c04b8e491eb63cc46fd8d77037e0a844484e0585b20b547024ea38f5642da45bc39d04b6383445b8ea29bdf025c78b8def067a2242725ce4b1bde227a45bd29f1ca61b1445b889e9d470b4c00e802d1d4e4a5c4bacea304f625d2753c0e705a6036c0498097012a373c4518eb31d4b0b6c1a88ec49d47024c04a82d905aa37426f8cdf105ae3c7a71dc2af1a55385e04c80950b6e16326f1c0971c2e378c0de81bf1c75378e70b8093012e36bc0dd8de29bdf024c04b8def037a)))) (q (q (ReplayFast.packedGroup 6 0x2a40398a5d03ba11fc7c141dd88d634f417888f7015200f403980dd003604146af811f1ada35f47a882a10622078c39090790eee1834794824d20fa0de41a684cb099a09d416980bb03ba1bac1f886d2869b0374014801b017a114c0dc834c9afb01cc90f4d6d9abe047c03980711ada3d4c0f1871f0e9646e47d64d73a42a114a6b6c03d00e63d4415081e30e421ddc3068f291ada11fc70c4d6d849a0b6c13a4d5f80e601bc23f8e949aab07fc0ab4d3d815201cc69e4d49867e0f9269ec47f1f6d29761f68f5a946303ac06e85a5220d22ce0ee86ea869b14c40a242ff8e5a028a17dc5a511650bc66b288f6815301cc03688f71b0a02a46cd41d1838203f405240a980da01cc23580eb01ba00a400d82ff0a62158429a85651b26114c0e88d6501521674124839d14b902a68e680a90dd60fc480385d924b502a6036807300de352408f80711ada03ac01283e9258642cc3a983fd015235540d783a11b1e0c748d940a980da01cc0378d49023e42cc3a6872d0052006c22984b700e235b406e808d015234f490d80bb1b320bc417d84dd1afa35cc08690848153010c92081bf01520e8416983c483a311ac17f85310052006c039806d0a6a364c22984b7239a15942b0806f1a92047c09c80ed037216945188d3d0086357c0e88d5503d207dc1e190b30e9a1cb405280ff0699357e03680731a7a04e46af81eb01fa4a6a0e8c1d10dd64aac039806d1b3a17646fdc84714b928c623580290036114c2d291cd00e201cc0368d6d00de352490d80b91b32024426e92b71afa0c44086908303e207dc6af8dfb1aa90bfe036807300de04e40758025146243a469e82ff1aaa06c40e7818885ff01b40398139146243a469e846b01ba006c17f80bd0176359486292a30cf601cc037855d22f628ac0cc89af07761bac1f885d9200d4a8e039806d099611e46c950c5a2f622b26b2c06d00de04e40c442ff80da01cc0378d49023e07dc859874d20f243a469e81390372051402580491b26359417f8188923b168c8f742ff81ba0bfc036807301da00a400d81df03ba1bac1f890c51afa47bc951845301722472874c06d00e601bc6a4811f258235540fb90e925894b06021806d00e601bc6a4811f00e235b40758025036206e40a287410e964b021a6c34d1af928c6039806f242a15742da88471462159c51e52c5808606fc0a252c380da01cc0378d4903fa363a94fc0290036166c94f529b80da01cc0378d4903e2047c0388d6d253608843b7909d258346e46c7529b80e601b40e08d3d01d60374039806d004a006c0dc81bb253602ea8c0c1c1230137a602180fd1bd14afe35a854aa57b16842a64d7386220c5c6b952bb85b6029a95cc5af0f9a1d528a5d14b0fd94ade7ad83e787de0f9a95ac86f0da14ace1578fd0a5630ef40d852af8f620dda956d0b30eaa1f342d952ab8b52496a94ec073253a4aa623a847f1f394a9e1298d9ea1430c5c85052a5853e41f2951c33f13ad4a7e2ce8452a53b01cc0368d8508e6362294dcd55077606ba94cc51f245d4a5e0f88226a5233bf44b848f791ee4a3e2dc925aa4a706ac924c36507614736014801b0cee114a47bcfef11ee142c4238a5d00da28c42b29249239a11b46ca51cd8a16211c52e8a310aca10948e686d0a49311d447bc50b108e2974039806d11ee3fbc5188565248b366c7dbc47b1f6d48d62d091ac91ef142c7f7884714ba01cc0368a310aca23dc7a8505b8d560dca47bcd9b243e183447b8f289ea301cc038905b1ea13ca623f8f28a43f11fc7de51cd90ca201c29e48f7853e23da8e4c7ed21464064852800d2165462e2f886129b031ad42ad4d719b0235c28a3c64f0be2185a754c67906a1220e04688829bd307048a34dd79bae3aa40df8de89baf07040dd8dd6a2f7147c8b9516d894e199a8acc37d063a0d526a6c67b017213626a1c407093135060fb90849a7321943d483709a6f34dc6a18d35037a350269bcd371a7206fc6a64d37838206ec69b5147814a45ec0a251139f2636124c7c50b131d404600b800722253e4e23a847b1f25402638f87e708ad3c668e680a4939f0e6480448e58cf21baa423c84721f20e741cd86f70daa273c47b864d0a1623924e7c07300e2273c80884751e323d42808c07100da3c646b749cf81da03740388f190c9a273c1a983411e79211e8089225108e42be1cd90f8908f01cc03690af108d41961ac916c908f211c8324f8f8f521f44504c34107c9211e039806d1e32211c4bc82831e22282278cc6471e32142c7c75065a0ca01cc03690af0d7e416c4e78a050baa0d0486bd04907c911c62008470a0cb01cc0369065215f19342465065a0b63fbc4fc505b80e601c4036847308fe35b282ac6c120770d647f3501d80e601bc2ad50118dee1b5447b90110c9a2392808c5611fde23aa78cc6470c9a3c627f7c07300de147c2ad4f8f931e0a0c5294f678fbe10b26c0c29d1b013d8e1e192349ec3047c8414f5f8dee1b527adc0ed01ba0d4a798c3b907f53cb62cc86ea9e4727c485c4f1f85420a7c78e4f1992f20a0c5044f178cf21862788c07300e23c062f886429dff01c403783929df71c943f6847508ae3be6004807a9de3198c332863e9dd307cc8e44edba0fe0572768c70505113b2682983e09d8b1ad435c82669d770d9475ac3bb07613ace200846f08ad) (ReplayFast.packedGroup 6 0x1b048fd537384de3f2a9b8c5fd0d754dbe6af83aea6db1ad49b6536ba6d60eca9b6c28f0c894dae15591fca6d31adc1d7536786ca26729b2c6ab1a714d8e2ca852100be016c2a553618d824862970d2e105954d7e36087148e2f1c5c366535d86ca0eda99cc33126714d6e20f8556a0bf169482f52e18bee4b829a9c7b126a54d6635f8fe8a6af145490b5355a06a4d4e3558370a6a306fc260534f8142072a9a6c19307654d2e01882caa6930d5c1da5347804242fa5a7c26f169d4d164178862a6870d64363870ea6831b0c5e9533f8ac6306251bc6190c26113c51b533d86ca0e4299dc5870d75485e35f9216a67308441f253378d861b3299ac35906e14abe95786dca433486436e533387724922998c0a110f61fec260532f8ac6264e0a08992a65b015c05e532b86b24c9a962c5631327264c962532990f61eac1b9880b0d6214ea6a8cd510cb54c9e1348370a3cf1b048f3532586ca48f2991c41909e212ba990c48900a6123281fd03f23b940a664e8ae703323482365c5d720521b2a98fd03f0af1448e04c85450a8e104c891531d806612d2918c3bf24614c6e37b86f29423018c5085319a28e186298bc6bd0d8225a298ac32305a14c4e018803305a203d425a530781e203cc9835311832647b2987c839109d4c3611580f68843108425a530b8df61bba516c5e70d86216c51652a18d824a828e6c4f506564c1a350d1cd0d421a8c32d8d690af1473643a91fd208247324c6c98d07514c267f491dca60f0b4401a84b4908b1b0c422897ca60b14ac01b530382d21572980c5630aca33b297fc163006d4bf622188b6a5f7082409781b0a58b1b2c43287a9100e4b1269ccd390da14be643286d0a0b71c5442c8865206a416c36652f789ea37e425a52f5a3f6072a979c5e723f94bae0a092eaa5e300dc1b692ef8a561aea976c16f0a5604da975c21b12e24ba691c83e49f2f3e5c6c452e788ca3d42972c359110d0f8e82483e2a5c740a4368504da3da413485b52e184ae185a96fc4430c2d4b7622792db84f2185a96cc6bd0d7e304296bc20301ed4b5622784d886ab019c1aa494980c62522969c5610ac62b3a968c5610ac633c2967c32306a54b3681b83769153018c45449f980c627e2965c21b03894b2612e832905a14b1e0948152a58b14e4961c6b106e537c635f81411be14b0643b86d0a57715842b18bfc9d4f041c753517f81fa45fa3c8c1f90f21400e08390028a1b03f42864efb820e3bea95bc527149149ee034927aa553040c110527789c249da388c1070e2144b635b912ca1d304648744d3f8cea34fa951c12125894a7e02292baa46708e49195279807e49e293fc4ed24fd45d60809174a253049489451cb8086472a8d2c10123490ace18c82b2893f139424f4871807621c2883c25f220d35be26e8d6ea53b082c28341d1808607426a6c5a51a99260633a8980a537045c890492d8b3224b2430c06710c1217608b885c909b03ec426524187720ec252ac67114a9160e1058582946318bc5184dd5809a3752916c20b0bc140ce3309032a4071bdc3784fe386523f8a768c61f1da147363568578a3671ae41da50c1811a023c8f6492f89f60cac07b46598dbe1b944b291b3125e196428490c12399356e6ad9210925f480c32c8d5b242224ba901c6590ce227aa497c6790ce224ba8e6c67114ad19668d991cd0d82024404792030cb2196c33e86ad0dbe1bbc2d486791fda249428485b71251487e32386d4a41f095414952038d82480a8e6c6c10122023c907808b011e3f7434e82e0a3671b0436f8091011e19c433b8a23240646ca8e1cfdd05c1356e3d086c10db90e361b2838c92cb259433c8909067a234a4b2c6df1ab6351c048808f0cb219c44b251b98dbe1bc26adc6df1086356a8d9cd470cb14606428869ea27b0c9414c47358e6a000c00891c4a25b0ec41db83bb2065441e1c38296a1d30fb412450c584aa0a5a846c01108ad211642286caa10b17cc3388612a0fb1ae41c8502f8e3e01ea7dbc2d522593d4e27a832b0cc61a6a768d0111da137961298de49ea3149c2e085569e53170447e4eaf8df21bca756c05b02a537ae7d08fa70ca63d921f8c3f11bd63ab274ac59b0a8d386608c85dc9bb717c431f4d9d822e0d4a6acc03b1ab1160e09a85829b37093418e82869b33043c8e14d918a42162a6c7c20b2459361635d84171afb17f401b4d6f880612e424c4d6d8c623a8a6afc25d205d356607d913c9a9719cc2ff84a50ccd34fe16083029a7b08dc1e08a5d8df60fe2518c6b520c628761928294931f023409281f7211923de85184568153187c75740638152018c23a806f00da11cc6a5488f8b4a07aa444c1cf03611b4e28a85368a1b010c8c045078b0a06c2266c27b0c2d1076475888f02822342031c0a908ea018a1f8c1c10376376a031c0a908e623dc09c806f00da018c0c4434d8df2178a031c06d0152018c235846d1b2a4a7c0afc6f90839018e03688f702724a7408f80a909be11b46ca8d9100da03ac06e83f1049213340388d6f00c60c741be81fd069a057c2868507021a28746bf8a31256d1336045808d1a7e073c6ac43f180e201b46b7806307da35fc6c88311021a0df40fe815f072e22221a6c46b00e201bc37291cd0a8e263c35c839485e307c40f1c11f216507760ff90b2815302a403992a905e2)) (q (ReplayFast.packedGroup 6 0x4bcc38782ab269110c63608859206a217c3ce8ba50a3a2e941de923705564fec65784311f991a863608d0110f6217c42c88210f3a219c3508a2518cd22568fa85748d432ef41de9249246e064c15591dd27f6331419f84bb05c114de9fe864908ca190c2ab8d5f236514769db8c50886309bc5a2426da0a206e413684310d4214dc24986c110f621d441088390a3a1bec50786ad1a8e195228ec4930d82216481a83a1112a247c48d8b7506b21b1499a8e2f009228cc356851b0a3a47f40a2824f229928ce3608859206a4cd4024835910f6208481d85ef14412256360885910ce289424993910d82260c4c38c35112a28be2e78fec912b1b0438a87d110b240d443d88210d5a1ac48fe8e2f06e20ab413882d5112a17441f248958aee15cc090851b229d1a861369051077a492491b819305561a8467b47038be2192444a45378d822ebc62d835910b240d45a78370886341443608ba110b240d49dd8c4d06b20dc41378b4084db4144360846b077a06e41d08a33145e2eac6888cf3092621ec42c87fb104240d429b8c5706b21b141b9837104e209b451086ad0a3614748fe870305b21f7421884c094433fb441e8fdb03f617b4509c121282914de924923703260aac970442b899a10ac82893bb0a6e284c603850317f9284e21584cd20a24eec29b92bb25b2284c28192651791284e9328bca941f4f7c2b94537a576300c5fb8bd1183a302c5108c1288574eec26683a1037241449ce9099085614dc674850319f914de36086dd0f6221ec410880b0e2a1f440dc85150a6e283c96885611fda2e7c2d485d1111a35246554a0f8a2a1b041d0853926ae04f40a18429084e312c5098a0f173e33c47f68fdb0b5606743ad89778e1209b499a45379f92335a215c6c10ac64f04215871510ca1b3c2b186c1188621ec214880b0a6e1aa48f3442ba78214542b186c107421c549ab887b0dba4e6c432842b0852109c40588210f6225ec4bb8c4916e614e47ed8fed027a16ac0ce875b1fa650661368708a783158c9cd850b187d288621486c5144142669e086c10dba1ec443d88212132159498093f319a2338c5cc8a03140e124c1ac86c50a2a477471783711fda3f9c090814304da07ec2f69414a73b4144a0c939d19c2140c67c539da73a1b0438a88652836159c5128c40a8374e6c2818c40a73b31349ce8ccca8331b046898c57282f1b1485e4a2194421b4aa0ac19d0eba1c3284cc6c110f6202c9cd8c51188a426462f54139fd249a2a08cd0327ee34747ed8d24a81f07940f48111017d50260b48394a75f4ebc91b54078a2a3f6aa02c021006a114a9fdcd3b06ca4dbc44691930b9215441958a590d354eee1de940ca6d3154435d52e199e6342468886a189261a82496c64f0c2118ae2e0892c899b19dc3158443099a0ef42d292d509b2024c9709369280a185a9b4c3bd26d118ae31593fb17fa142c60e462b8c561694a048f29077a49249fd93bb084a501a9ddc3bd0d7e216481a93fd0cee4eec30b540b887a185a930d2610d9950261de81ab2816503421290510c564feca0392bb26ae305aa03c6bf10b240d4a03921726ae1ac45ac93b51771501e35f8859206a500c1ac940906e2158459f826f173d4fee31583bd281a414496085631bda4fca960c6bf258118ae82894070c56302c2858bf28c57503c35e93e327f618aaa07c6ab1ca550360b4936ea8174b5433b940b0c2218642fb827aa8174b541de8677280a451a96ac5a50cee02d496a52e58d8231a469193f725ca3492a04c3590d822d745df826f0c55501e689850b19c1500619e82dea7f74fec2b39400a80b437413d836b075d500e63485611895500659a826f17294ffe1ac86c507014ff635b83b0a7eb4fd465b53fb969a09bc5d553f986760f7a9fbcd1d0a2a344a95dd2bb17fa30742b08c10a5774fdc95d856717e54fde5fb856518154fd62b38ca0a7e7315c2b28c44a7e3024c04c84d4a7df4f641d742c3804e099c16180f6a7db02541d852e1a5c203b416193da899b00d401185f509992fc6284850b17e14fae25893e989e613d49c153e78bce19fc32b53e59826300c7ed8c1aa7c71af496053e187620ecc04b93d8a7bf16a444653dd812a025c1d953db877a4f6401b81a707614f661b5836d006d4f5e04a809303d14f562fb8266a0730ecc04b9038a7a7332c6608fed19654f4619f83dea79f0c8c16550398df640e41d993cd86561bc29b7c36526de0e529e5c3650dea4f261d790330d754f1e0a2907b04414f0e35c86f5075e0cac9e153c590ea41047ed53c38d721bcc1d786df25c14f06681850519dd4b0e9618574a77f19342858ccea77b191c36c423b84760fea9ddc26907620d5c1b853b986e209bc5a953b786b22d149dac26f06e14ece0c98fdaa7634c9c30a53af83260aac35053ad8b4646b29d5c5f126cd4bf633b92fca75319dc70953a7a64e185a9d2c141255d4e8e1559236a6cb4d946ee53a198da2d849cfc26f26694e762b3939b8d8a479a9ccc7d107c94e5e10d937503954e3619f938ca72b1b0c85e4cf78a1233da9c9c56327231b04960538f8cfa1a7a9c6c21b0d82435a9c5c03706d636129c4c36b0bee1aea913c595244d4e1e16d8376a70b104c25953838dee1bba9c0c51f0aad4dfe02a80baa6fb1b84379537b8436175a9bcc13923dd4dde8fd92caa6eb) (q (ReplayFast.packedGroup 6 0x500ea018c5ca7eb4fd46558cbd0ac2331a9fad3f50aca158c65254259e6a3c7c6bc541d86de105a39ac06b0e6944fe095913ea61b08d498651bd8b4a46f2a0ac5990b114ff62948422a7f70d6c1ac8c2c841f05c410753e58d7604c42ad53cf8a5e162a014c3c3058200a40d583b2805350742f98675058219a433684f5282a12b420f84130c224ff430b80291fea4f3c04c83c30d2a1a349f286bb015a0c1c1988d9d27f619341ab82690cfa509c2858bf10a1230fc599942519a550a685d8fcaa84f508ca1054259f9642ec1b854238d822152a10cbf70a0a300aa0fc50519f5507633a941b87865042a0ccbef06822c22a0ad3cf0be619d4160866d013219a41e180b90b4a4b744ad84a506120c9c13b835301ba046401b81a703cd50462cf9134a81b1e3c3b553fd85820f0c91b53fb8916193a9e7c67527f64ff416085f30cea19b433484f5279e0f0c04c84ad00524f929fec6750b4a407a9fdc599203d4f9634a80f703460eca9e7c3c3015a0d2c18353c384da167c9e153cd85b635622edcd050926347a116c5db0bc616f411653cb88464f629e1c23906994f0633e90f4a4671bf42dc9232941714545058574946728cc43a53bf8fea1ffa9ddc21121ad4ee61de81a307614ede9e683ae9ad335a47ed53b38d7635f62fd8d7ca7631ac42ba53a988ca12229d0c56327c54e765128bd0a737431c2885393a08249a29c8c5c90ddd4e3e35486cca6e727c429d536f94661e9a9a4c23b01ed4c9e9bc8e2e911f02d444752f383260792972c7150fa23522970c7370fea35ba968c39b0dad499619f91c2a4471c548f3c851229946ce2f386c70cfe4266141862297cb13ec3794b6788824eb248dcd690ca9211615583b28c57184402f827a84db18ac13642ad8c9a3d7a136c2ad27521bdc13642ada0a22114156891b1836304c6018c0b0a2a1afc37b90989237489448d86bf0a122f945b3914f8e2a214419f914da71e480a894c81d103e219c42086cd0d4e195a84cd1f51fd940ee1a08b869fa712442674cff8a5211842114cf7867e0cf45954cc589e612c2658c33d0d3d30ce29486ba980b41e43f44bff867e2152519d0410ae921161568f5f055a28cc42283bd17fe06ac81c4bffa0a21bfc9d483bd207222340c985a90a121934360887b10424efc285926919992f561a08af2975f01640f44b278cfa4e0a519c2ad108a28cc37b93a91ebe19343238b27175d2e262858ca2964f1b0438a878917aa14245c48c3319622c9c137833d1f952f5638a88510a122f542858b9297ab0cfc34f850b0cfe334a5dec67d24052ebe284850b19a92e9649e8610969f0e6c36c4a6586ae4c9a507c33f0d3d211615686f724462114156497788921852422cf5f14661bdc9d486c10c9a191c4bb87150f12283c422871510a21a7c282867f19d5283e5d28c51141e2d149b98cfe94671bdc1de884f86ca4dbc91b86f3240640cc9b4482f905e213a507cba5067a2d124bbcd010c9a14146764845908a2e3c1a08af4908b0cfc19e8b2c8a6f192432044cd8a4e1aea215c4f3095d0ab6315826d899a09b41568c010a12304a156c26d055a1334603850918390ab6266826d20a24b64156842a8a3b142460242ad855a414428e891b12ee3fa41de84930ac614548ee8573032616a492488450a6e49945e949778ac649945198bca923714245ff46a18be2246a28ed051181e158c9328a3317a90ab682883bd1816145460d8c03092621ec43a8fed104220e42d493e503264ff49248a0f0a3a14dc60c426d899a10ac13682ad0d822ee442c90350d42318c38793348d431b045dc885f0f3a0ef4350923719820aac7e6870f84de2d622d5c63f08630cb4149442788ca1232156c6c1077a10c428a82ad084e16aca068a2f0d82216481a8ba718a60d649da8b488b57414421884270a2a1b0443d8821077a340ca088fed032616a4924853725c9109e3608859206a0ef45e1940d27410ab621885150d8221ec410880b077a4d5c29c813d02862d3c5d78a330e1e0ab45d38b7d1fb63fb444381930b5214dc5e042ad8d8221ec4108515084a1c3c42c903503720e841568887177a3f6c2138fed011a16a42d5819d0eb625dc45b86df0de525de5328976977b34142f8864927610ab628a887b10420ef40dc83a118a6267c4d18fdb084e124c7f681930b5216ac29b819d18d61d6c97982ad0e111c3e1ab83590e1e4ecc6294baf8a2a1b048288859206a21ec41081b90742340c52f8a5b177e50442138fed032607ec387819d06ae0dc4a0c875a969f10c43608859206a2f0c51993a088634144689850919f109b6136843127262d3a5d0c257279d2d3e82886c11752217c42c879d206a2e848288ba9077a48dc35082ab196a2d3c7e64ba198aa0d641b88b4f84de2d2a218c6c11766216481a93bb18be0d649dc426d899a10ac136939308612d062f8861494670ef4924819310f64d5c410842524d216a49e193ca94430e5c533470f877a0ec2350c3bd27f510c635085150d820ef443d8875104220e421884931fda3f6c2d4819327fa4924507851d0e1e14dc5dd4a0f8d4e1b14361865518ca19f4324891b88ca18fa387c6c110f6208428a8fdb011a064c7f685a90926216481a88750f660ef40dc83a12252147438783591fce0dc471783850bde09c40348a208e1f14dc632451d8bce) (ReplayFast.packedGroup 6 0x177e08391c4846308c42dd85deab1b2b8c0a08d12ab17043c24654d78096535aac4c3fd07ad561e33a85f90cd142663639098ab0b3d34747837d1f2149862f3867f24c142ee85d944aab070eb491693c8ab0319c434d557f8bf21a34334557d878646c2abdd5090c8955e620f8581096955de15e9020aaeb1a3431f55738dca1512aa7d54f23dd55c63469192aadf19e4309556d8dee487aab5c5a108961512a46d48d006d527e27d949eaad3172c3794f158d1a19026b8c52728a5359e78a8d711acd3c5678a82a1053e3c8278acf1505463cfaab3c34115e155960328105061e4462ab1c6e50dce079aab0c035005a009c01083bd27dd557e28f955d82d2156aaadc5950dd54f1e08f81f1278d55662c9859f0361555e37286e9060d1fde201849b0fee10baa44c04d291155560bb91eeaaa7147c524555191e6166caa7c05d0a8955361cd949ca6774cec1da554b8cea0b041d983af0d6e04cc94e866caa930b6c00b80090efe551e3bb8274aa8b19dc30c5543825204b42c555418b46152a6e6c1c103763732769c08f011a3b4a768c4ed1da154fe1f6874eaa7b03ec03e553b83e6042c39f4be597ca1a6a721c32b05a13906363828314a51c767e883c70e3938e635f87149c6338c46dc4e279c4e36b2719cdbd1c6606f47214e319c8206f47184e279c4e06f471c436386c603daa91c03f2a4554e601f807a8f471dc43d15537a0c60a52a9ac3c103cd54ce94182c8aa6313cc2c28e3caa5f15b4a96c4f31c7954ae12e8633052954a62b681b0aa4f08441a655258626421aa91c2a300f154863b88226aa3b5474392551f863a1fcaa8ec8150ad1546e01d807aaa33166c2f1551786be0e9aa8ac05f087e00daa89c08f011a373aa0ec03500665072887c1f1221e055aa88c7e50e65543e028827b2a1b19e430853cba7960eba8b5c10b22d5542e2f886470c25542612e83290525541e00880171b3d461e2399186a9fb104c21554d38ce2534a8b4c38529fa019c8b45505894e4742a81c32d053154062ca8f28a9ff05a40c754fd87020e140fe90b2a9f71bbc2e094f989e612b2a7bc6b90ab153d6295855aa9e7017ca2e54f18dfa1b52a77c2c5057209b2459c1df116553b62a79282a9d7074c0d850ef80ca43baa74d063052d233e04b80930602233aa73c635235551fe01e81210376040c0cf947f00f553960ff81e2a9c713ac75954e189be3acaa6fc4e5080e115aa6ec2cd0592099433354db8ba207d495454d9825e4a723a1c03d0e85535e200846f29ab14d421654d38be619a277fc3971dfd5306a6087d09b2316546c854d1a3ea175aa67c10500f953361e483dea997111433c88b6a9931c9403d54c78bf247fa1eac31d07a953161e391f2a987198c25754c18f7a47caa5fc14112e147ce1ad83a68d97158c3654dfb80e601bc29385c10abd294e1af83c7070128165298063140a19246fd4f11877647ca6fdcf1114a737ec52994bd8d86394aa5dc67929734afc30b51ff8cea47faa5bc6b90ab552d631e94389df7137c77d51bd817246f296ec67b25b9473633191cca3cb19dc8f24d3f877634fa94fc0ff253d472e07e91caa8e7164ca3953cf8b324f3aa3dc67928f5472637e92d09d87041c761509f8642427a8acc06922b1134e03391c889a3134c37284d0a38b11ec020807a82b33bec23a901902b2005400291c4a96702346a052e9a5d242e29c3c71510b21f4481a938707c952c61a5834901ed0fae2cd83eaa95f16e42ee54ad8d321bc2a55c1990ae952a61a08ff2a94f09a41558300a94b050485c54a380ba114a81bd03721715286378832b276e0ecc09981b0a93f0c9c939549d82d20632980d30119be159c688549b86160c241a482d0a9330b9c1d954978cd23f8c3225495a8c60d42a49c0930132135aa48c16f291f156ca0a8558a91b50ec977439182c20e42a45c6b9071d522608780bea90f17d421f8610a90b06540c754838c32184c2fa8452a9031adc1c7547f8eb21c82a01c5150a754fce9f99402a8fb168c0a793d6a8f717dc13b8612a8f30da483551e9855e47a2a3bc9f900c6158c5025475855e0b7aa39c5b511f951c67938e1505b23d92a37c2d507bd51b621f85230a9551ae1559176a8d31b8c0f55467829a0182a2ec09928b95196a1d84cca79f06a49e7546386460c9c33454418be6184ca20946180be18428bac04722e9517e12b82ce8c571adc12c862aa3ab00c48ea545d882600daa24d44918fe159464554498ac65122a2dc4bb110551665a682831a1d515e859800d0fe54bfe0c4806f25fd5116a228b6ea8ab194c15a5453883e12b2a28c6b50c2d4fce9f9856728a14f2e35c86b727954b6636092d8a82b13dc23450138b3214bc0d490130856163a809c599282a162c25781a9202551466208c450ac6312aa27cb3f16a215845ae544da8761aeaa12c03d00f53c7e0f890829ac750946b18f1f1e25512e13782a4a893159c63d544784de42daa22cbe1055e3082a21cb990ac62e52a20c5f30cda4374309543b86ce50eaa1fcb9f177e15845d8543d82c20622a1bc163030d28b635e8a2ca84b50dca12543b86d200daa1cc32d052950de151829d1ad550d66c58f7b28670a847a65431927a50be29583690d7550b62d18525006e052c2a3542b83d607a4115906a9a730d6c69c5427817223ba1c9c1690725))))) (q (q (q (ReplayFast.packedGroup 6 0x59640838203249642c203bcdc11a6a01940f680df01e2186c31986351b8636e427680771b4a08241028db51b4e36a4190808d020611c439b8db7214e5a141499509049636bc15982d3067a0d446d8568581d60394147964b071605ac91f8daa80ef37043198dc30c6a36e42768d3500ee34d406f80f1052609546d582a31b620d4c69a8db3054636c41f683551b5101de6dc8dc30c3607b41bc815d0eaa1fc422e845f00ee004400a90b12d070c846da568181e259fea2b8294a30736ac1518dc1230636c2b3dc7550fe211728a5d14b29c5427e84f8db090fb0de4a848daf0636023c078829304aa36ac010829903da037c43e80872c7611ac6dc84ed2c2b042caf1487d9a6a21f46e084ed0c6a36e21aacdc11a6a040c6da81ed01e201941aa8379241e542414c8dab1b5e18d43198db91b8613b4b2687232c2a54e21aacdc11a6a040c6da80f12cf636ac1518db12306370c190967d1b7218d414a928d1b5e580c0478dbf09de0d528c1c0f301be03c4319919706a61a6c94683bf230559f60f6832109da134c1aa808f002236bc22f861b251959ee6e08d35020603c473d92811b72186c3198dc309da11c4b3cc60d1b6d59dea84808f1b5d59d617383508e73049404681ed01e21ce2b39c10721dd59c630d90f0acdf13cc6df566d83fa5932892c117224959ae19292890532592c6d556698232447ab33c4dd0806126ab32c32d09f21a6a759c4df1002428c7595663880e1162b30c00d02ad597e0fe806706fa1d4485290b10f02004c1454751801a003c3a847838f060a2ab2ec3dd0fe61dac39e83fd06f20e2477491391b4a0e846d390b1043e0474b28565b89be588e27096231b71439683f90e4acb3137c2708db92c0636fab23c1ff03ea36946d481792c8e34d2a2bc6331b81499e31d86ba9fef0df46da4d7180a236ac14e8db12c1636cc08b81851b52370403480531b6e008c6b68dc3063e36940f88dbd02163fdc23c85d509c636ec27894b31b4e499c28884b71bce35c42ac526790021ff484e94569fef1374048810b090a3ff40438db724ce008c6b68dc32cae36b4034831f1b6605f46de8da50baa11e40f88ff6acaf121431a922108d1595600e809901b636ec6e08087090a59246dc565380da045c07b5651837206bab27c1f306261fcab26c08f06324292b25c29f1b660e246d6523f882e48faa91c0712a4601e46d5803904aa010401b84171b6d5926b18810b00d6137404896491b6254acae9960f214942068408226ac9346ec933810b09ba36f48c395d3100154ae186830f06220c546d78dad2a56370ab23d6311b620434151803f00fa1c7c3f396451b8613d4a6f8dbaac8b1a746d85643822a34d4b1882a3007e58d2b20c25f04ba5802b1fc4e31b8558eeb1d80212c7a021ab1dc0e32c7658f62428dc0ac7700d423496398c6a3702b1bc3ed1b6558d6083807cac6706146d9563188e636f2b17c3891b6558b6276845ca68f4d1c043557989e655e2b15c48329254a9e04792a6ac53043418f82a11da311d476856278b0a408ab0fc1f12c3d58966d296238aaa36fab10d60f1b51587e2aa8da48f0b1e146d2561dac2636cab0dc2a31b5558661ee8db4ac2f428c22e561588ee36f2b09d60f2c19584634e8dc2ac1f07cc6da560d82f636a2b05c17d1b6558263248679228d581e2408d6cac0b0f0c05681eaa7f34fe491c93b49b2b11b423a8d9497772eec2b18bacac07153c831421f8206087ab00c3bb075d57fe2b18beb0ac6050455f55fd997a2b140a08beeabf72e2c5c78563172157e6a1d838eabef059c0c655f58b4a133aaf9c4bf097236eaaf8c02308d13fc60478ff0abdf076caf555ed83e205726aec0fb1ab957ae02a8152abd31ffc3fa849aabcf01740a955e5a51a4a2418455e3a106134caf0c01508ad577e7938f4d053e362aa49c053010d40e6261857d2a5927b61dc903893530efc04a83972932096a489c9a91225277e0a08e2e93a719dca4949a9914e27b44ef89d3135238ce15780990126025c04a80a11bfa373c249819913890fc61f88e32abbb1b948d654938b42112ca4955db867e576635e90d6abaf024c04b913aa08711148d6491b8926246c2b94ff1863242c274fc3b927d93a0633d8ff09c6f410c2bc4e258132025c74048db91b638926efcddf1d3e06fc71b55d58436435aae9d0a329bd574633b93f0a0430d949f64e31812e02541b290209bc306fc6f04dd79bae38c2ae7c26924315736907918aab97025c04a935cab9306f411055c7a1461162ae2c097012a570a3e5c097012a1f2aae1c3b9076555d62fc9574946f19dc51b44d58e161352ae0c03500660dbaadfc6770c2155ee2f8957aab7b05240b1818ca57f168422592bf23c94d261e19348ab770eecadd82bd27dd56ee01b81ad27c156e62f9803305820db48ff917d204213d40d684aca5b719e422892da9a7f0b041dd8d3f2b6f0c24adac113017956ce2fb827723c956c61d686baab5f170437755ad86ba04ec1b955ab8d7a2152ad4d0d51099569e231855aab4b047c0ad55a38aaa122aad0c4df08b923ee36288faab3f37b45e8559d82d20622acdc10300f556663f3880ea69352c49a4417182e21562144c3110511565e39681d099b7336c0a08acaab2b1f9c3ee55939ff2537a78cc10129be12ec78c559183fa078aac7c1190615) (ReplayFast.packedGroup 6 0x3702a67c65f0d75515e35d862f8c5e3702538ca712d06370a944c369025e4a22538ca71061a00c4b3f536d8c721aea944ceb51abe0eda439c4f110e64a2469a509f88d6173c0b591c50e52201484f92898b9e13840b591c50e3e1ca4412880510f212dc7fa856d0b594946b018dbf04c236f42e78dc304ba36bc01a8021251211a4a73846b1b6e4db4928852720c54db62718dbb2be6427c32984032bd14a266e18daf01c613c42318dbb0cde194c94480871a694a262e7847f21ea33b2925c36726da4dc2872c32701ee0d4c27d888ca1b307c408e80052496594486c485783fa215c872820582d6081403d485783fa019c0b580030012001401f81571b561d5484e92890fe2186c42b8db90c7a370ca2ac4e30642429297ac0691b5e023c38f87f3231b36cc8c2cdb503fa36940f9960ca2b30a84a67514b8ba607d46dc84df229636f2887cdb71b72100426f806b013211ac0b5807709e6443c6e191591b52122c03681172212442c6d68daf1b6a187c0f995c72c994566b19848aa21f13cc03b83272ca6122a876c7f11b6e43b4a708db8a1f7144425b882d1fe943b66e096110baa08440b584f9090a18c48d58d351b6e471439287712c425864113509f82d636ecaf984dd0a21355627c8077064e594c00e885d1b8111c604884e102d658cc2388da8905b15b42d747eb8fd608046da47eb88ea05ac276806b0636023c88c87f30e7e406438f87f1105a1fac30f8dad251244f46d58379007e01f4b358da52bc235523f5c08f063613b4035816b0fd520b6035816b0e7e1fc4b3847ef8c361172345c32506a2137c27987911b7643cc3f7882d213e36bc18d86530d15427e2798dbb21e61fc4394847502d60b9ca848dab007e01f46da964b064236940fe87109f6f0c6ca2a47918c361e446d6832506a60d441df86792bc91e4630d84df02d601ac03b861f1b8613ec193869b0ca236d4694910b01ee36bc04a82530f22369a694c31d00de36940fe837d1eb60f6c1eb87c70f924274b3091189617134c22b440b881637044f9c02310ba36c4a9596331b52042420c8dbb012210446db84d12be613746de85d508f214444f987fd2c3e1fca205d415081658e46d64aeb80ee0c3418a8aea881715546d294150c36102c0b58dc10c62370c18f84ee95d7594c6d8440b89c6370c6b68dc0840b11fc6de41eda38a36da03bcdbd00ee36b40f684e11b7e36d41068da506fa081c6d4820b249605ac2ea8d29221d07b66da816b08162bac1028da900ee36b403481ed063a44643b88b0b1b4a08346df85d3044e34a606f80f107b60f741a98db0961701dc6d6816b063a597a575c16b00ee36b404680cf1b4e08246d284efacbe36d2102c16b00ee36b40f68205040636946d3924b1b6a023418e90fa82d7041c085816a8817186c2778db9081634d4b1e96331b5213bc6dc80771b5a1c2c6dd809102ce11c46d2440b881601dc538cdad10fb0c746da440b8c3613bc6dc80f3081621ce6db91ab1b81102e03b8dad00d207b402091c508161c7c141874b0fe602340068da702ae08246d244ef80ee36b42778da51b6a0c740f682091b4e02341028da9021608346df806909be446441587a58ba616ca39cc46d230913be6de84df00ee36b42778da92c66080c69a8da71b6a041c43944ef88e6137c03b8dad00d207b408585d509de1d5484e87f1102e115c93f856b0022429418895aa89df01dc6d68ff72bd911c68ac8db4881701dc6d6806903da425c0468da70412102a22dd28305a1102e3c28db486f70424082816b9b5258cc69a4077881601dc69a962f06f501de0b5840b040a36a408182091b4e36d403b80df01e201e438f87270f1e1e9422d82932a12092c12a8daf1b563edc15990ed1b61116eb17840a82d7102c07880eb01ca00fc0208dab1b6e0954149838b02d648fa205c0771b4a11c46e1840b1a6a13bc43e845a8b8718d414a44ef9b4a01dc0f680f11a6a116c0818dbd02ba4064392807f00f211dc01f8dc11b7239ec6d54471ad02102c8b3825504ba36bc12f807701be36a41018da7076e36d46d983a32a7e36bc6d58db106020b54575445b9b5236d41038dbf0406369c078845b05265a041bc8dc3212a13bc19087530e720ff4082909e88b736a46da82031b4e01dc07980f101d60394694825f04ba36bc1db83a3261a4bd4538440b86f658cc0c583870816106cb0a440bac66062c6d2837b06f236a4af6874d0ea61d641fe855d1b720dec1c383792c6636a403b820b2496102c12e96812cb2370a205c20b1b4e36d46d783b7074644e48c6821b0b762c821bdc07703da037c0788d2905320a4ca84861b0042098412f963b1b5e021c6dc846b02ce3694238820b1b6a369c92583b7074642cc5858755133a170c3f88b1d163e116c28a840b06f511c607882932c76059c2ae407788e23694b05807688e3515c2388076a8af03c4149803500ee515cb0ad6571b81515e078829928ae36e407882930042037c03b80872a1236bc04781ed1b8613b418d846b2c6658546d4447188e2370431986351b8636e4b2cc3792c6636a4085967d1b6911c606f80f1052a0a6401a837908e237028c1c4ed1b8511c6b198da91ffa595c6de8db71b7257b41aad01b29c101de0f680f11a6a01dc9408295251a0a646d591831b5e0de4b258dc3011e0c6c6d283551b52)) (q (ReplayFast.packedGroup 6 0x1c1480880f51b8602a46d684fd1b7613cc6df87eb1b5e392c3c8c35307cf0f9c6d944fd89b636e4276840b1a6a11d40b590110e0a370c0548dad09221a2c27e461f88ea58d2276c4ed259e3704276874f1b8644e46d6861f1b72186c3c8870b1b76102c69a8daf0fee36dc8d580f506a51fde32984e9008211ecaf987f68f2311ac89c8dad1b8213b43a78dc3063e12046db879100ee01cc885840b1a6a01040b591391b5a138c97a807a8f2313dc84f8dbe89db44e46d6861b1b82102c69a8791232e0d446e180f5061a0c8c30f8db9235636dc02084ed2406193a276c40b1a6a11ac0b584e325ea566c2764791a27236b46e0840b1a6a019403b834902d62c9c3c88db900e612046db8041229636bc18b8253213e36fc27b80f7012a02646d38dbb0aaa1374201898f1b49427e2408db71b7a102c84f8d34a29701cc03b846322151e4659391391b5a1e446df84df08d605ac1698dc1081634d43bd8dab0c1a0b9c6db8daf0802023c6da88f724f52c9e1a4861b1b82193c5938db90f224c6a3bdc29f049a00fcb1a82750e4f1dec3934b279b82186c3278077229613dc59384f91b85452e03980f7005e11a289cc61b0816445469a440b88163702887c087244257c26b8cdb11b563556191967493e70d441698fb688e359bc6dd440bac1636946aa8dc3081636e424286311ada1c2c01a89f31b7652d46df84711b59102e2058db12a5605acb198da92c1636946de8aeb89be07c42398aeb0022578a6aac40b2c892bae2399138881758cc6d4965515d6102c6e14aebac6636a403b8d5522b236e4b248dba881746ec6db81172c6636a4b2a910f010e008c6de85d508f22bac6dc840b2cae17746b84aeb9b7a11e4271816b2c6636a4b058da503e21154b24840116162bac2ae510fa37636dcb198da9090a36e48a596491b7e443c6dd4aeb9b7613cc5754d71967235c46d6515989ea0c9cb295143835e369a89cc1f11615436626f846d2285423e6dc8dad062201ac0b584db0d3a370c27a84fb1b7636fc04884072c62423c0fa8da92c6634d4a6f87f10e5201fa774c3311b8613d46dd84fb1b7e58c4203809100d605ac26d825504ba36ac6d7830f2c8e423a46ed2510b85215e88a84f71b621554b018da52c2a1c7c3a5829706f241d40ae421f9b66087c42b8db0843f0c64155808f2c1e040c1bc807100ca001c03b833111ba0a8c6d98dc11b56597412a84db043e44e403d90d91b6e017c774513989b601c40038039008236dc774d45d29ce36ec2728db8843f0f7438f821f0f8a0e8477450d988fa36f210fc00700ee1c7c39287c50ee244e410f96511b4d2376b0783791b620dec00380771b6a0f7446e91591b660e241c38da52a46436494548dd9b6a36bc04a8da726ba0e8c46e515986f20dec00383a106ca3ba43e387232a45445689e90ed9b66215e1bc83891b4a215c6da4f1f807e03e4acd807d1b520a8c08c8db09a830a841bd872300fd1e166da8da503fa1e12538c5f30c2d18be1968633147113be208960689db58dc6d4432983ea49f2003c033000e36e46a08da7026604d419484db09da13ac2728dc31b7e36ec2c294cf09690ca61948f1f1b510ca60038db92c6213bc6e183292c6634d40b18da514e2019c317816b22b241d48ae432989de370c1948dad21da36fc012802b1e3e36a4b19949f1a6a0a846d84f1f8c5e13bc6e1915902d6058c6d28a71023a3c7a277c1631b4a0ca46d6816b14e2001c2778db88c5f0ca46d680071b72058c6d28a7102d618bc2778dc28c5f0ca46d681631b4a29c408e832b1b6a36bc0fe837d222913be30f84ee86530ca46a08da7026a04cca2b43298c5e0c946d8837b02c636946da81fd065236bc04795e88c5f35046d381350066007c012802b00620a4c14a862f289945666a08da7006600c404780911b5e36ec27a866305a206b425a4ff7a3b6541c22f4d4182c6369404680071b7229c40b584df1a8107b68798dba800f001c0b18da503da3fdc6d641edac72058c6d281ed20eb07f46da41ed8066058c0f68d3502d6369408e90b320ea406427187251b8647146db96071b8107b601981ed2b8d43b629581630b52156283ac03303da11a423581631b4a29c408e90b32106406400194c883db058c6d28a71023a136c27b84f11b7e36ec0ff809102d6420a003c1631b4a29c408e800709b613dc2788dbf1b7607fc048816b2161001e01981ed08d2186c538816b21da36fc6de840b1a6a4564a9f847f1b621d4c80c907520ee1c946d6807b000e0a2a8accdbd14e254fc3a9901920ee11fc392961522b236b2876c16b006607b4234861b0a56058c6d28a71023a07fc27090b1011a1d446d38dad0266499a0f6d53f20321c948768d3503da36b483a8db12c2b0dec8e28db72c1b539c6e05075806241d4192960c83db43b469a953f20321c943a9907708d629c48ac81ed1b62032c83a50edaa7e1d54b1984831b5236f48768db120ea3554b1f41ed9b8212040f65159854245640038286aa7f058c6d2811d02b541d60b18da500ce29c408e953f064636d46d781fd011e41d40b590a4aa7f058c6d28a71023a00cc012802b00ee03dcb2980f9023234d46d481f102ae42c480c808d00061c946d3807b026604d4a9f560d89c6370c31e8294abd329c408e803121620de414b55c7ac7a11a2a9fc46b10fe) (q (ReplayFast.packedGroup 6 0x483c6d6427f86fa0a1a0f6c07701c2102c69a82a1052636b203cc07701f2102c03c8d348337001c0548da51b6a102c69a82a3033636b41be88d8833759dc003cdb5033636b414082851b6e001c0478daf04ba02446dd807701ba53cc6d5800d06f202a46d2840b03da36c408d827f0e3e1d2c6f1427f80ee038c13f4285850200340018379015236940fe807701f2102c69a847b251601ea140c0a91b4a07f403b80f901c2102c69a80650fe6429438f90a303da0a046d88db704a60a8c6e08dab1cf64a046dc861b21b10a060548da503fa102c69a806500ee03e43f9871f01c6037406d800703da36c408d8db3070e087c6d5827fac8658346dc421f84aa48fa0f6c40b21da34d20cdc379015236946da81fd00ee03e4071840b1a6a01940b5d2a51b5637040b587f3214a42c438f8781000a004c8e2807b051636dc23a861b235636e20b5c0770152369407c840b1a6a00340ab860d203236dc39291c4815307b46d6965b015201dc0b581191b5203e42058d3500ca066c14f8dab1b6a07cc18e87f3011e36bc936827f07b6087a13fc1ed1b5a102c69a819b053e36ac0b582e7069d066e0f68dad03360de405487c500ee05ac08c8da904fe0e846da81f3063a0f6213fc1ed1b5a02a4849819b06f241cc6d7816b24da36ac6cd8db4843f07b46d6819b06f202a43e2807702d604646d483a11b6a07cc1ea41edac5e066e0f6819b1b5907b603b816b023236a40f68db90aaa36fc0fa84e11b7a17542058d3508fe386405480f900ca087c140846516723114503827e85032d6c63286a504ff09fc3f9421f80ee05ac08c8da903da36e46de85d50aaa38646df80a901f2102c69a80650c3621cc6dd832905020a1458a41ed81521f9c03b816b023203e42058d3508ea137c93f94df08ba370c6dd861b1ea636bc18b87352c2606420cdc0a90fce01dc0b580e1081634d488a861b1c2e154c6dc965b21e102a66de8077081634d40b580a91b5a1c7c07c80dd01b6001c23f8f1f238a36ac6db906f04aa0e2c91f40a98e3e01dc07c840b1a6a02a414f8dc11b564714b3c40a980ee03e420580a91a6905ae2058077023605ec6d9407780ee36d2054d15f1b7901de03b819b043e36e203bc16b1b5e025c0cd8db900e602a403b81ed01ee0cacb0841ed8152066c6dc84f92c2105ae0f6819b1b7202a40b58dad0622102c69a82a106f6019404792a7214a186c39182531b6e10441758ea32c210bae2058d35015205ac6d6846b1a81094e020847b2c69087e0fe82012c4907b6054816b1b5a0c441bd840b1a6a0a843c2962303371154054816b1b5a0c442058d3505420dec03b9629211e11d426f8dc3033636bc04b832b01ee01bc6d29075110a07b20cdc19b1b6907b6032915c833705ac6d6808f09be102c69a847501520c44150837b00ca45740fe82ea82d702a40b5832d2c2105ae6e080a902d618ccb08416b82d636e4054833100ee591414a8ee9147105ae31a88dd0c6a01dc27c8a388153102c69a8db11b8202a40b58dad0c6a44520b5cdb1015201cc03b81ed02d6138c26e8dc31b760c9c04c80f682d736c4276819b1b5e0c5c0b5840b1a6a01948c6808f214a1e046f2873f0f9a02a46da837d1b4a15546de92771b7d07b60cd8daf04a60c5c2058d351b6605ac6d880a900ca03d426d84f709e213e46df8dbb1b8607b4b0981ff1b4907b6047873d0f2a27ca0cdc40b1a6a066c14f8d70833705ac6d880a900e613b403b8db303da442c0cd84db09ee13c427c8dab1b7e36ec6e1824d01223ac418f907705f2367a0f6cdb302d636c4054807309da37042058d3500ca01dc6d7808f062e42843c09077043e07b407b84db09ee1cf46df82f9ac2638146d241ed9b5e026447f81ed1b75087e6d7808f02d6102c69a8065064e370c6da918528a907b631686310cde370c3298900833735546d840a9815236e4276807703da36ec0cd8daf012e442c8848dad00de36942058d3520ea21f4388419b9b7213b42058d3503da36ec0cd821f1b590baeb0e8da483370bac1558db909da102c69a81ed1b7643cc3f487f50152370403b807114620c941b1862f221219bc69d8dc3012a0c6c329849f1b4e1c440cd89c485d707b46dd8db905d6430c6d642eb89da102c69a821f862e463438841ed9b72137c2058d3508ea05ac05484ed00ca07b410f8daf1b6636d48c296172c99087e03b8f5b221507b60548077013244246d68db909be05ac2058d3500ca07b46e1832701ee34a46da41ed89be102c69a847502d613b4032831f05d60a7c6d58db307da36a46da81f31aaa36bc97a964d21463be422c40a99b7203d4054835321fe136c276840b1a6a087c6d696371b52040c17c8dc309f613d40f68dbf1b76428c048927b1b690be62058d35063e0bac14f8dab1b660b9c6d791850fd61c4423842eb881634d40b58ed083db102c69a84f503d9087e87f86e90dca3704af28633043e370a159d50920de0c2210fc40b1a6a1a2c6df87eb1b5e43b4a8440a981ea02a41a884db01ea102c69a8065000e01dc16983e70dce0bac17c8daf1b56023c127829f1b5a36cc7fd8da903d636d408181f3043e0c6439e90bf0f2a5904159914287cf03d43c840a989da36e42058d350152465c3a784f51b7643cc3f887290c3e00fc6d582f907cd02a626d8db9081634d4276816b08ea) (ReplayFast.packedGroup 6 0x3d6e07e95c89eaf0a5c14a8379061a42c26cac5852019364e195866323d530862d888250ed5306e60d84731b29306e922847908fe364a607c59d17f719dc22184ce8a3b2fec61091a7183614749d08c0e9e431b0c6ee4bfb8dee2fea78dcf1b04d93c7e2cb8f2897f7469c60d86d50a1619345fd4f1b8cf6384a77cc6310d353ba637f922a8a3b0f9c8d3851d18353b463ce82e49d631fc486c444782a2111c2a44e7ba51a0eba725d22d0ab5386614782669c17167489a4a33833228ca702d25f0d9938062cf903c9be7145471185751bcb04e497947778be24792383c67b047914f60a0853c894705040e2435d8b2e19dc251843d09ad09ce14e824d00d20b6c022808b0efe552439687770e0e44ac139835d027638ba6f1c0a11fba0b92337c68d238e19bc33a8fe29b8717e42fe82d09b8304c41b74dbf9ea256bc27792269b7b0b1c1334d6986b60dd25c5c341222129c62498d690ca90d0e35f89e6866f142c19b8a7117161afc6d883428703414c1c04db9a0c650e25cac6731c252e2e538850b0c9a2e525bac36514cd29c65ba85630d7a0cdc6dc8a7117150fe61fc888c9b7709a47e54db996ea1af46dc4b758b9a2dd4afd8bb10d7e36e619b8db09b6b0a0c79a4db18e2a17549cc4b7597621afc19b8a71a32619f442a43858ce229c219bc50b066e0e142b185cd287e2dd4afd8db516fa0e5c0b48db129161cea6dac50b066e0e142e68b752bf6158c5b786fb1b6936de2e0888c9b6b0d641988e2f02822a246d7c3c1046e0fea5d6c6c707012dd619b85630a160e141a08af696d3170495b438586860d043268aec868748943268b86866f2bc4ab38343066e2e2c9128af10a1636bc5d68b69070a2dd46d8c39723260e4c8339438870b2ec436186cd10c61ecc435883f10ca206c141835927fe0e140fe8db11b6719f48c94db182aa2ec4361891f0c52188c22a95e30d5a157427584e50b8215cc5d44daf8a1619245ca4dad808e10b4a8880a49b574b4465e415989be05626d4c1f10441369e31995028ddf16f434b86ee9b4b110caa243f98df60fe41fb949f0de1367e3de881b27620e9a6cdc031006a28dca0249a58e022692065c569101e204c3f3876f08ae035406582209b0b13ac2e884572b3215a26bcc47d29b642d4acd4d71a2d641ec8aa4d5582421d0a6a0c4e724ad34d60f3805503c934a602d805703d12c9e06d80e50491291e8fd905c947304a40d84a318252080c0d849f38222271602a80bc931f19b418484f51c9125de339916c920335e423d8f7291ff265c30a48dd8cea0b041dd8308910b1b047f9487d9eae3cac14f8da290e74ccc69d812f251a0e5242bc6cd06824342153c6cd219e0a9a3fbc5f10c9225da3cac6e109b11a2e3c0868b0d8a317c8c98cbf0d8634645a983410dea172c37886e30dc21aac3ca86d110ca21bc3d487d90fee304c1b983e50272084452c847103ca47bc56c81411a111fde3c0868b0d8a317c8c98cbf16a61b0c68c87950da221bc3ec88650f5205a41a086f50b9617245238a050d561ad429585290a9e19149258291006e304c07b80810fd70dcc1f2813922cd1e56362878118be05a434586f10dc21b0c68c8a47140a1e44684856519c611946c086490c7d1e4628f91ef2abe15140a8814908ce50ec6c247818d1643d239fc3c303c91cd629484670ab51c167c88f6507463b92345c67d0d8a469c62f873f19c61a2c37d86ed197e1cd443586d10aca554c684468b8d161a6438291a70d2e346c33e87910f0232fa3c8d5690d8a317c35e87908e7f1a2c38291a71a361b1462f86970d3219f435e873f0dda172c3c08cbf0f23217c5238a0501ee1a9c42087190cae1a7c15583311a7632441578bb3077e1e1612083fa8f031af439a885e8e7f1a2c8d384650d8a4c0c62f47358e321a7c1a08b528e234ac41d7468b8d861a2a382c6c30d1a1a2e8d38d188c5f2efc2848ba689fb026427992708337066c7058df305aa3802276c6df0dce0fda24fc20b20d511c61b2947888b350e433444418d8247a2205c5ff1865087e038821e87cf147cab543d585ba42ac1b8438b88824af21bec6790c2d0dee33e94d286c71eac9cf431f8cea0b043364311894e468217cc3bd23610bae35f9412850f19eca13428589c208043f9427f898e4e12102c12929d507b61e083fa8337066c7ae82d91e41066e16d82d71e3505ae37094688153042c8d4407980b2517203bc11305d249ba003c0a9081606240038077023236c41898db4800f02a403b80f9081634d4003807902d61e146d64079833636c42058d35054236b40cd8db1000e102c69a80792c35066e0548077081604640c4416b89be36e42058d3509c2138c6df8dc30c7a215a03cc25500ee038414a8dc11cf618cc8c18db8800f02a46d2807701f2038c2058d3500ca36d40fe80071b5a0df40b5400780f236c40038db5081634d48378dab007e01dc0548da503fa03e403295091b5e5934391820480f3001c2058d3500f20a8c15081ed1b5609546d6407980ee03e42058d3500ca02a46d28db503fa01e48528781213a066c6d6837d04fe004c6f1419b800e102c69a819b007e36ac12a807705030384149419b815236946da81fd081634d4032807701f2425c03cc0071b6a02a46d2807701c2023c001800f1b5e066c6d5825703da01e438f909304fe)))) (q (q (ReplayFast.packedGroup 6 0x47bc0a48545036a1884a0e8f5b0f9e418c3e3855b2aaa05d47708eb71d7e354c2b392790e4e54e23e3c51f077e251c37491ef1286151431083bb283a3d6c37186f109de51ea310c1510a3e557c92b84110d6e460c7ad456f8d7a291a299c5631c45146e93683c30dd22a5c28d85670ac62a448218a928a374be437483bf0786027c1dd8a8d22562a5428d88971136201c7118a930f223c8454c451b951e29b43648a8b073e1b141e386cf10ca218c43788070f661f647118a5307be2a4c14e851f1e4a3e8c306854485631a348e34215822a446a04fcad524da0f0c04f83bf0562257c4a38955042a226a158c2b124da1b2456a809f25764f8a27fcbe909fe304a158c13924da0f0c1df82b100da01bc803818885630ac456a926d22560f0c04f83bf15621b8c9f1851b0ade302c54b85330332188499b92b91831188669c88648adf05a42b18be715262c0437886f30cfa15bc28986ad0d524e3c2ad873b10d61154606883f0c4115be2d4821b033215d45c588228a37304c2b18c0889ff336c54a42b1813e37b41e18a8b15aa2f341df926d178e2f4410ac21b0ac6374209dd43b006e18044ce409f82721ba48f7926d077e22c46f686c90d7a28b44eb89db186a027c9fa92b9272a32e204fc3bf116237b45168c35156244ac65a83c3157606644ed89d709fe144c354809f197617cc3e48abd0d76104ca1d92dd29f23fd4906409f956222c4936912b077e0f0c5168cb7196a2aec09f813b09fe027c28d86a91bda1b8c8ef8199027604fc4ea89d906b647cc1d48319056247d438485770f8e206c41885d7042a0f5a04fc51b0d520efc1e18abb033227544ec835b0d7a12442b787c9197612548ef91f307520ac404f8709042a0864b2647c9a2fa0aac8ef91ec89ff0efc45883c3145a37b461a8169156244ac65a8abb033249b465b835b0d7a0eec3718ac3285e2af40da8d391062458c0cc89d513b20d6c8f983a9063247d42eb810b042a07041eb87c70f92427488c886109fe13746e28cad098e39d269cc81b11292b0e35e85e51fce17c43618cb8957b0df41348d38945b0efc89583c31162050455e851524da57fc558835b23c209a43688865100e1b4c212837d070a17c45618a2d1581478648c8ab095ab04e49524ac7a3c22822458c8b1028249b43748139158e47bc6f686bd0e2a21949618ad518ad4b0e3738ac7156244ac374813923de246413488bd11621af438a886502824ac40cc93371a152b569368a05146a4ae499b8d0e9547086c50448bd8c92462a458c3c30dd204e456391ef1bda1af445e8aa311624e5456a48b1878622b445892b8917b49b41e18ac71bda4e845028aa7117a26fc43286cd0d862b7c95cc64925713de67928f79053a3d2295cc6e728f622dc2f89430a3f7193c84250e58be20df26e8c6d110da20d437194d099b71b8c10d86d110da20d4a684ac7a7c61ba409c91ef156249b489583c3158e336c2b28d0915a606646e891f30f7a1f441ef83411699374656386e9027247bc1e1926d19b615945698ab1225634240cc8a351bda1b249f9816928ee0eec37195690de206cc8fd821103820f740c48dd51ba2045c87251fb8d7a44ac93683c31a122b4c0cc91fb038e026caec83c324da2b4c8958d0903320cc448c94a723f12b1e374813923de44ac1e18ab10d7a158c2b38ac719b2066495851e18fa21d8440d91e10aee4636080918ca56f53041f052b1abaa246436e91f9066209a43b482ab0602026c8f052a58dd247ba558d3e30dd20efc1dd83c318e249b409c91ef254a322c558821b163a4a9e1a095d8a54b158c55a814117bd31c609c8aad17b205048f78c70a517110c1c2527f873e062a8cdcbe123362ada93ecb1116264884537527b86822c4a93bc34114fd49c60cc8d0d0282305a936c5b924cd47a68f48610a4cf1b8c379525fa4562aba3d1c01b004a01b43d15257933a4914a1d5251a82a3602922c4112abd48860cc9037828240da8f4c99704f218625d2d47b1749476e0cc936f2171465e8cb876e9847308ca5f8bd8a38b3fd4a29855a9b5736ac5f78cc12bfa3c8a8d8d48b0ab546a607395f8a337050464747a382a606321a3c109068e1e8c1135197a13a0c128b8c0fb22e1463625d84dd0ef907160e287630ebe40d482092c29e473c8c7115185a6ea128a8b3d03522cd460e8319408a2db026c1988300a2cf57f485c8beea2bf03f4053515d878e545a8acccaf085232928a5cab90ac22afa8a1c6bf0d822c0289cc6b706d22e92895c6e312c140de81b84a2a22b058c6c051118c2e120430948fd8a4e170447e51098dae55542ad50ff863a0c6479750f3a3de43c67f78f5aa1db149c47ec8fd21a346fc2ac50cf8d72116a861c56717913d6e0a48151006d3c6e0f78f5a8cdf17e43374b95972a3c6a439c36910e542fe0f7947e9af301046bc4aeb82162baa85ac3bb2a9508ee1e0823aa143023cab250138062404a6a1c4e51a85427e25c96668e73137c39c47818b9a1e0284bc63d2cc9424e08b93469e2b17e478a508f81f6546a83dc03b2a791bbe37c86ee93e7076c4f94a31839a28c283bc671233541d60459512a0e7147caa841b7841206da161c36b058541761df949aa07b10649ad5013803e404a808c59d0bc53fee1b393709fbb4ae40f14f738222473a7b2c6bd0d82305a3e7c05b0f9d) (q (ReplayFast.packedGroup 6 0x16cc2f485eb04361ecc36b87c9191a2c744d892d118520d64363828307021bc40e2867d032e282414186c706b21f443e987a90f6e20dc4b893350c4604fc135893e87030e041f041c5aad21bc437981b32a0616a475081c502f60614874813f1cde353cac8907f1d851f2637183bb078644ac2b787270f8e1ba441985b30bd217ac16987b325a2086c0cc92b707920f2c3dd927d13061ed637985a9038a04fc56347b38436488436087ab028225c4968922b0a1630922f5c7c707861b8c1dd856f25a21ecc2f5922b154117ae3da87c90bd6497a3e4d22b15991ed69158a748f67142c2d945e98f8e44ac1e186e3077615bc2f48ab315b629e49688aa50bd70f1c72087b70fa6415a2f4c5b30dc61ba41dd856f10661f1c89585e91912342c5a5821b0dc64b4444b8c548bd316cc3e3821b22561b8c1dd872702824b442f492e9294a1ea43e887c907c117a66158b1f06824baa2d9d12b24da0f0c37186e9077615bc41987c70e4e0b4c2d98d1919222d4c56c8d09294a1e9c3d98e4125a2317a2d9c6e30dd220cc2d98ab5191614540a092d127f60dcc3d7880b1c4614ec915847918fd16ce37185b315a62b7c28a85e925a22a9c85c8a7b0f4e1ecc72045e9917622e41ad86c1028604f49688aa70d8e0f1c53d8e410f6a1edc3d487bd10b61f4c99a8fd10bd617a42f387090f2648ec1ef45b38dc606642d98d0f25a2315ca6287bf169a1edc72045b3833214540a09221294a084c3d387af20821d9c40591dd0aea481429d84e7097a011c8af85b3104a1caa3e3c7270ade027c936912b07860eec1df86e90dc61b9c3e38c75197e2afc6638199106632dc91594a5028214543d387af20821d9c40591dd240a14ec248809b084a135c8ac47c78f8e44ac1df86e3013e33049158b888f8f1ba41df809f0f8e22fc65e904310d922fe3e386e30dd20eec2b78833077e48ac41ec50b19411f1e93683bf07861c9c1dd86e30f8e158441e8941117e48ac8a54941a45631ba45fc199244252942e893930f4d20f61df809f05a640141e18ac5033214c437191f524d2459c40e47c78e4e15bc04f912b07860eec1df82d30f8e20f48028199158920f616983bf07760f0c895809f0ade1c9c3e386e30dd220f40cc922b0a162ae241ed2d1117d1f1e29886e90dc61f1c3da883d25a236ac802483d8a2a1b0445f835b1e4605040a1813d23ea2b0454f88a524d21b1c40e8a73107a0a0c2f5893f8bd245a245fcaad18e2308c4f88e228f8f145469c4727a4da0efc37187270f8e2fac91588b18a162f8a3e3c6e30dd20eec1e1856f0e4e20cc936912b077e1f1c458483390661b523e3c6e30f8e4b4457c8b0516062bec10d81990f751f1e37192d10f8d20ce968851f235a4424419941d117d1f1e1a0893f0f8e1f441f283df04360f1c5e847c78f7a1f1c6098bd1033245723e3d22b0a162fd40cc87c6927f0d045ef8bdd04360f9471c87d0917f1204a0a48b187760f0c546856f15321c9c3718a6d06824b44545889b878e467c7204897878e3b2472047c79522086c3e348338a3e20ca3e3cbdb17c61eec5e44727a4da44ac1e1809f07761c9c5f08a9b182e066460e850b0a122ff4603918905d63042393c5a924cd15de1f392ba8adf1b8c8fa809f0e4e0eec2bb8be10ade44ac60b8199077e2fbc9368c1d04361f1c6cf9242906b082c0d947c797c2305c0cc8bef12da25a41e38bd705d61f1c6084577813e44ac393856f077e1b8c16986c1106a401466081990aee32f48fa9412912b14540cc82eb13ce17445234577877e027c39382d3106a40142b7912b198206649368cc70d821b8c43d88210de61bc42d4868d0aee332c2498cb3231221b62858caa906b20d4936809f0e4e15bc1dd92a11932086c9af87d107ca0d045914863a59634749fb8894906b1b04936809f078644ac393856f07761ba409c8141106a2b548cd9271256120d68f78d1290671b5caaa855890630d0491147bb878e1eec8ae47c9878e49ea2b7c09f24da0f0c371856f0f924b4457147c98dc60f0c04f856f0f92192c46588c725711f261e1809f0f92142c56747c98dc64b442b747c78dd21e422b7c6e30786027c2b7921f153515be37183bf07760f0c04f856f0e4e2adc55583c70d8249dc7f947278dc6487a2b7d21f1589146e28f85452abe0e9caa941b58a2a225204fc1b5013e13fe35e905a874f1044a0a42198a3e47bcaaf8f5b082215120dac09f0d7a49b41dd83bf0dd21b8c28d81b517be2f6449f8941043608645ee851f23de05242a283a70ace2f6c21b8f5b0e2a1b743e8876907ca072c3e7928322d90e9e4a0893f0c422f14367886d0de620d42d4937a8433158c41991f526f506d635e8875225649b41df851b036a2fac10c8c13181614540cc86bd208242b42ba915d0b522f4443b84ff074e4c0a27fc6c925761b421d3c46509fd086628d926d225606d4609819912be0efc5f58a050dd2147c8f781490a8a054410c83a710ca15bc92b939c8adf257c5028d7d09ff4cdc60c43a78f7a206ca8b83a717a21ac44458a488433257c50283c70c422f420dad26d22560f0c1df86e9036a08648218bf50ace13fa10cd12b036a027c45f8c08836b146c1df809f0dc606642b7821b23ea06d45f38563141506d61df83bb013e146c89583c30ade086c4a389430432066437482d30a3e) (ReplayFast.packedGroup 6 0xa9e36182a693ab5204a8749b18ee60bd245fc4b703723662430cd812a1d1fbe7ad85488ee71dcc12a8649052a039c862863500a201b430291b1220e156c61993048ee719240b490c48c7304240f982272b121dca297c6bb05ff14bc17f43ed8e7614a498242ff8a5a00da17ac0d704aa0a4e2f8950e81af121c06b41ad95ee0cfc59840d78fde0cb49078255287218e403680d7012e50c206bc2550fde50e430d82f507da11ac24180d7035a0a4c26f8861012a024c45f8e211d323a2c7428e771b8e598c086804305ae06fc17f87e8917f0cb40b4920e90c31fbc196920f04aa01b449e94390c7250ba3f7c25500da1fbc4ea829501ce1824a1847efa18a120c304863e87db0fb43f7445d882611723f7c41304aa2754946829501ea117622194d3095d0fb6209805100da0954a2e8099065a483ca1d8443117d0bd683783250906367417a83ed02f246c217ad06f022e448417a83251b3a0e5c52e42939d2e05f47cf41ad81ae120c23581ad0526542483790c508ba3c340c28f9e88bb186c03384df10c2117485189b11c9a39443f78e5e9363564478381851f210a4e1bc848308d609540368293143a4a3414a943901ce03d421c844329a624f4257811d13623f0c7c28f6b1f5a138c08681fd1fe126c60ad84df00ce1d5484e87f129be3db47c387ef1f5d24be0338f891ede3ec43f7c10d2cd90a4e235861b05261fbc430c7550fe256823f7c9d50c720de406b805104aa01b484a95a510c238d2149c9d50c720a4430d8379035a035c241846b00a209540368f0d1cca061421c860f08861fbc4308eed125e07dc84a87550fe23eec26e8292925f026427a84ad227224ba149c11f1f7a01b47dd82931f8213ec10391d713ae040470d48618872025449e813528991fbe0aa809722720e3a149c5710b9e3f720d6c0d7090611ac0f8829306f206b4946861b0fde21843aa909d0fe21dbc4d88fbd22d606e40e08e1b05da1c4a4d8c61b2b411fbe73284df145906b62358483052608440aa80d70fde06b4892818a835b11ac24182930fde4a0430d8379021607c406b805100da26c408f88610eaa1fc40d689d7ab423dac7d68fbb09ba3fc24eac4831bb51fbe235848305260de408581f101ae0144036830d065a0c944eb89b1035a1fbc08f8fc51f7a3dbc7d884e51fe10a4e08581f100ce0954a84906f05264314186832d0c36275c3f78fbd1ede3ec47e384df011e585ca2a47ef821607c403385d515d63dac7d68fc3011e0f742719089252d06b612a945d06d2104c3048443035a22fc35d94d30a5e4e1206bc0d7025204744ea89e703e2276c1bc848308d6055c84e876f0fde3ef477685d522d63c6c0dc8e1b021e110c4e247ef823a07c41bc81570eaa1fc4085812904aa137c3f7928d1da63d5a06bc06d04aa24f406b8089012a060c4f389db06f22754241810b13e23e7a06bc0e72502186c04b89e713b60de44ea848308d6035c5058a2d88ba1fb480c95ec94173dac18c8fac93e307c426f8aeb2162049477749d793ae3e124f3c17503063a3a4edc48304aa01b486281751fae1cea4ebcaeb1f1127560bf81831e0526c672f8e691cca39441898aea9307179c33f891a92ab3ab4af386168997132c8e749438d864982121c31f09ea47fa08dc2430235250633a8601057e19a249fc3bb058244ea388c6c127490ede38883b6925f01c401b82950a5e296245fc4f5287238f4297936c917713d4a6141ad81325424946943b1de24b242599289035a14bc09b4635890a595c31a8035221e038414a4641a016190245cc097125d225e0469104865313740858329228121b62ff86011eb5218e1dc83ae901b494480547c98aca158c5cc42818502021a3e3c14703c11ed629385588f671bc4a4f86f28e4f406c1824621811e0c3c85245eb962a2c642b18b108bd3350c88694de83db1bec0f645b38582534a2b7c4f51c790e062db8eae838b55ac35a91e4832f064c95b409f87860eec374809f0e4e065c0e28ab706b60e049938ad68703065c1dd83c3013e071455b87271242065c1e1809f038a49b489587270d821f1c5718add070210949ab92771b610e060cb81c5013e0f0c1c08ad122562b7428a872707762adc1ad856f15ca1b041c2837d15ce1ad47f688870b52292455543818e4e1b040cb809f078649b40e28ae3225621d441c856f15ca2b7437486e707020e145738fd312f90e06212844325a64d5a135d0850886193a0e2d26d013e44ac0cb87c70e4e0eec0e28c990dd20e041358d12870334740cc86e30a620504a5287a70f5e41043b38862838b027c89581970f8e1c9c1dd821b038a16cc1c08f8f16b116ce2d981990f8e086c04f819707762c8c7c787270f8e0eec2d98199013e065c0e28141043644ac2b7897106e60ddc617835704d217a440687d90ed20f940e5833101360c0494694088bd3145436086e70a7610940b48617070a36048058c9d204616a47f691d3190d16ce39381c50f8e086c04f912b032e0eec37184a30ec61d7c81a9041036a0e06a528c92838b07141c083bb032e027c4e589c70a3e1c9c37491ef0a8a16cc1ac8621185d16ce37493270e4d0e06374872704d70d6c99341c58f8e086c04f912b032e1c9c1dd86e305a6343451d8c8f16a2066495b83cb07921ed20cbc7c70e4e15bc936912b07860eec37486e31066))) (q (ReplayFast.packedGroup 6 0xe5c5028fef004e25a44a8893912ae158c3678865100e1b4c212807300da122a013d3170f5601c4417839701ba26841ac8a3d004e1b9407780ed276a52fc49988c701d642e41ba89c704d2464c01488bd0d3503ae06e8071105e0e5c4d08a3d297e231c11b8d6481bb01c44178397004e4a3c50280dd07d228940758a2b1432158c4c982fa87d326144bf85631326169444e40eba51e009c038882f072e03743728a0510ca1ea4403853307d242dc07582690d8a1b0c45e89948a672814417806f00da2b6c2d28237142e062409c853287d326bc4d685631326169445040eb90ca206c3d4882f25562814039806f00da42e409c81890ab6084411b85130d9652ac45640dda51e142450240719fde20bc0378a53046e1e8a013cfef01ba4a3c41780ef01da03ac038806f00da009400d86fb15f2054c013818907d243a43758d6723261924ac04af980de03743d14adb81d600946fd81b1105e01cc03794b724810376417823701b9175e97185d6845309bc48c40dd905e1bec41783c101da03743758ea907f5009e00d8027045209ea56ac6750cd108a641783bf11c9088e11480c904452b1e2cd91348aff15fc3794ac38b2a484a560c67f141d2af61de92529563137c22b4aa58cf255f2549c3c728de3f42523c6c3148d29b633f851c905f20bc038806f072a1ae480e4a478cfe381250ec3c3017219ec185482f943a0e7c5238aa5152629b4039807100de20bc09c89510ab641f44c28aad8d8a4a42552c0eb01ba01bc036882f031e053c1244a479fde291a549ca6d21f228f4036806f031e20bc0a783eb200d29b687c8a6d12d22a4c5028531148d2a4e549856300e601bc2ae882f0b5204e46b04a938422294a536c06f00da29b409c818c951b07d41104a4780de01b45234a6da1f201cc038806f14da156c83e8e59134129b692d92c50b722812523ca47031d294e037806d031d291e11c87a2943b4a3c42349d58d1a19121dac6b905fe0b1c1da49b180ba2eba498c2c1076524be2908fd891b71aec1d69532917f1b0c3628b16905f01b4037818c8ee7199c336832b2a651d4e09a940e8c7b193422286d50dbe1b849144639a36620bc34f4635a7124bc22c0d13f0a821f3a267c5f704aa184a1ebc4bb10990c06027808685030a0446d429b8ca63dda149c09525ad0a066ef81c10376372a12fce1503823c0a074c0e90c6a035c5a040e98c6a035c0298483082203a404380e303060d5423440e98906104431a80d700da0a04149846901d203d414d825f04c226746cd429389060a0484980530c6a035c0368411052618f428f83550292418c01b945d012e024c7128301033637ac4984355852647bc372918a8527114c33b918a8503014c24180870822120c029806d01b6038ca1d8469051e18ec4f340d780da014412a80d7010e0a0406d80e125020d5431a863b05261044a46435584aa014406b8281010e036c0368a5d00a2035c12a816905010ca6af1801116150bd604580911bb10a9e2c084f328a5056e1db906a81af1dcc06b4137acf642ca06bc13703060a9c0aa80d704aa0bd44ea90c482af174c19441379362431412a829501c20c341bc9439143a0a9c0aa80d7026e055c84d89d514a6061431c4157854e095402880d7136228748629439052a039c07086f1026e056c94686df04f61b8c183830d06f211ac523815706aa399a0abc1fd023e055c3a687530fbe41e41fe83d7099e3e041ee8f9b030a3c22267c5350096455445f843282b70554028806d14ba426c7da413781ae26c4862825500a20a5407382a702aa01b45468a6d125e09544d88a1d251a4314a1c86f10dbe014414a82a702aa09ec371830701ae1b8437a94d301ce01b40c29107026e0de40aa806d14ba118401b84cf023a36640ad81b90e9a427483c876f152607c48b54a939e0a455471f4a6d8d3a29b2546c9d50c6a2972536c2a703fa2a3412a89b1143a43140aa80d714da275431a8f7494db2a344d8825528721bd49468051052a0384a6980e7143a0a9c0aa806d030a441c09b8a6d1dea426c77b4a6d925e09544d88a1d251a50e437886df00a209ec371830701ae1b84549909d14d904deabc86bb0bea265c6ca8136952726c4862837902ba0a9a536c76f099e36640dc916a925f2a3412a89b1143a4a3486294390de21b7c028829501c20a9c13d830d01ce0de406b8a93154a426c536909d125d2a967c18fab03fa055c3a983fd07ae0f747ce81851e152a4e036811d023e47a431a8e62951b09544d890c500a20a54153815501ce01b422a8a5c94db56940ae81fd1cb90d5653683551f523e047b481fd021a023c26f95e294db56940ae81fd1cc118e67878fb51f1a17541ee863894bb156c6c086b913cd24be271892e94a726c412a829501c250e4529909b1f8d294e12a89b1143a0a9c523d439251a3e2c7d98e6b1ee23efc26f810d03fa047c0478f56945b137425d8511218e029a505c08f011602446fe49f18a4a152a4f3cc332919275e0469016854f035c12a8773054e0a4c12a805100da431414a816101ce265ca8742a78ee6035c12a89b1218a0a9c0c189d4854f1dcc4d890c5169e0954a1c8a1d01ae09a413e807520ee27540c283972a1e1ad42a48e9d054e39e474883dd1d150a9e7498e21054e32e429a8e9a854f275c15389db8cfe332a4ebc67f165d) (q (ReplayFast.packedGroup 6 0x25c04983089f1f37546b54d8d84d223ea218c6490861018604180608a5f17c42974d87878e415a6bac6e90dce52e2329cd871b1a194c6ba4f8b8216455a7c4c10700f53e1e6ea91bb06153e164e98f83ab6611327c0c44b15853dd633b91472a893dc649e837c9ed704e427f4f6984da322a7adc09f11c93d5e2f8899c9e472874013882e8b5719242d54f2186124c541854f0f9a9a26bc1434bcd8b962f32786c10b278d37662f88dd884631be41184adb805a2b6a3a8c0cf0ea11e9627087a49def042c77b4159820605624b4ce9312d11a8632486a09c031c0470042458e020912785c03320253a4e2fa8e9285eb023417a4f098d824e1a4c7c98f0cd127f69ee89fc9e0f03c4a5042c3805a0b0a3a8c0cd0ea13c16084964e815307d405447a583ea1e9269fc6751a7d3bfe36093429def137c8c34ef58ce251023e4c7c9287d28ae3e58a2a940b4f7450247c9a8861f242b38baa9de319dc3094eef8d76105c2a094a28ea71b9435d913f0ea53a86a568a369217111494c4431921610c43504e27a45a1aea578caf11a922ca26f0c6e1185116ae232947b0be216ac4854dcd9c4e37346f08ea09c531b149a0414b8d6a052c4cb4c658a2a38a2606d33f18193166632856318b13bb602d80369da70f0c33c8ed29dc3058c6ec4dfb9bf60c0a769ca1d061602cca414ec986b2277a761c111060d3ade33d91909d5b17c428f9073253210fc31a4ea98cee382a74ed41d08a53a66249933088e311c41ca4e9787862392749c43d2b7d3a4608989c49d17534c8be8e858d2612b2192d28d064939e64fc8247077e0fea73bc05700b607aa737c0b9233139b601b8e6b932e30ca733cc291cce1bc2734c5510729399e19683949ccb14aca48463b887e18ea731c44b2b7d39862e091c09cbf167c38090309cbb0bfc2c449998cf2266210fd409285e087a728c6150c321ad4ab94afb8cf22bea726c60913cd39064ca9060864b0a5419283028c7717c4228863a8297052caa04e3f8be650ba71ac6e103cd116694684589c4711149d64e21852a50e44c04e1b828e50f2707d13f031937ee99683069be726544ce4ddf8d6a17dc3f74ddb8d6e18ae3158612842b063410a818a9bb317d44064dd181c603cc1244d2b8cfa34aa6e5c1410685371e1b28dc69b93164c3754dc79cf650226e2d4dd0cd5091612295189b6301640f54dab8a421aea6cfc1992789255eaa780368c77149450c454d813e0c222a3d54f12ad11362d0844d0a8e151421d90f0889b1684291852521e211342a6455f8d6a18ec2af46438d6a154c3214d9b911a13ec8c94d3d872e34f26bec16f14b90e461b483909acb0a3c3214d6189f628da34bc6990d2e03da6a9c99513cd353e2948a529a7314246694d0b8786336e05c85a503cd32d63478e6d09e2471a656d283059d323697d839498e30ee444691932b0634ea4d9c9b30af131561cb83f898532f9437847918ce6464228dc7910a35308e070900097bb1b8c37842fd83da571417e953517b3068c4fc4bcd8b9203da17ec2fd05e607b40e795c2978b160c37947b38df61eca5d7cbaf097612e47074baf9f2a12fc7084ba58b7e3aba5c5d56920d52e2699a897104d22c7609c8b1c965f0abc33f93e7261e283a423c4a7108d2c767b1933914392c5e7f286f496230f0c05c942a905f0f0c4174b0ba24e0c0a1dac5c10b4d08b62cf822c8037006c1da4581803616024f8c01b13e122e600d88b88527006c1494a5d80362972297c01b0a5d0bfe00d82fe93cf006c4f347ef80361fba1f6c01b07d921b600d886c8c6b006c31a42198036086209dc01b02751f3e00d87ce8f67006c3d94b01803646a257dc01b17492be600d91388f23006c3c848ff803623fa27ec01b09f92b6e00d8d9a94a7006c9d94079803601e2525c01b247d28f600d94f2946f006c9a44a2b803656ea50cc01b2899265e00d8996942f006c9784a1180365452502c01b27dd27f600d93ca93f3006ca5849f58036527a4e3c01b261926be00d945c935b006ca3249a1803650b24cac01b2875261600d93d892ff006c9f0497980364e2a4b4c01b146d255e00d9122927b006c49e49518036442a4a4c01b24e524e600d91d681ef006c07b4037803600da292c01b0a4924ce0c993769207210c41d48eb90b240d499a897104d204e450e8f6306624eea46bc68d0de908b600d86f90459234633d901e918f0f7c155833112b522b64338a24915319ec91848a19c861bc244ec5f9292d211e33982b0905f19ec05c830887f3006c1fc466faaea3c547fa866e8f8f514c153919c8f471a34901454b88a237242a546cfa8c6436a365c3bd1e5916f635d8573803644c2299c5c10f69107619f8aec87d31a34a63437b8b7a467217dc6950de103be155837a81db170498d40eb85560b8206ec6750dd501ce0d387c680e3006c9ed406f88761ee2036c2c1063e018e35b9600804f0464967401ba51e211c00d4025880210b200dc027105e01bc036801b046e063c0c4890311a20e5c09c88d700c64a4200dc0271206009c7f7801b004a054c4178a4b11d62814468841d2589018e36288d6804f009c508928f1fde009c417806300e23bfc4bc407193f251dc92d882f1292264c454823707821b3c432881b100e018c2d48dfb13fa14543698df30ae6169425c89f4804f37ec9478071105e) (ReplayFast.packedGroup 6 0x315c2848c4c9aeb35d46f6853d27422f426bacded27422a9a5e5c679117914f60a084fe84cb05049b994be813b3de4222853d013a0efc33c837d0d6a17d42fb9104813b0fac7bc84451bda489c5e5853d1aea577422283850c2e3eac35b85f50bee099404e90f09aeb3dac6ba4bcb97a214245e55105888e44143f751698c922d02768ced10f593de69f183eb1ef2159c6f68c3e9ef33de46f68c449ef314147bc51678a0a2fc45fb51598cf20c2a7bccded18a1263e1178241216114f63648a2f0a7a3de41cf8385210a19c4221809f1f0e10f42f992dd07a60bfc4c79063057600dc89f864f0562131c1858353023250da253c3bb0582263a17fc4a706220afc01b82ff208a47428a5c5bf01ed451ead49170868f0c4c1ee83469ef328bc1c2853d210e23f45178385210a3de4240853d0be60f4c80082bf127a449e29593e49ef328bc1c2853d210e23f451783850a7a3de4843cd3f00b223726c4c2d3210a0e142358487073e369c6c44f25a80a409c1b784cc9b133c947a4877b1b113de684286c90c9e19c42f990868a7b28bc893853d15e3170446b453d945e0e148a591270eee42141a78da70d920e7c32484250d1a43d429e913b1ef114f6364913b0da2219443788070fb2451c29e8b4d15e2086c594514ba24e28bc8428da713ab17cc89189d48a7b1b4c29e8b02a28f29e43698a76a273524c08a818aa24f44e4893513b9bda4fca89cca2f210a1b241cf8da7221a44c645f8e52a24f1b248fd8a2e9fdf19c41c285f3280a409c88586951fde0b244d55125a51a0a3458551238c623fd452a5121857a3ef2889cfbd138a03841684c8d991a3ad2887c64f0c2937263808dc8a21b42141c28487069e358a7eec1ff1fb9442ea698a55059203d471e45878b0e0a1a831c2bf131d06b683181aca2130d04ad5426184c2265c07382949c6719d4719462d8c5a3602883c17f091927a604b809301b6039c4f45105812e3ef2876c0f118511f1e3e3917ca1b71a34a6950b187a64252713c5f91c4e235a831c34120c540562fc868d1e2a405432242cb87620b2c7ec509b887a3dd284ac6950d2603da818d0311929424e5e6888ca113351c4db5031a062325a843c68d1fa60ac47fa8644a0ff41cc9f1507da50622821e8c6fb29590d7e1af83d0a0e73164729506f8926240a831c33d17213f4e34695092b0e3f4a82dc2ab092245f22bec6750d1a0ac42be901e94e3179c0cc8a70920725f448191b2a06328949a291b29f03129c2cb95050b1a1ad4376897684d709ac1c247bb84361eea25acf81096940b619e8e048afb15f4985501d8d1a43d280bc67f136d404e6fc84d6841f03dc5e6820ea00f113c30b50058cda199c34a926aa0033a2c209917c9d0b3a143364ff39fca1bc27f8c5830de93fbe01180210d2a1a4c16484ad0cd93fb634986669fcf34fc02a88dc8c3f00fc30f4fd7895a54b48ce4fd38bf21a347f191b90cd1316636186c518b123f62e0937d11f93f1e2ca88fc803706ac00d86ba9f8b332c57393771a4909961d78265076228e4165c0f105960eba7e1ccf119ae124c6744f7f8142470a727cf7f0a6a393a7e0c70b228a199a7dfc1ab0b3214b4255858e9b07345c6c18c8e9f27035c7c94fbdab6e0c0a7ddc5b521d90a7e7e4829e9d475054a7b4dc588d23a8c38580f51b893ee631986689f6b1a4c9c84ee383fe3b8a7d9c4a52341157e2af8d4e93ef02640498baf13ed38ce4938dcc85370a6c4834c3f9c6630fa7bec20b0ab93d6605082e485030a0469b4dcd8bf2353e9778d4f006d365e3858ea314a911ee23d847908fe365a5a2c50b0a0a2d126d0c5450dca185a23dcfb908f6368214fccd70a1233ba140c281053e37326d3d5091b4e534a719c50918891ee63dc89d30a4928367cc84bf1c2926ae1c289af22f919ae19582c88ae719a433580990ae522ae50689f71356245c4558e331401194e3068c6685b303f484342a19e2637dc16c8f2e85370a6c150865285373d6414d8f7c97430b9c5d048958d7e22527d8c103044d319e63391129f3719dc8c84f939b1611d47cf4e999692124c5ac4d83855e2ec2633cf9308da360a62dc3270d3531262cc88e497a7265c6f9414b93a6112c0a549f1a68a1b3225ad2bf13a6112c2d0867728da136402b89f12b6602ec07184b520592dee0d48036945f469c5178ded18762f1c5548c6704362f4caed8b7a97a728bc6f68bc718ce2aa428e932f18b64f8c5e985670272482c6244bc7a34e37b45178c6720a24e8462d4b79865a1bc2517d1a716f228bc6f686c927c64fcc97e94bd18b12de61f38a2e96c73e6ca5d4a2f9bda28bc9f18fb31bda1af442f87190d924fcc72986c318b21a842f5867d0d3e14241a08c38945f37b48288fb51ca64f8c3548bc716c604e490a920b241210945178c3f0ace3142517c6bd145e2a9c5bc8e9918bd2d8e35e887b0ece13fc5e88bcb15163ec45b14fb59bda41449f18fb51f7631442b3920b187d3eee90a86bd10f6394c5e987fb0d52482c9048425145e2a9c62f849326a24f12517c6bd0ace28bc6214fb582722f4e72984ff0d862f445e985670b562f225e3cc39178e159c27f8c310272482a7d9cc4d0ac631427d8c21b269d3ebe04b8dff812637fa7d6c13922f53eae22286170d6a15227d4c67928213e7695f844b2b663e6e13c89f09f2b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a41a988ef1bde136270cc6730b4a0ef470c86ea9b17362c8a38e149c3306ac7c04de5834e051c0f244a18ce61284afa4dbda63a41aa6b0c6fb07824ee49db888d1ac21bc249fc93f1dc639ca49fc1f703f63a32036c06d127d223e0a6888e9a7f42e46f291f297b32f640384cadaafe542478a48dd87760b0446e80b718e3148c5024c4986ae3c425ecc2c714092f1e3ed9140978b19f4155924e977700cc0d84af986d62be25adc09f0789015602a8f20968f1af48244b118bf22862586c5a911ad2be63008dbc8f73112c3dc4af184c622824fbc0331cc927a63239608925717f463845238bfe3eca037c52300dd244e1df83f887570eacac148e181b639e2467c5a516210bf637282fc915717c477047f786ce2be23a9c6fb1f691a3e4fc87848c7742d43794063858234fc8438fe700462b0c031831f048612b2036c2c100da570c2d984f517b11056a03851c87db1aac42887a92769046e042811a80c3386403082cb13d217c41be801b07da4b6c65643ed80c217c4165837d1c3219e445e801b07da105433c88bd0be20df434682b11302486c04f8af1061643dc71e4415813e50147908059082a114c7de8303082202b41a9874f05221912290c3c318910fb603085f105960df433c88bd2ade006c70c8365077646bc7778f8700b20c2418580272b390e9663389f68597018416585f11cbe006c03085f105963dac7f793e307da2f1c63883a51c321af431d80db29260fac42c8e53206a1aac8288169164e22ac0c4856702720dcc4af43ed80c20b2c9d5801a874b238429092271ff618ea165c2cb003601842f883ed074a45a432487f7117a1b7c37286e7119e3fcc6388753012a024c9eb956308ca441a1d2d3e300c20fb470c801b069e0b2c36486bd12262f1c347930125764fd43e4944902d20cfc1ad82af2bb20e9473f91f92b56138c08583c92965244e347826c919f0d941369021276e08b229ec3bd246d0fb61c280610ce21a3415886f50b8254b2165c061059645a400d8e1916190b2e49580610a7a386400d85f102d22c342248649117a1a84381873b0dce19f41478d5f069e149c16583ed0336244c88488ce961b1b2435e93e30d1e4aec9fa87c910b2576c72990350d564ed42ea8b4516711a3e2dc90f502be4c0c52486e50c6247c229ec38500c219c445e908500361b24338868d0562104ca7d86e30a7a1a3c45fc5c10de914f61b28e2724910b3e4d78e5c80c314f445f83c30cf20b3c70c801b161a36c40304b0d803614f445f83c30cf238646d882cf13d2112421c8995281101861be86b713d201844cb8161072922fe167853d1c46469c35e93e310b2394c81a86ab0d8630345dd93b5168e14245ad42cf8a7a414416786790d924c6429e82cf0cf222fc8d38e1900361b24a028bc5078619e43278b0d1da64c541844bc587860d9491b8417235e53bca5180b318520c2c013816a859f0b3c45f91a70a7a09b4364864f1ca211442d1814f209e1ad430986df0dce2f14a0742cf859e1b2400d910f0bea05a440642cf917e469c29e826d280a0b3c70c86c90c9e0d3c9f187c9260251249fa82af067e3d721c7c16f071d430e059946680c302cc0a680609b6344941924a2d820228b25f6c14d1b612c1e1b283bb145639ec6464a99a8a248ba29ec53d1c32006c35e83eb1b12482c09c84ff0e2a394c3e886c318322fb454c8aa3160d015602a91129fdf0f4c1c28fe59c7e2f4a67ac51f0fdd14f68d393e31ca61b0c606853d19ea1424687453d8ac614f456f4fbf8cce0a9c37a4753887226543a9893c9efb0a3c1ca4f798df630a2238c1b708e13c9630b84870c25397e28f8da09c33006c700d193072e05a46f9d0670726522ca5a855a97a7114421f8bd29b13147caa9955f02d250546ec843f1b4135d689f895496eb0e5c5ba4415a80a114c20a8411264a4b247218644995b10fc6f94c7186ce38625e3cd5f059e3f9465682632496154c1ca4b8b8c9e55ba586c64f26320164a4142cb86ca0b2c35d4ae982d2062a4d5c397293926267be906a917f1b248fd4691a6d20e3a347c5f30ce2193ca02910b0d1e1a4471e82c90cd902766389332803737b404e801b0b46469c9f188bf26f213fa45fcbd11c46430a00dcded117e006c33c86c920fe4f8c45e93f2803722fc6f6809d00362f1c364826d0df641fc9f185f127e64b9c45e864908ca449c5c582372ac6562c4c448bf813a006c7008bc680370e1400d809d135619c41e185f320c60f4c84291050d9222fa4d5c01b135619c45748d751fdd2ba61c2801b20020b1c04e86c907a642142f588bf9b4e45c22f5c449087201c200dc9ab070a42146f6809d0d92006c57485eb1b121b2479293f28bd72ba46f689ab210a1b241cf8da723062bc488685eb117e3772574cf790139006e2cc85f3070a0f4c1de81ab1f7e26c44c2801a935719c404e941b013a37b43388e5f0b3e1b244d58b0d15d20cfca9395d8a30f19e480f518395e2193a8b8c9d50c9d45b61a48c28a20b24f424091268da732443698c8a9e4b12047a84d898be60e146c48f24a04f0f0c7d44f79878219c437d8f2c935717cc8428da7070a0f4c338859f1cbe0e7c1a7910d1ac6409ca0280531baa524c08a8037135603842f184150dc6236c0f34f6b888a45a26bac8bd20fd313628a8264813b469c6f6809d1aea) (ReplayFast.packedGroup 6 0x8ac96a8d4d11de4fc421e8a1303d23c8c13b91e9034e06a4291931301ea43244ad4a138cf2353421e85a527e2051c2ed47a7945e332c63683c71939176e20791e91e45148e6de835d16f5103e2d288d087c352943d39041215a477482d91ec848b091466483e11936103c57285230bb634548d38d230436307c7c0918503263aec93b47bb8df240422edc3eb24f634141228d23081e2b9460f86c10a4633241f08c9b0dba1da42ed81931f5a4b2a2edc06f0b420eec75a8e2712fd148e5e0840f15ca148c68a8c1f1ac21c42291cb5f1782103c57282451992148c86682110436348c37c95188a472f0460f826f048a332419d840f15ca1f443cc87a91eb20ddc7d68d04881f469c69192730a460f8464d91a7081e09b493c8245199229a460f87150dba48fc3e887b1171231aa291c24519920f8464d91a7081e09b45af8341183e09a429182ab24f2349c38a86dd10ea1f443d8883907ca4cd41bb8371042231ac09c86af157a3d8c2ed865a8a470f8464d91a7081e09b493c8c1f24fa20bc134853d243231aa207d1a71a4649cc20783e119360ef429192d51409195e1348fde881f307c36083e119360b1c1228cc900522f042f98a69081e34145ff867d1a9616de96a8a16881f469c93d425186b21b0482a86dd10ea38bc7f5840f0f6241041b8857504a2012450943e1a4e22c741228cc91b1231ac1e38c1f15ca16dc691821b0f760f840cc87d11a3e1ea485c8139242a3e022dbcae5048a33246c48c6b078e307c944915d0326066468f85b71b22195c68a4d89a52236226cfc5131b3d4a469388b1d983e0d6c3608245199249f448c86dd1c5e09a43ec8b1ca4fb469c93e48c78dc21b7c1e180ad2b1e58120cbc197027242e43d387a9215a1f444639176832f169405c83c31ec607a41088196a513307c3609162a4e714246825271978249c460f51f38d7e4ca232bd4a50f4e42b48f98193033251cc68f4245983e4a24572865718d60d64360927314d2091436e87b113be25c468a81391f3b16847ce4245983e1b0493e87ab25122b9460f865718d60914a5f8d14a51f1bec31d5289a4e619e41df8fc5282249f6682927b8a12348a768c33d273e09bc76852798d82307a93bce5918d549ce5e08c1f0d82195c6358859206a4e7c5af46579a7a195a938cd611231195e32b8c9b1b13307c1ad8e2f123204e47c0826924163622936c26f280135861378b5e90e71b044db86af1c5d195e439836526660ee473d83950412195c6db81b08caf195c1b28a691ac1195e9278d271a760aac5e08b5f183e0cf413782df0f361e5c81a8839276a1abc6d98656a4cf33645fa814115914986555814118b9497e5a48c0704de2e9a92dc58529f1495e5f5833f16d9465604791948d131a2424d5253a49e09b2928c1bd1c29493eab883b906ca39ec1cb838ca4974b54038509b8d92426c03052438d7a421a7e2c3c10df63f1291fc3bd1d52492491b81a725aa01c416382bd04d901c633b8997281601c2843c6dd26a6394a253c2691ee90c4633c85f300520b041c284a70622421a918d0f718b548a69068c28a1774e7c19d90baa427191ca78520f8dee2a92906c0290c753e6e1348f9b00c147fe19e828321764e7a816c33b23e1250e51793a312850fb681683ed196147ee19e91f09de33bc403051f184de51d4855944697bb2f7491b4f7d8d723df28f4c27904ee00da6e0c2591b81478635d900f026628f23cac10300fd0a2609384170f9d09ce36f8794849b0934139829d0511477e323956ea3af017c02c8f2090ff153c43f406d8df601b431d4bc59fde2f147ef4a6394c61adc18f4e2384ee19dc2d08e2321e23e728e9c44507094746532899ca38319dc96f46358a3e10fc2288634a37717cc16092dd0a462614b0051b98d824aba8d8d20f0e0546a62a7900ea1b346849df8d6e9ff312fc7fc90d881ff03fc31051a189ba12e443c517ba0a245ec8e7519f821e1342275c74b0fce13acaf081dca1ef03d487b519d9bf212b28cdc5250a914666a819202a3073d142758f4aa2e344cc892922ea28f0af449549839a4634749fb89831a492c062248439160224f28a0c309004e0c2a467c03301720d744675139a26619e41c28f209aa710f422786031aa50e3e2fa838e92d351ec01b827912d1417633c802104f2113c05b838520b90e3e4ca838f006d2c060b7839116020a52899c6790bee09dc30b51258d6a4b6c2924ec39d8637ea889cdd509a1443e8078e7e9153165c454510daabe118487842ff8be64b7417f510b8dee3a0272ed5e71cb924be4978a391d294426381828f0c9211949d493211afa24f2882c36925d9299e2f389b68c570e4c8338a6728721adc319862aa05307140304ffb8be625da7f7d29319612fce35f86c117e53f9e12a84589f7317e47f18fb89f8b16948994fb3887a113c4ca43e386620f8a7c0cd1502822b927aec14116a13b8e5d8814115113b860cc91f2887717e423384a50876108a769c4a523793a361b28e7307764edc61445ff8bfe203273fd2831f7939e68148fc49ce70d947884df382d237cc8c94025ab2a0092732c09701260c1a72fc16929fe0c040c544d99baa136272ed1390319394615e95609c4f1ae4aa74e238b42148c21d84a505da135a6f7c2bf105d079e05c83c30ce61694791882f143a3d8c0f382bb057e)) (q (ReplayFast.packedGroup 6 0x566c39488050e421cb42ea815701be12fc8ba91a103a231aa112cf4902ae336c07c80df021e04546fb8ef30baa08947a184bf0e6606e40e081bd1c8e3afc2838a390ebb3d1c2b684dd178e35ba399c10f1bee08947a184bf1e92045477985d519b603e48ba87310e661dc4402851101aa45aa2dec5551cf908961128f4502ae038c208848310fe3d32112c10f1bee022c08a8ef3022e3cd47a4815701f2036c4a78f4300a628b425b84bb1e8e104c15394fd2a5a496c2b68ebf037a07bc112819f023a16f2112c4df00d617543ae875722321dac19c8224945b137c08a8ef31e92055c66d8ef710021ffc85187f50e5a456c344c10f1bee045477981d11c8e03e406f80a50d1206e40de856d143b28e475f494f822a3bcc0878df7097e3acc77b461f9e6a3c4c30f90d5253d23de75f884daa623d1a344c0f901be07440528d4318d513360878d6b1e8a336c07c804100f61c7c199c7e70e71055e7a5815704a7173c7a441579e96138466d84cd1e8a094c6fb86891de6045408c8d6b1e6a00ec07f8f4709762f0451683331d4d03fe08a8d6b0076046479a815709c2336c07c80ff0a223a9c3ff8d630e5a213416982d7143903fe08c8f35022a35ac2708cdb01c612dc25f882d1e863cbc20984af0ca203fc3c988bb8e46423a07fc2d7061e01ac15a923b0496005c7898a3d11ee03fc0fd81ff1d7e04bc73e468982ae022c03584e119b603e407181f50d1202a485287370ffa16c485385111ad612dc25d84bf022e3d1c7a18f35163a3d32344c6891ad6045c5018f34905b12dc25f88bb08263d0a344c1f509c2336c07c80e30b6220044148511096e12ec25f8f471e8620b471e45b18076336c391959a82af01ac2708cdb01f23d3c34e8f3502323bcc2d88f47080e12ec288815710021ffc68a87f50d1116c67a7869d1e6a045c08c806b129e1a7479a81191de607d42708cdb01f2038c3438ff91e86345440088290a2216c425b856d1c79345666d90a32c59253e6b5803b1de6022c66d80a90e3e566a129c4cd1e8a3d2c1298f47080e043c6b58f4b19b634544a78f429a2b01048d084b910021f84217494f9e8e101c0888ef303ea044c79a806b09c2336c07c894f1e5e23dc310494f9e8e044c08780e1129e187c17691eb0c1a3bd230fcd6b1ac6187c789494f880e138466d900884a7044477981f502263cd403584e119b603e4129871f0e521c8c3f388050c42253c288869d1e5e0ffc25b88bb1e9d094e0888ef303ea044c79a806b09c2336c07c82530a221a7425b8f4f1a3e3cbc3108d152146253a68fcdf9117534560888ef3021e35ac66d8d058012566a4a7ccdb09c2115a129c1111de601ac2708cdb10021ff48518253211a02a2129c1131e6a038c18a830f1e9e3cbc33182531bf212ba129c1131e6a0c3c79783151e9e043c1298d6a899b3d2c27084cd129e3d1c20c8d051bee043c0898d6b1e6a0c5418780d91e9e3cbc40088bb0e46094e05884c71b263d0c6b182529a0b3d2c266894f1e8e138468a872f0e661c8c40280d91e6a046408b8d051ad534567a584cd129e3d1c20c80db1a2a35ac08b81151e6a3bcc18a830f1e9e3cbc45d8663096e408c94f81d10b2e3c4c723954304ae3bb268ac94f1e8e138468f8f350232345268fc41919b60c5418780d91e9e3cbc40088bb0e4612dc83d8333109934564a78f4701a6138466d80f91a0a1c7c3948825100a43ea682cef30076336cacd494f89c2336c4a788010e46280c79a81130232045c6fb8ef31ad600ecacd4a0386263d024a7ccdb01f2144425d84b91bee3d0c0898f35062a3412266cf4b09c201f46fb810f022604446b58f35099a1a7406c8f4f1e9a3d1c27791a11e8513366b58ef319b603e414240d999b603e428884b701b10a1603288010ffa1c8c054800300f503667fa869d1e9e253c266407d9e96138466d80f9011601f473e806703fe036203ec08b1e96138407c80e301c2036c5018ef3022a59a46b58f3500ca0a1403e4d059e9e13bc7a6407d8076336c07c871f0ffa01f4288869d286612fc7a784ef1e852f066b580650116138466d80f9097614443fe8285850a3d02501cf4b03ea022c2708cdb01f2280c06cc7f301b21ff42b68511096e12ec5e04a038422336c0328d6b010a17745014cdb9e9211fc23c84731ad63d0c7a28f4d022e13bc664cf3519371a747a74c6b9c8e307e2838f4697833fd47a34b89904a1e925bdc1c121160bc25afc69d1e692c7620988bb095e3cbc328860d24763c4a572cf4d09de3d12283c1b9037a3afc094850694d3357494f82d305ae3c4c50ecd931e5d284e1ee8f40820b1dac08285d50682089a477c6f7172923a6a3a88e90f35233e0f482ab2621176e70c826c89af44cca3d864d280902d605a844f09ad161e43e92311acd148e2f3901688b742c434d435d8a463d8c1e18cdb02520d74417827904ee3c3a1aec5231ec60f0c66d8129119e025405c845b23d210f41ae91bd1bf20eb4983924688b7148c7b183c319b604a404a840f143a116c96a899706fa10f401b82bd0bb5116e50e83230786148c66d8f630252233c0d5858708b5176e871906a8a47148c2ed88cf0be644fa467c8cf0be64b741e991e91bde00da467c43d1da5176e2918029119e0f0c2d280b903d2148c1e985f30bb604d48224523881e02e42d283c30cf2) (q (ReplayFast.packedGroup 6 0x11e1828e7c804b1ce402384bf0049046e8c4846b0a6200fc24284811ad63d0c91393ad0082177c7fa89c50e423d1c5d787df023505762ef84b908063d9c390415793e637da08dc403085904661828ebe822711dc088c40709ca4024847410f82fe3bca082c4bb2b2503fe19384f5223d034e19987dc814f138c2708f4f13ea3d2a051c4bf1b5901f625d8510807f01f46fb810f1ad6044c79a81051e96028c77981f50ba6336c07c80a71e5e00fc16982ed1ac60d1c7a040a780ca07d42e984e1214218843b88723044e0d043ca403f80fa37dc0878d6b00ca044c79a81051e96028c77981f50ba6138401f86b70d7203e407088db1d7e3d0404683dd2a4901f60828f4b01463bcc0fa85d309c2336c07c80a70a22200c3b8822101a6391c0518ef300fa037c0dc81bd1439029e25f80a71e85034e0828f4b01463bcc2e984e119b603e402181c105b23d0c053939b0149029e03e80e3096e12ec71e8f46814704147a5803f01c6037c0708939023237dc79a80a31c8e034c3ad80a705a60b5c08d8f2f1d7e07ec13182c9037e04848a440a781a61cbc06f80e101c624e46fb81151ad600ec03e80f9236a0f5c0538f431e8e12dc71e40d381be038407189391bee04546b58cdb1175028e06f80e101c624e46fb81151ad600ec08c807d020a3d2c01f86b919b6036c0958a311d7e07ec05180d304b21f3c1ff80ff286a09ec30682d31e8612fc8da9511085d03fe06f80e101c624e46fb808b022a35ac01d81191e6a04147a584e119b6280cb3940d381be038407189391bee022c08a8d6b0076046479a81051e96138466d80f91ac63c4c83d967305b61c8418a830f0e5a3d3c79783d7014e20b47a340a382323cd406f80e101c624e46fb81151ad6336c02d805d1ac63c4c7a1907b05b643548da407d820a00fc35c856d00fa028c75f858b0dca1ba42cb80d31bee06f40df8ef31c8e045408c8f3501fe016c02e8d631e260c2c7a182db097e2bba07fc03f0ada01f40518ebf01a637dc0df8e47025604146c8915081a7041401f856d0146364475f807d0372044477981bb1c8e04acaf540a380fa06e40828f4b09c200fc06f8133035e3d041d682011e5e028c6fb810f022604446b58f351de642842e983dd0ee23ec2051c03f00fa06e47a0813301be06bc1d68f2f020a3d2c10084e101f2028c79a8119022e3bcc6b580650b625932051c03f00fa06e409980df035e0eb4797808f1e8243fc0828f4b040203e419882d7014635ac08a8ef30ba60a9c1ee8226814704147a584e1007e1adc35c8cdb01f201d4032803b2ce646343be8d631e8e12fc8f08f4280fb04147a5825302ae3bcc08a815d1bee04147a580a301a601f45e08f4501fe3d1a051c0f919b604147a584e102ba37dc0ab8ef3022a35ac08c8f350b5e00ec41488270e461cb483d833d0145055e0828f4b09c203e40ab42d9897e4e6c8ba42a7820a3d2c0fa85d309c23082144c06b1e8905760828f4b09c203e40888ef302af174c0fa85af0f9a1dd4110411b807e1adc35c80e105a60b5c08d4105807e04147a181571ad6177c38f87250e521f9c3a587db0ee2201439c8f450aaa3d2473e83051e823afcac881fd0266391c0ae8ef3044b28c42b685851ade3d1a0aec5d5255246840dc929d1e8d055e0828f4319b603e408b810f022a055c79a8df71de63d142aa8f491cfa17540f88b7b0d3a391c7a7804f02ba1cbc398909d10261dc418285691b523afc29881b9258d05768ba91b5037206f416982d71d7e3cbc1d58d8e82af04147a1810f1bee011c25f87390fd21fd43968688820b041427184df15ca3d3a08dc8db1e5d041601f86b70d72336c07180e101b63d040828df702363bcc08a89491ad63cd4189815703f207f475f8e7d0aaa3d14847871f0fce2ac4a6f83ff1e8e496c8f084b70c3d055e6b5803b1e6a022c66d80f921de50cc3068d6282373d0410881571ad6045c1fa8f4902ae35ac08b8f3507ba0c4c0f981051bee336c2ea808b05b2278408d89cc82af07cc0828df7011600fc66d80f900ca00ec7a485d501aa566c38f87250e961fcc3b890ff079a3c6c954815d1d7e06e473e83ad237d041666d80f9021e044c0888d6b1e6a3bcc1ee81f31e92400c06a800301b103562ea91032b3500fe66d80f91e9208946b582a71bee044c0888f351de6175401f959b1e821c941ee81f32a4100fe06a8f43054e37dc0888ef3044a35ac0ab80db000a00f401f8e471e2604147a784cd1e8a056473e85510511133606a8f43054e37dc0888ef3022608946b5815719b603e42aa84ef1cfa50d40f890ea820b0a9c6fb811316bd036603281f31e0a041206acf49044a35ac1538df702223bcc2ea81131e6a13342ef87250e521dc440291a11e8e036406a8a131f610a9e4a78f43054e036c071815701c21ccc77989491e6a08946b58cdb211e357438f82d305b60b5c3ed8f131e5e1a748f58f4f0ca2198c84f8f46929f0a9c06d80e302ae03843998ef312923cd41128d6b19b6357416d8f1310ff18347a6484d89ba3d1a153c0db01c6055c07087331de6252479a8c9b096e055c25d8f47054e35da399c2251ad600ec7a4815719b61754acd87210e4a1ca43968771100a3c6c75f87331e8621fc25b84bb109921fe66d80f901be074405285111c8e137460f4733844a35ac7a4803b19b6) (ReplayFast.packedGroup 6 0x157208dc4b7098e2134288410f800206e42e6811b1e86043c6b5818f1de6053c01dc0fb211e00ec3928f4b0ee22a320c7c2390001055e6b5814f88fe3d22087c10f0002046c7a18157007e3d240dc85cd042217740a78f4508e6137c0ac81751cf905660f88da900fa1daa0a7c4830aaa053a0abc0fd04723bca08dc11b01f603f40878d6a823706e408d8e7d234a0b6208dc1b902361cc48ba411b837200042e690190ee20c146d48ebf039a3bca08cd08f01f6468a088c76b066a089a06ac1272bd5011e18680f680033d2400085d51de605cc73e8f490002175477980d51e9604647a1811b08d6063c7a28047090e35ac0ac8efb0ada40641828ebf0b0a3d1c2f48111096e055a023cf49031e046c00085d5220e3bca012c4fb01ed000608c8f430236011c0b98e7d0002137c1294001808e04647a1805d004a063c7a2800103ee3afc0e692c683a712ec6fb418f82323d0c0e1811a80033d2408d846b000201f438f818f1f1235aa0c7c17f008f04647a1811b008e04ae2438f4c81b3367479a407d8fce1d2c22b80152165011e779810b01aa3d2c08c8f431e92046c2358d6b008e03646fb908f0076063c394820d100a141c7a384dd00f90366085803f138a12dc2638f470122137428888010e4601fca9c8f1321523cd406c8f40808f35ac77980d51e9604647a18f49023611ac0dc803b1bee074c75f81ef22d61dbc84e812b008d00ee085803b211e1c84392872d0ee2029492c8f1b096e23da095c1b91ad603547a58f4903a63afc0f7916b0ee2155477d8f4481ab04647a18f49023603540dc812b1cfa05d46b58263037a3bca131c12b04c506f6a6d87711df6094a095cf4902323d0c08d812b037a35aa095c1550b5204647a1812b023503567a485a902323d0c08d80d51de605cc73e81bd025635aa0dec46b037a094e7a281c389023d320dec10703fe0004275902e81ab04647a1811b01aa08442d4818f0257120c2ae40d583ea042c2708f490b9e04647a1811b08d600fc0ba8d6b00ca06f428884b7239e37dc045803b211e035438f83db025602a20dec1f50216200440182850e461dc4847807f2a723ec46fb83351e2642a479a41199e92046c23581191e96173c27081c31de606f473e81751ad6177c6bc8729037220140a38878837b13842e787a5021620ac3e688030eea14440de8da8838704647a584e11e92173c0b98e7d038607fc75f8a310ada16bc0bf88291ad6089639185de838705cc73e811b060a068480c8f450e4a177c1538d6a8233070c779817f023610940e18ef304a639f46b585df0e3e1d2c3ed82250231070e212811b038639f4129c1752b45070e7a485d50216046c2358253028e070c75f812904164a743ae81b08387046c0e18d6b03423d14153c4851e99094e0f88f49037245ac3b6872d22ea37dc0e991971d7d070e0aa821100eb01d40c741bd8372051a0d0c7270e71051e01f84b7097e27146fb412b861a0ce41a98f348237009408d8f49257604e4012811b1e9238bc72c835720c24fca08dc12b0d923d2408d8f43007e1b5c37f8479062635ac2ef871f0e4a1f9c3a588150e7215ac7a285d50aaa3bcc73e8207060a09240e68ebe82571b2401f812b025b0c046b5412b9e963d242e78f491e96046c7a1804108fa04ac779856b02e6203c73e87b50e96094a095c5d124ba566a08dc12d02563d140128f49028e35ac23b81a1096e3bec80c81c31de6046c3f88729211e57bc6fb411b825a04ac7a2805d004a537c7a384c5135e17dc08d81bc84c705cc73e41c389be11dc77b880121461c8c6828456834304ac7a28477004a00fca5184131e8e044ca6f8df70fda27cc8e781d30ee23bcc0dc8ebf03de45aa0a3c05d007e021a096c12b025a049c6ec93e482570174012841108a612dc0e18ebf028e579c018811d0256049c73e81a10be24bba0d0c1f708221c2c2349415228a365c7a380f509b63d2c18285710e9a1d643fa81a1093a0e841688906828f009402e841108a61694ae88147004a0174208845303863afc01b899706ba21fc56d84ef1e9e2d7c56d8f131e9200fc1a880f101ea0c8c16191ab1e5e3d049de83a30f924aeca24826f1645070e7a4802500ba10442298677012a04a44cb8955007e009402e841108a619dc04a8129132e046c0a780370b4a074c1ae84d50aa64ef494187cf05421f220a7d493031d046e09481cd12a9009609c85311e9200941538e7d061e0c546b581070236053c0c78bf7159608442b4880f102a1d2c3928305211e54e496681c28237046c7a282630822150c2a083151ad6041c7a48025054e39f418785d50b9e3bcc7a5941506663afc18290190e4a423ca9c8df71e26024c8d490f28667017404a81cd025225e46c74263862a35ac7a48025054e39f418785311e86489c2ef871f0e960ccc2ea8262866754742ef4315804a0c4e01f8300861f00fc23c847f1e8635ac02e8086854f3d24153847f05b305d46b542a79e92046c7a285310aaa3d2c2e7856902e6203c5c48ef282373d24153811b0baa05cc77942a78a3e41a20accefb02b24064131cef304a70c145188ebe82373d2423985310ad205d440a8efb1ad5009628f904f1e9a046c7a2918908d63d24298803f138a37dc0128f43086e121c6b58efb0226406440a8f470ad217542e78ef31e96496c0decebf02e6)))) (q (q (ReplayFast.packedGroup 6 0x28e0008e4700ff070401d405f9ad603ec021cf491e8e00047238d6b007a019423f85cf00f61c7c392881500a6010c9268f4280a720943f384e10b9e3d1c27884f51e8a3d3cb16861d156215ac34386cd0b5a102444b931e80873d242e78d6b08fe13840008e47007a01ec39488050a2212dc71e856d1ad63d2423f80011c8e00f403d871f104a173c27085ac807701fc051805f025635ac01d8f35008650d46ac82d302a9010e03f860d014500ee0958157025635ac03f80a300be0004723805302423afc04a811f1cfa002c08e8101008600fc08c908f096e12ec3918f47082626bc92d82571e963cbc270803b1de603fc7a78f4104024652095c07f014600fc89b8f4c81473d34051807f007e3ff2051c12b1ad6055c438405380fe000472380430146104c0a380531ad604648478871096e1c8483c81450a62054c095805f08a6183424641538002391c021807f0146051c0298d6b10e20b4c08c84b7264604ac02f860902a63cd40aac2d721ba3cba0a9c671007e5252095c2d3013600fc0aa926f0541014e03f803f2c56014a092c4131ae63fd2029c07f1e92028c0a380011c8e010c0a984b700a605143a087490eae205c0928f4b0b9e15a2092c4130002391c92d952d1d7e15b40928e3a80a7028c03f841302a612dc02985310256114a0a9c07f014604040008e47008602943978745028a14c4095815281473d2403f80011c8e010c01f8f470976028c6b581cd08d6524a0e6c07f0002391c0218f491e8e12ec0518d6b007e3c64b158f44814711fc08c407f9e8601fc7a180011c8e3d2400ad1750e5e1d14080853522aa005405141bd8aaa062a0aacd6b1e263cd46b193cc80f300fc00081551e92131c8e781b9250e19e403c81df0b3240e4779827f0ade3d2c0de85f329a635ac86f8f2480f300fc000815500b2131c2098099239e4a1c0e681d104fe3fd42b785f31282449c03c41d18cf2000429393cf0b1647a44cb81cf1e4a06420e6c4c70826496c794952c82e716d4a96403b8002391c0e085d30075055626391cf123a486a0a9d21b1bee040408984131e8a137c0008e4700a6114c25b8f4902a605e477981d1218e3bda0a9cf45000200fc73e855d031613f4186832903fa3d020a3c46b007e524c0ab412d81160004723803f023e07fc84181e3061a1d34149872d03a23bca092c1f91e81043e1938f3501b23d02084c2110002062a06cc109222d035608f92ac814f538c602915480eb12dc25d845300b237da02ec5df06fe4682000c001021e01747a180751cfa049c0a3929902ea35ac05380d480eb03646b5807502523afc02e8f4322de177a06cc00102fe52ba03fc4791e9101d602e8f431e9200fc03a846b08fa04b203ac15500ba043c000807f00ea35ac027929902a501fe03f8ebf1e9200042e683050eaa406440b87250ad214c406c817f1ad50366087908f01ab57ac6fb407f80ba3d0c03f8f4b01aa05fc6b584e10399035603f85dd000101fe04a806700fe3d1402e8f43021e00fc27b820b253a28e407b8f470ada0c3404880d51de607c426e810b25c1035602e8f43000217340bf90d91ad50106020959a80ff000403f805d253101fe087807f1bee036406a8e7c81b3055403f8df708aa01747a180010aba16d42dd820503423afa03fcf4900ba3d0c237810f0002173426f814702023acc288405d821e000401f805d099616742c98df701b23d140e9807f1e8e40e42b78f4b0bba460c7a78101146205cc75f893f1cfa275c0928687026d074e06c81139e8a04162398f4881b301742a1810f03b6579a03fc10f007e01742658df700021734272840700fe35ac0ba8e7d02fe3bcc22b81f101fa1fb426990190ee257b494b83cd1e8101fe087803f00ba132c6fb81131e91017602e8f451e92043c01f84df08e601fc40087fd0e4604147a380d91bee423c6b5817502fe39f477981f100f9036626389c480ff01747a2807f03a63d2423984df0002173406c8d6b020e08e42888df7096e423ca518725091a205430680610ad5036602e8f451e9211cc26f80010b9a05d40bf8e7d1dba3bcc57581f102160c3403e876b252e0ce406c41d39e9211cc26f810f007e104c7a381051002098c6b5949302fe10d477991cf03a63bda131c0010b9a041c11c81d30a2104167a484732ba501fe7a28f4908e6137c08780010b9a00fc03f841300de3d1c8e78df70202041203fc5410a623d147a4847309be00042e68569101e204c3f3880129be3d1c2ab85b509e653e472484b71bee0404288405d80fe01746b5407f80fe37dc0ed810f0002029c25b84bb1e8e02642788ff51e9a46acaf38ead1f75029e7a4847f211e1ca440287250ee21c8439680fb021e00042e6851109c2138c26e8f4b1e9e3d1c94e809914d23afc79a8f1b014e3bca03fcf49021e00fc9bf89c5098e12dc7a384dd00ba35ac083847f047220043ff87230fea54e403d807f1e26002485482ed093650d4277829a80bb017401f8483010d076e01f811d024e04a473e8ebf03ee076c6fb81c321661d544028239292635aa11cc10f007e27147a480010b9a041c23f811a83b7049c73e81291d7e07dc08e8f4900021734859909d20321dbc3928f1b1de605fc6b5847f211d073608780010b9a051c2ef837f10f1043e000810f1bee076c2cf834c831f11f47a4414f82ea) (ReplayFast.packedGroup 6 0x1747c740138016174c08580171e8e139c0008e4708d6004c7a1804b080612e428888010fc253547a4401384a611ac0518df70016174c08581f5002e3d1c01f840700823d0c7a48ab10fda428c3b88801002645aa020c0171e8e101c00585d30216139c25c85111002428c558403b9e9e0c847a0400b9e96005c7a3800b09ca3d142aa810880173d2c10880430002391c7a5800b1e9e00fc7a0810b008e010487f88b904163afc0dd820d1cfa3d2410885d502b200ea023cf4b00d63d1403385bc80833d2c0058f4f09f63d040f98f49002e3d1c04880011c8e00fc3f9876b014637dc049804103763afc10580f7064e3cd41ee85d5044d01060f980171e8e02443f9876b22d5002e00580a31bed002e7a582110086002c7a18f4106423d247a58211000206f47a2806b03e6005c7a38091007e042c2ea953b22ae2014009c1b90236473a005cf41064207cc7a480171e8e02440008e470a6a01046b5801300ce002c73e80531bee011c25c80171e8e100c0008e47009610b43ee87e30fb61d1c24c81450ada06e40dd92fb1d7d014e25e8de88027005c7a380911e923d040f98321008235ac0008e470026011c6fb80fd097a565c39b404788d63752009cf491e82042c00b8f47012207cc19080411ad6100c0008e470a6a012c852873723b21d143f090a70ed610b425b84bd1bee01346cc948903720b4c06c91551e6a004c93a8fb71e5d0106032847d020641c402040439e920004239803b837a3d1200bc001007637dc021804d008e005c7a184c70906049200bc05f0372010c00b8ebf00a63d2c0fd80011c8e04847a491550e821d2ca728e7d1ae201fa02fc03b1bee010c02680531e96005c75f8f490002391c01f80bd098e3d0c23c85cf0a6a15a40008e470242204440790790e964554a7281bb016d011e01d8df7008601347a480011c8e00fc7a2805f017a12dc26380471e85017e0298f4b1e923d140008e47002e3afc090803b1bee06e405380791e85010e0298f4b0922010a029c0011c8e00ec6fb8f4900a612dc2638f4300be35ac2ef87210fbe535c08e8f4480bf014c01d8df7098e3d0c25b8f490002391c02f80471e8902de73e807f82f23bca02fc053007637dc02f80b708323d34242885d1ada332202fc001007637dc02984c71e8600fc72380171d7e048425b805f017606e403f8ef31e9245543a387250bbe35ac02584790a6a1d243f2842d080a1d043ab85a9092234c47f5819f02f207dc73e405f8002391c7a48535009611e40268d6b0bbe1c843ef843280a713cc0008e47002e3afc090803b1bee3d2401f80531e86017c06080bf291206e40118d6b22aa35542568741019215b48bc405f8002391c0298f4309e6005c75f803b1bee3d2401f82d300be008c0268057095a10ac6b58f130ada194423e90bf1de613f418682bb1e5e093c15a82250f25017e0298f4309e6000472380171d7e048401d8df71e9200fc05e81b922aa1d043ab807f1de6077c02f84b10ada067c06481f70e8639f4054c1791ad501fe0008e471e92005c75f812103de35c202fc65103723afc000803f0e7e13f415d8f2f231e3d02029c03b00f237da023c0d329ad005e01d8df7007e011c7a585850416005c0dc929d0366007c019813301763c446ca40179e9200ec6fb80471e9613cc2c28e491e8611e40008e470a6a012c105803f013203dc0298e7d023e45543a087490f1e1f9c3f294e11e8a3fd4b1384b7085a005c02f8835039e3bcc2ea8f0c80bf194418683a1058a0adc7974053808e3d2c01d8df7000253640e78191007637dc0238f4b29b2073c77981d70b0a06dc2798e491e8602647a4804d00a612dc02f8bd91b29017e23c80011c8e14d402583ff083210b47a287e110023bda029c03b1bee3d240238f4b29b2073c77985d50b0a13cc7248f4308f20004723853529f2379c1ff80cb1e89011e01d8df71e9212440008e470b9e010c06380d5039e3bcc0fa805f021608843b7876b213a204ca728e7d041204bc0238f43098e051c03f84f10512014a03fc099007e03dc03f84ae808f042c2e781f504421dbc40987450ed6026424880011c8e00fc23c915500160034029804701510356063803b1bee1244021804d1e92173c2d480011c8e366426384c91e864af429a8ad30bba481c0bc8abb14ee39f41a080fb1e6a3d3442e8f44818f00ec6fb849100863d242e784e10002391c0dc8d99096e131c7a1804b0a6a11e4063851110021f8421940c79e9200ec6fb81b90922010c6cc84c71e8611e40008e47009612dc38985cf09c2064c06380c5021604347798f3502f20ba48548e7d1e5e3c4c1278fdd110226ca021cd6b020e010a03fc651061a0134a44803705a60aec12589411e5e0ad4a06810e80bf17440008e4707fe104c20c8f431e8a14d423780ca80770004723803b00fe3bca01dc0011c8e017c75f81bf0075017e24880d500be3d2c2c2812d040e00ec0dc8fd929b2156a096c49101aa017c7a5812b800204762aa818c81ab035407f8f4309e2026c0008e47007e00ec25f81bf1d7e05e41498e7d023a3d2c6f3962704e60bea08ec10109c204b208cc119253a1ed40d841198e160264018801f026a04cc2ac8dcd2c4d03fe01f962a81f7539480d94e281ab3d147a480011c8e00ec0dc81bf1d7e05e473e8e4b1e96173c26f81ff01a9)) (q (ReplayFast.packedGroup 6 0x2d1c33e882116d21aa43558d490dea302c6848e2f0b5206ec2ba406599160cfc1cd8c0b0d821c543c4838d04fa512c5a6405f969a40b4605405d8cfe0d0431c4053867e0cf457e404b98b636ba01fcf5f1b4a018401f8b49234e14245ae403f807e011e0098426807f011c009805d210a017c29385c100a60d3c01f804b2615014e6b38db900a5017e33e88be80bb011c02e867d00be464c1a7405f80ba19f40098d670de219f48428f5f1b4a018487a8245008e004c36f86e10dc61bec30c8613099e410c0d684490d6e098414b92d90dba39ec3ec805f04220f944ed405f9c3650f409c867f1cf10176842801300ba359c0299503212e0cb434d84fb260501768428047069e440402140539f1a368c1518f2a80971bec1968be4808f3d7c6d28061008e4214009947b013e3c5cab78679084a11242228439127a179435b85f1048a0c94025809b00a60c0c7de8f0b00ba577c01f867d232650241cf403fabbe21f42c38327007d01765b08b491d3219fc3fc865480a7026c15582e91ace2d845a493e710921fec26084911d3214248db8b5c809719e4a3d809f2ade17c419280610bca421402083091e420aac191804b16a21afc5b090170489012eaef804b0cfa1bc437d90c9073e01cc583404babbe161c01fc3ef1851004e7af80131b4a018401f8047812e024c02386790a99011e0498097252a066c49b403f80263694842803f008e120c0c2808502fa060c2ae8d810c2655bc36f86e50dce52240f58d81224e3d445e6855b127a3c1c35c8ff316f2099a023c0131ebe011c30c91690dbe185435b803f210a05f40c281831cce49fa023c0130c3245a437386df0c2a1ad401f908502fa0614ad383fb0087316c8c9403f8026020c01f86190c26120c88a8996807f020c0098da500c242147af8679291200fc30a88ff0d6a17d40b195a7095e2ebc92f8f26807f3d7c00980430cf21b9c0419085087239041fc803e8087004c6d286792912020c03090851ebe4a6c02184830872181c023863f22120cb470b8527096613b402540478026020c02184830cf24a6c8428d5f1b4a52240428f5f008e014c981828d1799014e33c80610532540c07a84ed08ba012e0d68f1d1eee380c25d925e808f2c0414b40438c2a45a42fb838f052d010604f9158807702641cf8a2f1f42294453584931451004e06b870300a200ec3078013012e0f4c38d809f1bfe039c7bc40138076183c30484390906021400980d71ebe24f48f48257008219a48c9834f007e4c0c1978bcc80830104009803b127a096412b80d70cfa11147af843925b2110c8f4860909061c0c02186fb1ea21aec8d387c70de616a40238ba71fde2d22023c5091305010e83391a720fd010606b803b088610e400991e9127a09642418f5f00823bd47a8856e8083502401fc34f145e0e7c0d68f7a8077004c06b870300a200ec4cb8afb0c221b7c13d848923521bca01dc05101ae00b404b871b013e19e44ba8dff2a1e26a435b90611d3e2352009c013090618248934017805600c46be401381ae004c1c89077007628bc0428163006600c40158cf50a563d7c29991a723aa1564a7a90230b962f341868fa31f323e8426e84b9002e05fc12482871cb614d467c40179d1e005c0c5403b8056004c48991d4802f04a47818ee5021652ca009c0330056035c028801302de26541ca401382c6004c23181850a5600ac7af85590b960e7c8ea86fb077e27e41fd40138062058c430400b9f5e2652000c00b002600040e18f4280033d24005846b0002391c01f8d6b007a005c7a3853502b9002e01f8d6b00763d0c0c7803b1e86005c7a384b9000200ec7238f431e9214d401f818d02c657dc00b8f47008e3d2c27384031ad600f40058ef3085a1f743f287db0e5212646a0908f0ada3afc4448df68077010c02080171e8e004c7a684ef1e9e13a4208803f1ad63d2423f80471e96173c668803b20a201d2023c03f0256004a021c03f1ad6041c00b8f4700263d342778f4f09d20004723803d096e3d2423f807b0e52201428885cf023a3d2a020c0131e9a13bc87a403f802603fc00982a70002391c7a180171e8e12e47a4853508f200fc8898ccc807f000490440138226002c7798013007e041c054403f802e3d1c7a294df0fe21ca40058ef3002600047239425015100ee0058ef3002e3d1c0008e47007a041c02e807b1e861ca44028511096e12ec7b98df680273d1400b8f471cfa004c08294de8027000472387ed203256447a0400b814637dc009800b00ca3e3a005c00b0ba6042c00b8f4709ce07d404880011c8e00ec8529157037206ec75f805300823d0c08580171e8e002c27381f5012200047238411007e3d8473e403f807e028c6fb80411e86016405d92fb145646fa01dc0a31bee01047a180590026024c00585a9000200fc18680431cfa011c029804b0075014e7a28105002e574c7a3404b8822451427784f90c6e03dc2a986bb02e205b41aa898504b20dba023c0a31bee01047a180590126002c2e9810b03ea16a400b80011c8e00fc3b78221044e06e40dd83390176132c75f8f3505d20bdc09792fb059e3b142c44043861a002c2e9810b03ea00fc0218f35008e42743b79080808f00041788e4680870004723811f0016174c08581f50672089c3b7909d03b9010600980a31bee002c2e980171e8e) (q (ReplayFast.packedGroup 6 0x1ac60e839d03762db419e8c1900d6307482c8db517a106ee035956d18390686035839d183903260d0806b183a06ec0648bea83432c1460c806b183a06ec5f581a10a3a2db482c8bd1236620dc4298cb0837706845b68b050a3a06ec60c85e71582214c41b9099031a2f420ddcb6d03422c140358c1d0c8e0f6c1a7833d1a663fba0d0c06b177a30720c6c06b215e3072077c6cd10ca21ac3cc871900ff3f340778a0e80d7063403586712afe0aac5b686bd2ae2495c32b806b0d92034c165877700be4aec960406b96da14740d0826d00360abc35e895d1ca601ac353807f17d50686acf8b6d0be21b2435e81a10e2a4f8c04e885117d6283c9b3867d0d424aea0d0c6bd152e147400d88590dba219c3e181a10332304c35e82af1ca61a9c8fe908909221b8473041a1855e26320cfc68d1a95066e4af85f10cf21b24368942f033601848f4819f08ce557c95d419f887222da0cdd2fd0aed06461e086fb04760fec1038696810b0a74042418faae20636a5e8c18830b0d045e8851d240619f434f8853106e46ccab68c18830746cc60c417f86ca4f242f0924882bb17cc338802308a24b6c745838524d6401407a84ac82b31b044754157ab82102a0a3d22d2b61020e20e8b2480e73a4c4b4401b80e6006c1568c988037020c00d8bde8107020c64c82ad00e5020e0418c75028e055c0ac815d02df09a4030415da4862f7a0acc1b900e626e44dd92fd06ba2d1c64a8b830d860cfc6a487171c0a07cc19086851f15055e09c8bdf0d8201cc55a814102ae017a041cbdf0d8201cc04181470272055e1c5806104d2421a0a9d3551ca5020e5ef805f02a60e5c0418141156a08dc5744083872e01cc72d8169031a062c70f8083090e121411782371caa395c00b81af034238b20a9c139028f13fc5ef407382ba051c0398c9928924d945ef401b80362c82039d56d192a054c5c18b21067a051c0ae805f0d7e489463a817f1fde01cc64b4153aada055c33c8b21068232540a3815d00be31fc0a981590a0a32141ae8ab517be05040bf8e450306325a0acc147164232541a081530cf205644de860d0c0a05fc64b8fe700020a0c616839123d231fc0b789010a0a446c64284a5233d05be7ff82e718ce1c2c8be415996420d0464a81470db2054e1cd8bdf185a50a499a414797be051c590826f17060d740ac414797be09a455a816f1932057463f81472a16489463a8b2104de2e0c0c2842502a627dc1cd81691cb90616a858c95070a05fc64b414798fe19dc0a341838be635d20bfc15d00be1afc590834102e319fc42a416f82ba017ca24899317bd05b69af886482bb31fc1f3814682b332142828c7e82af489463a41558a3e00cc45581630d763a8ca7a4153985a017c0a386f706ba258455a8c4d1921006e61689bd0d9228940aa8865192a1ea440385f1273e2e0c33c85ab02ae28bc0a9801b263204b484d82ff084a512436941578d92055464a8c2d144a21943d4939f170616ac2f881571b1a04b20abcc7f00be52fc55a840f028d055664c8c2d0c3640c46c680d482a709a499a8bde828f141464241458cfe2f0a099ce5918d104be1df80dc825b4794030412b8df63cc2094c59d0e0d04861088a08805b00b400e897504f5047e0a091f2823b5184309411b9dca4944781411386ca3232087d26117ad043637483af07660db4aac410992c624644e041078bea185a082c19907c101be037895681ff0d7433b8e130df2176a06cc24704660f4437780f681ab1b24135806081a74a2c03040cb813e267489f8c55251e0dba063c283000102fe2d283c30172233c41740858d8627c4311405f9816021402f8cb70dee1bc433e8b4d016f0d04a11405f817e315c065945900be2eac06383bf010a02dc1ce8001052e3f3c89e912f09ad032e04280c701931bfc90f40c798ae2d3465b8341018e302c02f8bab0cf20214832835904d20f7ca8587d31a1e51643db8bac818f017c5d58679169a02141e38c8b0dee48346888c0b0d821c5442c883b206a46cc99a8d0f04d2542a060c2791cd902fe0428399146a017c4898baa816f315ca2c90c5010a0e7400040a78cea3fb2051c5eb116d021668980a300cb344c35e805f17560194688808519160eec924923703260aac729887b0d4e1aa441089b70cfa2da437a888b1a11021660580851a26017c5d58a351ca6246436182691a1e19e4030918b13d217c4350909b089e354c50c81691ef902160328d111a261af402f8bab0cfa302c729885f12321a9c4208269136e1954155809f16d23424ad58493066244bc67940659a2602143468064810b344c0428c8b1816029c054c92100c1029e52a849129a60aac2f9805f175628d41ae8ffb1a964b745698d09132a066435d91ed0a2638da042c05f1ce62eaa03fd1930cfa26da032d4bd1a1d017e03f805f196e021492780651915028e6f68c56810b34440428d130d7a1b743d8805f196e394c35386ab2326302c33e8371136e0b54ad5408580be32dc82c807e80bf017c03fcc57169a302c03cc6c106c5017e5a6805f1a220cfc60580758d8209bc7f7807381de3f7a032cc0b123209bc5a6405f80be0192035c33f055e1af4ad588750dba3f7c7298b470d021a0c85688390f421a9c3558d490cb60b841d4804528b5019632882d31ed22b4c19f80651a261af4ad5887b1ca6) (ReplayFast.packedGroup 6 0x8ee5b48169055a179435b8e6728121b8413e8bfb00c209140d6885f0e2a1b7441f87d10f62189c31286a90d5629b43f593d282b7027c1be86790d6e097202dcddf1b41001e00386050d6e087ca0480d7091d001e10f823b00a2016c4d5846b055a50bc13c805b2412011c003805b008e482413494bd05424f8a003c34f00b6014402b802104d206b45b481690312001ca049281251a50e40788c2302b61bc437086e31a51001e0b483790d720d94524849f051a001c6bf8e091d120a8c76c4007800e393c29a829a800f001c70e8e2b1a8a0a8e87e908e85373b546bd8e071d0e07e476d908e851b304448c8c8e847708ec23085292ab908eea178995006e0954a04421f887211244ca823b0c12087a11dc44908720a342fb89ad04750a362248439132a0a6c4f3423b889210e44ca82a303c60ad411d809f0cf209766d894088477112421c89950bee1aec12e823b259239a458b423b8476112421c899527aa00fc1468481179a4c0a15ac03103c6110c2248439132a097415382b5056e48dc1db86e321d90ade6af9408856b027c33c9120854f3944136423b83c60a8c2248439132a097411d41e3889210e44ca84650c9217c40f18d4e84770ab4a0484390886038c25780e1088a4b6421292810d3630a411d928d2a6e018401f86f50dbe1b8c91b85130aa2121c2d48db10e2a21ec36e81ad0fa2202c3d893d307ca08440c481390a76304485c8c8e8547112421c8995144109762248439132a110c2f989ad13ce3a2c12e94088543490c606429b8c0600fa023c649008d0a663d892d90db90a5e44691930d2a2f32012c207004901a6034951e8527147c904855b074e156205dc0bb017a027c89742898bf218c47fa8666850f142c69c4127824e203489f4285867a3d62139cd5708ea3baa133d0b90035098e041833d2075098685b801a84a7024c2268d9884a3449c0ee803684930f0c06e42478d7a12dc42c8061206a4caa11dc5c126fa398211cc269248508ce360888512321b7419882690f8651ac18142278b3e3a5a112c26902724afc030416b8dbe45040b54221a70213bc9c141ff8df6483200bc01f002d02d62d280b483fb11148b841fb8a3e10ea0fbc5f90bfd07be1de8de483831c040e041e38bfa35920efc5f123bd077633a906283b7121c7c341d39fae12ca0e8c9d51e29073e8998b628383037c4704197828214548fa91da8107020c857816e8107020c592922502dd020e587819715fe020c0dc816f11c6239c1e783c70dee48cc4b0931b16362e54ab68b370b522ccc59d86c7038209b4338825105f2145459a41c195fe1b04041816f241e00a459a92551679065e57f86c1010605bc8d38b39244a2c940e78b1b24c62bb40cb81c0839f469c59c816f010623bc0e041cb8b4646b417c860b0da9070e370851a810705bc91281cf1672070c0418b35038a07062848b32810707040b78aff07362c3c0e78b3914ea2c9410d81c3297e4bac0a087af0662020c3b381cb013601020e7c16f0b724c6a0e1c26915fe07040e19361161d070e1cd816e838343e40b7419ba3de1b8436a416f83362cfc0b78aff24862cfa0cdc19b15fe2cfc0e08b3903863f1453a41c3a65e0f9c59a41c183362bfc33b859d134a2c6c1ad8fc514ea277c59a89190896129a0cdc19b16723aa404f819b16721be4592859d167e2bb4aed82110bc5066e2e6819b167e2c941ae8aed27c6067e2ea95da83372ce459f8b2514ea086c57f932f2bb62cd47c28aec831f32ac19f8b9e83070ef41d740c9833630740c1851d031e03220cdd2250191060e0c1806b01920efc4af8c548307060cacf8c1c8307032437f86d50306300c5e880c90c8e30645828903092636dc60941838336017c35f80c917a201ac4548c13160a14540cf86470306306441d85e70cfe1b1c1af884310b6006c9f383570556218a0cfc90f0191066e06486ff00d619e41df819b2322300a0cdc63d0381060e5e8864703062c12064c0c9183255b40648c19033e06146018beb00d6307451785f100c2066c582826910d60d043c68719054a1a7c13e91670cfa14da0cfcbeb019230640358675033e006cabf82ab0386307435e86dd0e2a1f0c4328fd103362f420e1c0c90f4630620cfc0c918320fa4035418597d62c140cf81c3145e061460e41c38192306403581c3183a07363238b4e83870d840cd419f97d6032460c806b160a0d041ae8a970be24b7433d895f0d1a55fc158819f108e0fa4ab689410556124401b8c130036307489f81990e3a3e745e8805f207e066a0d0c3570d750326035895f0342070c60180c91f06307436192bb1bb903260e18c0301922fac30d86f7160a0d040e685a11065073602f8e3923cd070e0d081c18a0a2fda064c1a1284201ac1dd861b12be46ec28e81c10192250c60e41c192be01ac8dd835d077628bc60e86f701da06ee783922883430ab4a5e8c1c81931bdc746406b819217cc0d08bf700d60ab460e41a18342495c0dd8c19019201ac60e86f70daa4b447da8bd1160a0d3c8cc82831e7a11cc23c8f3923563cda0d0cb0503422fdc0358ee9183906860358c1d073a03240d090850ce206ec0e08da708b20d9c348888c838300040dd806b183a3064141905917a1068623581bb183203240358c1d20da19c46cb8fe703823ffc0d0800105062f4432989ce8383))))) (q (q (q (ReplayFast.packedGroup 6 0x94c05c83c3011a0244047893105364fac7678d2d05da077c35285231446142452b429b87861b2c17983b284cf269c860894484a71bdc129425da07a12ca129c1d90786088632c86ea843f022c047926483ef1e7490041eda6b247720eed1dd103248120e5d20512d505468d38089011a02440458db7244a293c0a88a3f23ba207441190350ed2072c4e483b918aa25ac4d19205119208dc0f68905273e24d41a583492125072e048808d1b6e48945278151147e477441187c3218225aa0a8cdb7244a293c37d808d012247dc0a892250df619644b588230f8643044e483b9232206562848a2682bb4e7c48241558c6650e20a8d22514bd04ce32c8f2c824f099c06441258266032202acad11966086c681403ba0a2147c04f803b02aa018c0928fc7032a0544005815700860154093815c832b403c30081dc82bb055c1b782a103ee1aea02ac151001600ec03186750086027c28f9173221e0f4c02a412582aa0544005803b00c6055c33a80430d1a38948e385f9128200dc89f844d024a449a0aac00b00c600ec0ab81550d1a38944a08cf482ab002c021803b00c6055c0aa899d02a219d404f851f246a4824887812706dd05562fc860119ea065440641518076002c0318021003e0dbc10f414f8076038604f83d3052e1bec3a995690d1d018e01d86750a3e018c2d088dd201e4fc42264063a0a2147c01d8063201e03842ca95010a8e3982070c03b0582147c31d86e120021512055c03b0cea1bdcabe863b013e00ec37b87910cea556c12e800b244a1e8c0218faf02ba01560aa814e8077027c28f802b244a1bdc75b8f5b0dca00ec2d1809f0dee41f490f8c2901c237ec3a79202807700ac37b803b0b923d7c6df90f9013e147c0e58f070de2015490481771df2156a02ac51f00561bdc7af8dbf013e072c37884ef27ba156c97d912d0c6900ee7af90f90a3e08842ac8177241100ae01d800b20a228bc037802a8077414404f803b27ba00ec1f5804300aa113414f406f813e1bec44685c10b9617249ee8f0713f22f34120812a80b3119c32740558a3e4e2201dc09f0a3e19e401d802107ce443a01dc02b001623f4055806f012619e404f851f089a0164904803b00a90166049844d04a6507402c8f7321e24bfa055c51f012e4a0c83e86e10a8a5074879406f8cf2010c005809f0a3e1534183900f1ffe01bc9048609073e2674ade836e80df052428f900f00de00ee28f800b0292403c1b786bb02a2053c302803a8057010c005851f0df641f433c901f01561534aab900f005605440a4836f029e296446a402b9ffe147c80792090c1226741b78dc100561ecc0c440ab813e1bec75b867901560d2c748917b241102ae04f86fb1d6e3664049800b0a3e3b0c6fd83030156403c0a78163029206220a7c03706de39aa084ca0517760eca065d0e10615010e8c4809f088a46b490492270dca032c0a780431cca04248998cf48213118408440438536119423180cb0086147c223918920a256d422291ad0dca002c04f82b30536119490492270196053c51782ad073e09145d78b49018e314a14dc51f088a482488e848a829f3fd4662814f0915032e22292272312032c12ec0350535032e222920904ba0f4c43690510195097622292990016027c15182b5012a026407395d704ba298c6ce9484856b111491391890a3e0ad414d87ee856b1114904851f08c24474222846109150a8e00582ad073d0a860b192fb006e26bc5318194853719d430082bf0519039601b89852aed015607280548017002c4ce821902d2376210cc51f088a48bc01f41c38dee1baa072c0211cfd002e072800b235a1b84968400b83861adc07286790c224b6c005955f013e193c233899501b63ebc1cb8e5e83870d9c90581c3221903961b4836701ca08640499245006d070e07380db0386027c28f81690e7625d47bc835284330da41b383650386027c33c8bd31e4239947d789a91be501be28f85a113a601ba072c36706ca070c072400b86ce0d940e1800b01cb008c00e809f0a3e553c37291d719e9002e1f5836701ca002c372821880170a6c072809f00163adc1b281c32afa308c6e89553219e2524761429b872e244c072c00b013e039414d825d0cf22a9473290e91be50a6e04f800b0b362392005c09f0a3e1b7c14d92990e0217642ab841100150a6e36f809f0536265473283f304b90a6e3708367005e086212ed47d164d070e10f836706d20a6c0e18099006e1064aaf41c3843e1adc1b3836904ba0a6c33a809f0a3e199c3368097006e070c2a1841101ba1bb42ab41c38536087c1b383690cea1adc3368097006e4ff467f846703864b44496429b82a2097610f825d0d6e4b6a146ce850cd109761e9821f06ce3f948cd423b86e2032210fc5f3133905fe0bf86f082b73ecc72641098bea4ff2023c09f0b4e239201fc00707a6039c01f92fd1bc2574201fc2ad000e572c2c8804700c209a472986c30211001e10f8007070a45a401f86fb232630a419683970725016e36e8e2f0f620d6c1bb8b2304de2e1201fc21f000e45a40b4805b02b61b7c888803f2015056e10f800722d205a402d803f0de5016e1c28d810ab6185c35c86df1ccd00fe2d4821f000e45a40ad8b69070a00fc156845508c2408c242854f00b64b6411d86170dbe19dc42f86f100c21c6433e81ad0d3d) (ReplayFast.packedGroup 6 0x1a9400682572592517c8488e4305da03c407a847105ea015e81184210c890036018804d07b628bc36686c30d4a1b440448091011e00340db801708ce408c7b68a0b0c5a18c402b8ff11431005e0db801713110036018804d07b628bc00680d1019a0234048808b011e373c767827f20463b2c766816908f204dc738404d806203b4366803102a201340468091011e1aa436186a5031a25648c9888d2ae219f42d481c30a39063601886c30d4a1b143548151009a0234048808f031a262c44685a9232615ec33e868d2252266a0c6c18d009a2dd4026819500621aa40a8808d0122023c4da89c32326223433e85a9038744a42bd419580621b0cab886a4831b0634700804c831b43043e0882100621b143548151011a02442bc898a82a336dc02640ed90ca02e64df8030809b251405c89110116023c02688650f32075c171404d809a03b41b280310d921b4436686c30d4a469c7ab80ff807e4fd2076c20f017302e4452804d011a022c4a28df10016276205cc0b910ca206c3de83c3009a00c4044808d0122099c1b28e730a7a2af44f58943057a277435291dd13b2449452c40b98062013436891a70016278c2b189d8809b25144b98031145e0234048808b011e013448885f3115a1d8c3cd87bf103a0b8c133826900c204b44ec920523ba229407f89dc809b25cc0188a2f011222b43df82672376091c4e840318062054446f803102a22514026897301da24440458ed0809b42bc026403181da02e448480ed0172233401880ed017206340e18928831b013405c803101da47241c0819507d6247a05cc0310116023c05c818d0422086c47c81c703ee1d920e3c031011a022c0e388ed240a234a0e3c04d0dfa54620c6c33f00624e64046808b0ec2071a05cc031011a022c05c81c70ece1f5c86640b9831a09bc018821b0192013437e80b9031a09a4137893b067603b40a8809101162594a85922b0d4a252c1a782830a0a240c4a6851d233207141c28f3b243637d20c6c33b0116023c16e81c91ab606320e4c79d0faa43320c6c0310676022c04782dd0f3e1d9c8f187972082013404680910422032437e838112b24774a8c8952817300c4076804d0116023c900879f0ece478c6ad91c9031900c6076803102a2224c45280b9115e1afc10f415d84de0f5205cc031009a02e445a86f70cb244acaad40b982a200c445280ed0172224a076c04d0156469c076803102a20234048808b02ba25644a288990192254c28a821b1365057602686f725a205748d380ed02a207240cac08d011648140ca8763131640d4a5f41c980be276447681c3a3c6086c3b387d7141106560468091011607720aec6c101da00c40468091116a4c2445741338afe4922076c0ed009b01340a889ef00622324099887b0ece478c1c08a5e82671b044b540b98116023c0ca9200809b00c4464815113de02340458a4f009a478c52f81c9027202e44798a3e817300c4464808d0116072c026c15113de0234048808b011e1d943af879d208248048ee8133126900c6018804d149e05444f780b9126a05740cac79720820234048821f0d4615e2026c3810099057601880b9126a054490889ee8173027c7d4804d806225ac0268a4f0d8202e449a8fe9011a02448ee8133807628fa026c031009a268c0998abd139104ce018896b0d82458c86040b9806225ac01881511ab627ba026c03112d600c452f804d126a00c41ae8194809b00c40a889ef0116023c0ae81f70f5900c60a891a7006202e4099804d0dee23bc0e18a45124a262c4ac8a1b0a0627fc32588f123fe1a920e1c0b90dee013404680910cb20be40ec86c103864c244c341d9811a02440f68952838702e437b80310cb20be40e1891f00f223b20e1c6c1011a0244984404d806202e41368221041a0244045804d07363842026c0b9009a19641de81d9038501360468091009a0e6c76f404d811a022c026839b1ba5013612980b906ca37e4018826d04420b1c0448037040a0134aa64253840a02e40d39104840b02e4099825307360234048808b1dbe38440d1820484a700c405c826d04420b1c04483651bf2199489f814d006d088629e80b8826702e41de8132841f24444d3808d011e251482681d784de237a05cd31b2406075c01880b9041e41d49f486f7011203b4ab490af04424bdcae0900c844342540ab80af0959083e37b8ff3041b198c90141d781724fa498d85850416160c9238dbd0d76197c90140b9806202e437b808d0122023c90181d71d9e3b9c7f18ff30cd619748198ec104ae22cc3678eb91d563b5c14e83dd11bd075e01880b90dee075c0ec822081731bdc048808b011e37f417a8ff32636480c2c1865d20661dca018d31b041e02e401880f30416081c10682f51a164712018c20f04a602e4046808b011e442c01894f90066127c6e791cd240500c6048808b011e37f417a906b248e160c01886bb0dee2284330920284a723bc05c808b0122094c0478dfd05820ae437b921f1851094e1078029198a0972107c3c302671bdc09940b987861bdc099829b0dee094c05680b907860b4c0468091241e19e426b88b3054255b42f98e21041e0bb41c290850c9a076c90d8fc11aae09cc760877b1d71083e26b82a10be619e4044917d051a2b546fc93e90d2a083cae042a18dee0234048808f27d62284767429b8dee)) (q (ReplayFast.packedGroup 6 0x2e65cb807d009e33a40b780a984de490a048c07d009e024467480b918fa0d6c0548ac913be336448c8269205102a67e280a88173013c6748f65013a505c62140919eca02e405f809101a24bf47e280cd019e09bc89840d180c209a4067c7ab216e23ec615409181720244062c7811ca5024605c80bf01223f148c9867d018a0fb45d98509174503165a98509168502461dc86fb018a0244066cb77150a23ec556814104d204e45d4838b00c103165a98a7916264cbc47d8f9b169502fe04e91930cfa02e405f8b1f07da2e0205fcd9b007e1e0436688650f5242dc134806101a601ac2108c0e81732ee45ac80b9232619f404e8c93288e1eb438c8cb0813b469c929809c81732d645dc833d14a2318c0458ed1048a55c41e892fd1a4233f48f880a119262b74116826c812336cc1f6407d809e2fd460b8f6500fa3004284868b217901f603e8c171606024454a80b9182e2d9c9d08c088173305c581807d17d21a2c366886f0fb2048403e87bb030902465f48341010e061434586f90d9a21bc3ec83e504224042043c21b254d01f660b8f651c02505c5e740699eca1c52027c2ad0dee4b440418069009e1bdc621807d243e339203ecbf506b20d0444d805d23fe31f46738b970052499c7174069a44a328a033ccf717aa2e32027c63d07ce0fac01ccccf0a12338a00fc141265e0ddc3458efc802b018496a814b0259002610d92e4800b375470a801501be03e408b81151ef6013c040803902ea007c0018f031d1e07c40338fa30baa385400281b9023628e408c856d1f42137425d80090eda1cdc19c929680131fd439684990012457a002c1f122fe36a400290ca80730054040804f022a3c0c08b8dd51c2a396c01c825f23961cbc84e806905e23a3a034ce151cb6472c39887711f4645ac0fa85551f49013e7cf801509be045478181171ef603e46ea80811f4617542398083009e05d47478aeb03e201f4088404f9e0617547bd8e151cb600e412f91cb0e621dc41a0822280733dec70a801f85a60b6c11f90dd1e4d00560439493009e3e6472d80151f4a007c7cf8fa3080214d423780fb1b0a3a3c0bc8f02803f00547d28087009e007ca498dd500d206e401c40699f32396c7d185351c2a01a40bc8e8f29ca1d343fa907925463b9410181b1023215b47d084bd0806139c24c40699cb63e8c70a8f0303ea1744506850c80730054043804f223600e4011801d1baa01a423480e91f463c9c70a861b000209347bd8fa501223c0c0c581f50ba2059c8bf895128e102464e38179064e190200acdd52926021c00f8023009e005472d8f991c2a06e412f81bf040e3b947d181af03624a742b68ac31f4212f40488f9f08de17a2048c2070db605e4a0a91b701d24cf4ac293f2802b021ca49911b004600547cf8b41282901a60dc8087292600846ea80691f3e0056a498f99010e013c72d8dd51c2a11b400a8fa280d3000c26d80f51f32385427884f909ee3e847d38fa5141a100c08091750e561f143ed849b0ca237ac16883a11f220804706806906f25424000408faade3dc4327408da382193a045cc6316b247fc5dc408981924fec11d406d9eba2c22035d1c100c101960d981b1003e042202bc425280501361e086fb00da0b0437985b3015a0ecc105909480630d5c0c1401792424792008c139017d003e19e8bc4800700c4026800301721f4443286cd0da21b0c352800f05a6004480e801707ca17540354017806202e443286cd0d861a94001800f0022407436886ab0116023c1ea826904de40a447c856311d90046026833f001f00440018671006202e4432800f0d9a1b0c35285f90112436c15882bf002e19243fb92fd023a32d4297919c802f00c405c8865001e1b3436186a5002e1b44001800b203a27ec2b18a06802f000c01880b910ca1b3436186a50d1a43d4018800f0172219436885670aca1b240058064802300c405c88650d9a1b0c35280030d1a407435089291faa2452007c0b910ca00c451288d9009a00c405c8865266e1a9400780030116023c1f48341144a1b3449d890d0d560572007c0b910ca00c400780b910ca00c451280b910ca000c018808d011e24ec82682690d9a1b4436186a5203a26442b380d312f5003e512896e801b0c441348c4906e1000e0768031009a0f6c51786bd0122023c36686d10d4e1b0c35291a716d2000c1b2803f1eae47f49804003806201341ed8a2f0d9a1b0c35280c50022034406680cf011a023c00680031256015c00780f1002e3b1c766838908be134c7384017806201341ed8017145d03c6048808f2046170c7b6400f806201341ed8a2f0d9a1b0c1bc8091011e003c0db801720463a0c3a88f32801f00c402683db145e0de400780cf011a0244045808f1b9e3b3c75e827f20460a2c7658ecd1d621e1a02bc031009a0f6c51786cd0d861a940468091011e03c407a8699052211c402b8ece800700c402683db145e4b24001813701e211c209bc1b72592433c1ca4003a5920034018804d07b628bc36686c30d4a0de409b82cd1b86000c81191cd0c89000e169800f0006033c046809105ea3ae476082e905163b5c3bf829d2a8d04de018804d07b628bc36686c30d4a0de406280d1019a033c046809101ea0c8c34c86f500ae3ae476b8ec10ea20a7473a8ff70aaa3baa006c031009a0f6c51786cd0d86) (q (ReplayFast.packedGroup 6 0x5445ff867d1f9229541c086f903a505463608505180d052e2f991c1026f09a403f412397ae0a0c58440cb8cf2076c6ea9138817b37ec7218021017a032a090c6bd10b2219c0038e290d99046e9cf92392199046605c85f106ca38c405489e6810b021407f8cbd022f0d84003410b84d2077a042c085197a03fe07f8109a34e017a042cc3517ce0d64084810b19721b240424111877a2f62085d56d197a04246508a2f203a142c02f410982120ab465e4109945e034c1348c3511f62f9a042cb290c3632f4327933710ca1ea41b882691de242142f28cbb0cfe021452340ff855a20f207dce2f0d620d0a07acc47159a2fe466e8ceb25d6329a078c43f020d03b6a4390f10bee18442c0861281d30a046eb8d3707e211dc04140dfa00e0182067d125017309dc8a34007800e0fac00383e7007e02e4062cbf1019102e600382392051001e05c8007013e38040b487350cf217c40548faf285e00dc7be8a18817f159c02f40b9800e380436491a7007e05a46ec80a90172193c77840b99bb227dc33c809f04ee3ebc3278a5d006e1044a8640a984f24b7403040a397da430a034c1e3116d014e1fe8068800f469c70086d10d92028c0038052814700fc3e440078da2380405186cd0d5638bc921826f033e001a051c6c901fd001e70086d10d92017c0a080a313ca001c9fa40a38d7a498c5ff95db03e60c84271810b11ea000a01ec3ed02a619f43cd803c80a71af402991a710ee0324368856701462d1c2ea83e48147251c0038be28123028c608809118224b6436e87b10152217c3ce853d055602e2054c0a91821028e0518cbd234e017c56b92d90011028e8d392d905a6217c3ce80a3017e019637d83b9111a27b46db826d1e0e172c0d8934b00c902fe60882d31b0602e69368b5081470a6460880a30153323ca238b5081473044927809198ba01e45a8404fa44a013c35b8b8a809f1adc33c837d01220f441df8f950df6464c0518af1111a013c79882410049013e33c888d07a20efc7ca804e814719e41e883bf1f2a0c0c1a590928123407c37d82b10afa3ed42618e3c8007000c8ab40898006515203ec0030e1901ee001873680d3000c39e404b80061c22023c08304de2ff201ec0b929a500e61378284803f21943d48088803301f401e8019019a007c1dd867900960d7401c92fd1f5e46ec5179237251a044a01cc07d06ba01a45008ce315924cbc7c18cd8803f01a4025807d00720d7400f8ce315924cbc01d8cd8807301f402580690072018413480470d9a21943d490b70122006a023c6c500f6192433780a8803f007c37080a901a609a405188fb00f64bf4324866e803f007c362807b29964bf4023401f8cf21b3443287a91eb61ba47d780a90be6034c1348277003e0dc489281a0815300fc51740a38d9a21943d480d307a609a400f8377088a04e40e7406980fa1e04034401f8d9a21943d490b7003d01a60b686cc80970314025807d00d2006c051932f00763222051cab306ba02462848c8280d301f40258069124219e437d83bf01a622f4035806101171ad483e916d225d01a603e86fb018a0efc671806904d2018475b8fc519b2499c9624069923201f200fcab3003e3222025c04b00dd013e1a58bcc80971f2c1df86fb111a1bc427d8e8100960f440c88a3704165264030404b911a1bec37884fb0f9601340254019807a01f40278ce90032022c64991a700d2024415386fb14a2223437884fb01521ecc62d82fd014502a637d8dae812301a469083bf14a23d9438a86dd10761ec462a8add18c60d645ac91b306e252fc12282691ed63432045c04f00fa33a47b286dd0f620d6c48c8e2f04d2022c33c80a8811701a4690891904d23d9442c88371a7a318c5ac91b317960912026c04d251d01a633a83bf14a217cc0348385222210e4224825080d307fc4908c928033013c6748a51007a01f400c806904ee09e404581fd1a3a1ee42848cfc801b1ea4006408b80d209a46868919192600a43888adc80d301a48e98d0d02822b7404f81e719fa19d40454069a5420c446494019809e33a401e807d000634846608a4d05a63d9403482450dba21d429187b10556024441c8c9312fa0eec91b8c6306b24cd402e8e59110e012412782750246103400c40919eca1b743d8867906b62464717826901520d740488cfc815304e456e94a51f563432048c3c3011750442848d1c80d319e45288649299622f445b947b1a1a09a4388891915ba17ac649403d80fa013c7b28091015200f46748cc100d2022c87a80be81172ee419f8f6529a60aac067864929a60914946808b01a30d94a0440cf8cae4212034cbb9198219f40348851141d02fe5dc8d1d04da002456e403d812200f403e80a9009e019c05f816f04de0fb40a988fb0cfa1e6c62182df05562f7205fc067017e033611c8060817f4bf4921826904de034c06740b9855649b203dc6c30f0200fc630403d812202a41d0807d172e2e340338af301724bf45da86c3266e291c38b886510d621bc5db87a90f1a1f640698a0904d207cc47d885706ee0aa418e803d02060f64815807a81732e8c284868b17664f0470240a9809e01f405c80bf019a0184069806725fa033c0548bb7148e2ed2067cb57148e2d52066cbb919261c3c48c40bf84d208e45dc8c93198242dc19f87ad11d21e7438c807f1a41) (ReplayFast.packedGroup 6 0x26e03c808280c7489400b403191f6089455640178062035c00b4031802e045c018403d84de00f2023c00710ca1ea406a91d1025900c600b85f300622f2406a8239025900e601d80d4806337b400bcbfd008e2b3c00b8679078600e466b8509282233ba00bc017031e2e7c04d8047159e1b0436e89191fbe1ec464082ab00620dc201cc047159e005c65586c1142a00e464086dd0fb21e841ae8b9f031e35241088063027246e404dc26f02dd018e1de85a503d6079404d81a724020b9415582692ac2492a01cc047159e0d7401c8b9e808f011c0318cf1024233bc1c08ce9020a0fac6704063802e32ac36087150fa202840318cee8143011c1ad89df19c219440dc8e2f027212d466b86c107023a546cf8ce8808f1b0464080a11896011c5cf83bb1ce648dc67882ab0256148c122412b837232040508c4b008e2e7c75d83bb246e39cc678812b057a0aac1b28a1514b24494670814110e504ae33e867f0dea09142f88146808f028462581b90d82005c65582d3001233bc02386f90de62e940bf40478dce04ac00b8cab0d820cfc02393190e22378c670844b19ad04ae13480170e2233843608cab067e378c1f38cd681431b040958b9f01421b9cae780170d8232ac0048cef06b2277c67081c51532335c212933102a20e047e140a1802e1b04655812b173e0024677835913be33840c7859b037204c413481c519ae02848e182ab070208c449783b28263005c65586c1001233bc6f18ea919ad04ae1dd835913be338433c8121158e33ba090c01719561b0438a87d100c72a8c0b7401797fa04c4567801719c20504950921d1cb232043ce8133189500e6114816e802f04ac2f9812119022ff400b81211902018c5cf8131159e2ff466b8083288e42ac01c412b97fa04846408063173e04ac678412180c62e7c5fe921d0f3a04cc0908c4a8267018c5cf8bfd1a760aac936808280c72ff40988acf0d821b743d88063190252940a78ce080c704c45fe86c10dba1ec41df86fb230e018c62583652666464c4468133019648b49b6811280c72ff40988acf297e018c6704131a34e33bc2848fc519ad04ae8fd816e824301e40b741158d8e415c829904681ab010406b40cb87764edc9144041808202a606a826924860482020c071234e004c36485f101ae1a34712867121b629546ba812b022a045cabd841900820b1c50b80df023a09a46d3839f02aa0d5c80a85530429010606b868d21b6045cabd804100e217c43388d75234e004c364839f01520b2446b8c23037902a6a7688d68083045c06b868d128217c405485b30256004c03881150d92469c3388d7514aa38940ab839f195a027c719803706ae04c40aa826900c2185c06584c7008221a40c341558d920dc447d87b127e64ad2095c68d0d41045636480d7234e032400992bb022a22c410d8b0d0bad04568d380c900e2142c54840d7822e023205fc5a50ce6069c04a83bd18e20b1c1d68175006d01c608b80bf01ae0ef404683d3025604540d392d518e20b1c86e8070822b023408a83bd25aa02346d383d30be6454c57c806b2136285a095c117011a02fc06b83d3077a018483691d5025616640d590251a5200da095c117234e02fc06b808d022a369c0e8907e822b19c42f983bd20ee421408e8ddb1dea475486e857326761a4c6388e3c81af00a404640bf822e4f8c729808d234e1b243628c5927e63f4c38140bd8ce214f416383bd2492069c1b293b92b9648fc52584a120be03da05dc565017d02360098a2e8117167c124404f8256009637d8961048208dcae283b90df622343788f07004900be5a28082803f09041e982968027469c00983d3003e06341df86fb052e0d2c08a83fa8027007c0aa804f031a0efc33c8013005e16ac065918a805f05540c6801300c20efc37d808b0119004e00f8155009e1bec0c6918704ee09e406b88a1005e1c0c009848511aa1814893836f186600da017cdd51ffe555a00fc155009e063437d83bf0cf21bcc37885a9005e39946d783fb04220904117898f007602f445c869720ba0c1c05d826920e6175c00f86d0805f06341a583490df61bc4379818502aa013c1df86792ad22f3422d88b9012a00bc04980990706096c7ca85ab0e0a35b430684d1074902363648061011a55ba0aad5c50df60634ab4818513f236bc037404f831a013c8c38db7001634f42d3404f896e00fc003886b0f1a464c37d818d077e0b4c1cb9067144231541c983f7009e024c13e815501ae0cc413482a51b1506360c68195232619dc1cb862a832b06348d383e7033e06549f1419f831a469c97e918920fd0656364913a832317c478091610c2106368d3819100c209a408b818d20fe0f448d8419180c24754451851f201e212c5088548831b1b249f192432575062e86e828c830b1bcc27d86f082f309840644175882e404a0b9c6ef07a22234ae281c12295036606c816d87f627e42df888c82bb4cd485b8c2682a30e1419f82d302a205745ff871510be19f43e888510f3a295403f925f0a123524108816d02e617720b6c0c900ea2d720aec6c125b2474c5fe4151867e17cc0a884b723ca4b645ff871510be21d433e87d110a21e7428584e320822954a69897700fe124415582e1008a024487a8a5b1a3a498c6a491dd0642220a0a8c15125b22ffc33e90f51f9105461c2867101e2)))) (q (q (ReplayFast.packedGroup 6 0x1ee025879280e310a400b40678eb201ea02ccf09272d014e38a86dd12321f443e18a9280a31b0443a404192c2000a01ec8951e3e000a01ac67907760d9413b82bd27aa34ec6d8402d9c620d940678a58803b3a74a0291d680330eec7834011a16e42e4134801080270e04001400581aa00f400c8051011a007413d83d30a4a004c36480050c9e18347118671244e466c144911c80271b24009839e803b023401e82570bee00d400c8671003a0a3422585a109b1007601e82590bee36aa00cc3e7002628bc1e9803d005a10fc304801d0d92147c1cf8018805b4a643648017005a28bc33890771836489c144864e805b00b4364801708f6016460d402d803a00f436480170a3e48240a4847b0a8a1ba401688a304f6193c12c8a52805b489c60d8ff523d2024c01689a91f2e2ebc2b38a1e803b008400e802308a233d201ec08d0be604b406a40318b2e000a00cc6bb201e26141b78dc11c1d005600b819122c23e4a001c0c5000603d40188cbe801b142c00b40038032005c00a8003001a48cc0954019855a000a00ac0150062006401e80530a160102029c003003200c4006910b0a16507c00c404180f22eca01ec0190a162d4a00ac6c1002a006401e8b77229e000a01ec003001a442c2828c4e8063000c919800c802b42bc001c003013602ac08b8a2e8007026c0018015162600c458140158136000c0558015186e289443287a90156026c0068be9273e2e341ae802900c209a402040158136000c0068071002a09a401e86c511f603bc42b8b6b04fa0a0c1ae81d1182900f6006809b00e200541348671179e054c3cd885300fe2ddc1e1835d2822313c2848c5e800700f4001404181562fa485b8c72807b00341ae803d0082300201ec0cd0135000e04d800710de1f6443287a90156003403383d30ce217cc01e8b8d15e62824001805304d2034c1c2908501be09ac84d8fb302223ee4a044053801a16941088b6b07a60dc485b835717020ef41d782c7111e07bc13d924a8007026c003886f0fb202ac5c683df141207cc491886b0e321e3400681b900c22e8c13485090d3e0aa42808321000500f604d800710d61c644328799007a014c09b806080a7026c01e8053001900f6055809b17d200f459540538be619c41e9800710d61c64432879900fe283c0a582690cfa0e1406f909b29a63ecc0888fe32811011e396807a8083141400c40398a0a005a006d1a701ea0324062800d00360d6c65f8ad90082317c00c846b008e346401c8bb3078a2cbc4ef85051a36017c67d85f30f22398c37b864e807342bc01c8d1c808f17c40628cbf0192003400d804118be07340238d1c80830d6c1e380311a3a2d4c1a0811527f2419468c810b17650036006804101ea2d4c0628cbf0192014c99a939f04d22ecc18881df1a36017468c4053818a32fc1a087ad0e324532020c10500a603145e78c3718be2c4c3608102801b041402980c50242003461b8c5f010e318a006c0ff02420414006811b0082032208dca2510de1f64062804115462fa2006c0ff024203140828cc1182e347410d8aa302361f440068bb881ff03147b2810500a628bc6318c1701fe0d645dc89df00563432090c053003204842858c5e82430064090812b8a160322090cb59006300c406a404180620102082c0f515b103fe66080091a39014e02980f5215e347207ac50b0031014e06a800b0742006406280530a162eca029c01900a6142c65f40538032001c43787d910d61c641bc8a0f1a924f4428584e30a1e0c840f983d91486014a062d2250157004c04d40a187a638fc2f9851f0b42152c09d409b8032469c2858d1c810711e400b406d81aa01b2031d3611631005e05086c10136005c04180ab00c620c465340a1802e028404d921317f1028600b90af014202aeab680168143026c5fc8063194e1b046758c4701060d040508acd01ea00242848b9b1f0a334a050c083013633ac04d8bf9002e01e42848b9b2216334a04dc09b215e005a04dc017014202ac03180ff013603fc03180a1002e186c041919904c60d3c141805d11360004697914f122e2e745bf85f3020a031431a851f0526212c30b4105a63605dc2a886350a9103fe00b8bc916e61b0408240a1802e2fcc07f80a116e6041638a8851240619f408240a180c603fc5f980170c36020c8cc8263069e0a0c79f8f3d01422d945de8fee8143018c04d828321760cdc050409b81362f8a07fc063002e1bdc04180ff06ba089c2908019024200a461f812b193e41bc654412b80ba33b42848cd48243005c37b80ff044e0d740418c3f02420d0444d801b0a1231e2090c063193e142465240ff8c36005c0418063024204ac5f180ff1d922ae2095cbf3002e1bdc30d80c50682017444d8131234e480c98d812b02662abc975801a826708f41dd922906563c1c2bf83b282630d0444d805d17b6147442c83110f1636ea095ccdf216a31ea090c0170dee2f246208aa1024231141c08019032e30941dd81ba82432a846188bf30207412455140038206000a082ccb10105031633b8105234e0312082c0630dce1b9436f867111ca04145c38ca902560484637412b80c6041400b86710dce1b7c37288e50256026c618412b8dce1b7c427409b81362e1a082c0170d82453c0824121a3f6020a082c6e70dbe1b94472867717261424050d1a71731) (q (ReplayFast.packedGroup 6 0x36428e837b031a007c1df86fb02d903661df86fb031a124ca03881f108225f40d986ef01b104be015812d019a066437d81b502a221d4820803b03e204840978414836b00ac09680cd0cf621d482081bd0df60efc4689191006204840cc81b4837b06f406687150fa20324098804d843601320fdc0b9038a000a0dec67b0b3a06f200bc46f002d07de23f801683eb158400b41f18ada169a0f7c56d0961000e2c5800283db163400141e78b1e000a0f1c4a9000506960d2800283bf12ac00141dd8b8e000a0edc5c5000506ae0d5800283b314b400141918b32000a0c5c595000505ce2c980028173149c00140199ce6006201ac0b9006902d633b80b4821b1ad47df40c587a646ea026ca09018900ae026835d077601340df80c900564b6403780cd0262086c0c890d6809b013433e81d721ea0322026c67902a2013441c81af07762b1c96c8874809b062c0d9867902a2013400583bb03ae03241c09411226a05cc3778003096200640c884931fc20e7c1558f7721c604320c5c151018a013400586790776062c095805d20de142409880031b9203220c5c61b06ca032c37c81ae805700ac026c3bb0cea062c0a8804d25b22b1c0d7c509019101360c6804d1ce604ac1f481b310b21e2c1888269018a06447e5418b831a46ea034c67900d216aa022c5f100d5008686680c4801f062c022800f00424b62007c0c9001a01142f991c104d2003c062418ba5fa018600680c8804317cc010404583b619f48c981db00161a0c34082d3035e04b406484b7031604c419f81d925b21b747ef91c30fb2011493180091a920f2c10e806083b70b4c0d7800b0192076496c8a6703664bf400641d9a31200320ebc50902a1074e4288cb10189074632481a0824b049400280c8839f1b0438a87d1032a2a8c03641cd84de046a0e5c1cb029d016672c815280ab05440a5813b029e015402c41cb829604ec4998eba839302b45e64181a5b2217a0bdc18102f60a4a0e3c35b06b204120e2c5c10005070e048811882bb05740a841c19cb203d20dfc67b1c1506f604f9134835306a40014005800a5632031c00500c5048e002812283770014a274091800a02420a2c0050289043e002810e80ab001402a405b800a016a092c005024906de00292608367001412241b1800a497a0d7c005288906b60028ee28343001414f419f800a06b20cbc0050c5d065600295fc83230014a0c418f800a28a20c6c00512d9062e0028966830f00144cf417f800a23120bcc005119505d60028a6082df0014520415b800a31da0abc005198d05560028cf882a700146294151800a301a0a7c0051965052e0028d028293001453f413b800a2b4209bc00515c504ce0028a88826300145f7412d800a2f82095c00517ad04860028c10823b001461e411b800a2d7208cc0051761045e0028bbe822b00145c84113800a31a2088c005190d042e0028b84820b00146174103800a323a07fc005139503d60028b7c81df001456240df800a2ada06bc005164503560028b4881a700145b740cf800a2bda066c005153503160028b088177001459840ab800a2c62054c0051555028e0028b508143001456b4081800a28ea032c85910ea40d48568010801700140408ccb234e028464e8065000a020466580a1193a002c03740a1800a0204665851d014231b4051814f01762f0a051c0050016147468b835b13be2b9a050c0050a3a02046658a6b18aa0efc0514081800a147405080ab06ca031475a819300162b9c8d38d250436020468b84a30ece1f5c05440c5800a002c57391a71a4a147436080091785006687a8ba50df20e041b28eb50032044c7ec936d185102ae002851d00162b9c3608c6d0102345c3d594be81532a8c5b04081800a0fac0408d248143001405480a11a4902a60028c9d0a3a002c573821b0102345c91090370006064c79485c126f902060028081000a002c573938d0a3902860028c9d07d600141c080030df214740058ae7032e345a005c0050156332c28e80a90142002c3d340ab800a469c6928fc5015502ee03c8b608153469c0028d25017609b2005c00b015102ee1ae80ab8a12341a054c00501520d7468391a70a123492054c005193a1474051cbc304522d82040c02b1785002e0028abd00060ef4924819306ca4ee453591a704da0a9c0058d1705d616a40b48dc728121bcc37a86970abe1b8404082351cee028a050c005193a1b04931904b00a21b745e18211215a1ec41e182330dca34fa04dc677087a041a046c097134101ce9e7800280d70d9435d4061808e0292002c0050152035a010d1890c9e398a00ac34116e1001e35d8243063e514c1dd831f05824cea002c0d7203a035c33883d3000a01a400b800710ca206c71f83790bf2186c010908520ee04745e980bb002a3a4c039815b162226b477a90dd04960a3c28986430006124474d8f6f1eaa15e418b8782802b00548d78387032100860358061011a00849b180d4804301ac030808d04f2008c01080d70ce200142fc9123051a03549b3866b11390236035806101ae19c41e9800500d217e4050809b011a062a050c06104d219c41e98069002e001c43287a90232142c0bc406b81ae001403580d4813741b484d406b8ce207ec0504005800a17c4035843104aa1c0a046c605114641b44d640878b12000a03fc3392999) (ReplayFast.packedGroup 6 0x1b5c28f920902ee15642ad8dd9282a368401d906c80c7018c035864725a21b84942406b969e018e10c83e707d60682007c0d30742469c0074051a5b200a4374817300a203340a88131009a008443a80d300c616a4820833f0aea28cc7bf8193108a04b2028c17326c209a401492d90dba1ec44b8887510721b94016800b00d60554249897d00a101ae1ac81410a2a04ec44380518366010645e8038805b469c016814f0a12055a016d1a700e6469c2f980290dd21b840168051011a010406f806b0151023600d811300d71bcc9248147246d010610d80410d821b743ec819f07c901468d3805126c209a48e981a080a31b843798029234e0ed2016c921234e0144856835b0be60f4c01486e5070a01ac4ef802d031603c4228853f1dc228641e38092808300a48d3803b03e21b84020407781be050408140078be6001c532831080af4b6442c88090dba1ec42f98e2f06ee0d5c1348007070a015c081406b826e142409d404fa0ae0522016c05f0a120552014c5a50b3e06442d192d910be1e7443a9041005a013c04c90e7092212ec632800b00ee12e452a80290d262164404940302721b8403586f280ef067c0cb80eb22f901ce0eb80c880d70bac632819300161a544e381c903c1013e2d286e102a2053c378867d016e0352019c1b1123100b62d4937c805314240ba4027800619cc9e1401f8ce20006013905125b20ef4a08803300e6007c36e87b1005200b4001826d09221adc3368fcf012e0dac1ab81b3073e376c000864f024617ac9d3401f80060ef4a08826d09221adc336804f00060ef4a08826d003e0eb41b6802d00d501ce0c18073009e0ef41d8905125b20ef4a08887b1042000c13693b927da00cc2488063032615d42d486f5212a01dc05780b5017d01de001905125b2018c43d8821032615d42d486f50cfa217c38c8077022a32c405d407780060ef4a08905125b22ffc0cb407380060ef4a0894ef069e4ee41de93ed00061bec8c9888d24821ecc0c286eb27920754b298551031101ae6ed80770c9e07840a68072806700cc001905100c60ef496c887b10424d342bc40338006414403183bd28224b64136887b104215e40c9806b0066008c039906d01360682039c2c7012e24f48a9838480d7414496c800300c60ef4a088feb0b5221ec4108579032601aca77809704da01cc35b89850cce1bcc34986e1138e34d2039d05125b2000c03183bd10f620842bc8193076101ae0168f530de9018e28a81c2805b000c1de941104da55fc16394ef0d1a0ac4014957b005a0744ae68f14805b106413685f9124e16da014c3bd2822000c014826d11ae0ef46e34029877a504400180290dd614f4a77826d0dda02f408685f300d500a600183bd249206ac0c986e10b461bcc2d482eb0385009e0d5819103f5009624986c110f621d441088390caa3f8435682ab269a3f6a001c6790006407c0c880251119000e1de867900560d740148003004a01cc031802706ca1bcc29e86f527720aac04681b321ca1a5c45e802d082e528c463408d8cfa1b04533800a804f018c1de8003004a01cc33c802b0052002c01380e301e643dc181830b05560af4059808d015a06ca046c35d0cf2439434b88bd2af610440469160815b1b04291402780c60ef433c80ad004e0c2a056c6790006009403180c106ba0ef40399411016602b407b81a312fe041c21c81a0804f0ef433c8063000600940608b0b005201dc013835d0cf21bcc37a816b18b617c487288bd1ddd009e03b8027077a000c01283ad1c6a1bca060c3bd282253bc18183270de9018e1de867928220d74015806329de48dc060406384f209dc1de8003004a01cc33c941100560d7403185f101820d944f340c184d24d84049c1530a12044a031c27704d200a4005802b03660a54068839f00c6031c08e867f016d01ce33c80db01ce39944468352804b0ef433c941100561b04014800b06ba16a4012947d0182063a012c3bd0cf2009421285a9282200ac360802900160d740398093036603040a5815526ae01a40fa40c1a4aa0266284805e812700a40058093092625f44208180812700a4005867f037901ce1de8679282200a4228843f054e2682012c029077a01cc37d804f004a1f2c0c286f113f2316c0cc90e480e700a41ae812f077a19e4a088073012602cc05681a1077a50445e694ef13fa11845024073813200a41ae812f00e62eba04cc3bd0cf250441ae8029001606f433f81b3116e0682039d133077a19e47d7839f00e60d9492490e5034e0302039cdc7073d000e015802900160d741de81ab03223aec472800303b6077437687cb07660ec415582b90d720d5c35b80f703ce02b4248932329fa07a4abd837d027206cc13483750bce3542001c19103560ef40d780730006026435a841f01c906f61ae80d506ba00ac0de80b7029e1bec02786f1064e48a20dec35d031e00ac05b814f0b96172437d8ea081cb19e407291e91362185a0d7c1ab032207b20ccc20b1e622e841d9408fa3d2023a0c6c1c706e501b6036814882db00e40a8412f89e607ba06cc121023209bc05140219d5e013406980cd0192086c38a87d10041013606680d902621c543e8812f1d5e0132097c1b502a214242dc80c8809b013406440d9836a03640a88013035d036637d81b502a200ac09680cd033204bc4cc859b0242))) (q (ReplayFast.packedGroup 6 0x7c04f92d9000204c400e887501de02140098dcb000a4bf40d98dc71dfe0472003c00102620654950815a80070d1410b83e48003004c000800306f206e4003815b06ba040c96c810b067e04b425b871524c61f446a4803d003307cc42f879d23723f7c1728143063203f405283d90f8a1caa003c677000e0d74007400792324b6400386e300ca067c6a39422800f4b6438a87d100ca09a40149411000e006402188bd033e06cc135814528450066950813904d2352410881e503d6064c8fc84410556002c019917c800f4b6403280190229000601380008007001c001801e80231b040294007800e004c02886c110ea1b7485687b1008e012400881148093011c0288019000d011e00386c100a2217c3ce8875215a1c543e880470092015407a82af00d63f32024c35d0025011e00386c10dba1ec442f879d10ea42b400984b7005206e4024818700ae0aac8fc9177032607e41e4805900d203d419f827123862ffc08080a509c6011a034c6c10dba1ec443a90ad0022004a02ccd691f9a04e473780f480af004c48c8269105e0232024c6c10dba1ec443a90ad0e2a1f441e393611b0e3f444b8807f24c601243bc40559b0e4acc0674051800e056c0828051021601e406b405182b2004a003c051025a01440008027000d0146098812b078e4b6443a9165215a064c7e882ab00a2004c685895b04220f8a028c13102564b641e3926301a50116137814880831be4094403d84de035a01ad0b700ee0dda019c4c70709001695d92d900261b743d8803302ea0494002816906ca007c01a8dd900a900ce96c87150fa24fd40fa80a1154606ea002c005024d00b60098031038a02e486881fa804b0074009809502f205d40b780ff028200f200ec0130b3a057a009c013004a0efc37d802d031e0074005829706961e1200ec02d004a0efc0c78007007600cc62a81530cf24b6442c903526be20ec1d0865101aa05748d98269036601a400e90e4806700b40a84013802617340398007005a00ca01bc13304520522012c03b000e4b6400985cd005a053c01286dd0fb203546c3803f02a500b62848012804b004c2e681a08027469c009802d0016052c01281b30cfe179c01d805f006e14549ef891a806f07144464025804a05d403481a08027009401680370df2001c113801302a24a8401d809a80271be411380070016004c0d98045009a19e44908040808b1b0496c94cb02d9004e0098493000e19fc4be8841243a217c06686a314e100de06480071232055c012802d001609a40a58679023600e405b88bd00ad00b602c80c900a2001c9508139011605d401285f3005a01c40478045006d023e02c800701924a8401d8004811700940288059000e055c064891904d2046c05b867d0be60df452a952f0de9016637c802500a2027c01680dc80a30384012c025234e0322012d1a7022e073448c8006803308a405d4007800e007c0038111025a042c06b801903660cf43608075012e3fba00cc12d0216035c137833d0d82006434694d305563f7a00cc12d0216035c36086dd0f624ed4357833d10be09bc3ce82e51082002c25d85090caa4f0400d4007a34e001c0488019000601ba00cc03b0032009499180b9038a155a015c9710151009605c81c526fa021a00cc02b0d82000c005801900a2124c04d81cb00490146001802b00b20144012405987764ebc75d40518006014202bc67f036501462848124803319e400c40258136016200cc00300320eec005913500a200ac1dd90f50cfa0092028c05102a5001e02b802b0d821b743d8800680af00ec096808f0126006c37c808b00ee015a049c5090221023e009808f01230444284801a811f0f4c2f98f11063e0fa4adc836b03be023a01bc3c3006d01c60f180a6808b08d411589c72162260201bc73f2c0a07ac0d481a5216202cc52a894103be00da011c045077648dc15e80031d7640841b2928d072a05940b09529149647a4011841b1bf207644cb8422808b0eec91b82ef057a000c75d902106ca011452591e90bf648f40a381d90c221bd4a94863304120e52022cebb026a0112031c5f100ab4b744f3401f80aa007c9e140558042024c0318099234e00ec048803f00aa00340024055a3e6109403880551eea09a48dc4099813a024a028c59d00a1024e04c80930041026e0aa814102750266010803b021e06b403c806c80c700ec01081ad038200ec01081ad0232469c08b80fb007e07d2010c00901a600ec96c91930cfa1c540e940098076033406992d9026200842dc80090191010e006811680770fac01d80630896010c0d0406380c646b204bc67f0015018e2d0859b008600ec0d04043921600ec905813900864624031807301271b043d5837712e2023607a806b84de02aa01dd2250076487c32385f10dbe1b8c0cd80ed0c263ebc451403b807646b421f851f23de18f4a47817721f100ee28f904f07ce18f491280630dca1b84374859b03161b5c36a94e902f600ec228843f0c0618342a1829302c6059c0be952900d6030c0469389012e024c6e2877320724e02049c09315521474543807914f9025e1f881f71a6d024e0498a73151e2a7c03c8a828127024c5458a8114de40b454e409381260a1c56f409380ba003453d408d9d4a00dc074889f07a6230c44888a700ba2302035cf95221e00da01dc6e10c7a) (q (ReplayFast.packedGroup 5 0x8200cc03518b500568d38af500020062001c003002900068a78000806f488c0004035800643da019d199000100c69018000805b1bdc000402b80062a7a014c003157d009e0018cc2804b000c61d402380060212010c003195d007e3238000803b000c1a7401980062cb2009c003171d00460018c38801f1934000400b9ebe0002004c2ad0001001e00091a700be0ab40064005a15e0002001d225000300ec00080050026003c0014001800a000400988d125b216940da40058d821eac0008009000e002c08583bf01fe001403b8c550319002e00f800500de0002004c2d3000e0014360800900ee016a004c2d3003d001e00286c10dba1ec41d080010026001c00483bf0cf600942e585c913f200d4134830b060602c445c91928013001401b80050d821b743d8835b074200d44ef80d8800f2234000400580023f140094003803e04b2000c0070002002c0028013096e002436086dd0fb2000c099833f24c6352402286c10dba1ec485b93610031000e0098003018a002c0008013013e06fc09b80050d821b743d88003006a0034134928a8017000c00280090282047c21291b904d20e12004c001000a028400483410145002636095d50211001609086bf00020134004400380024b64001804d0041000e00092d90016001c36e87b10e2a1f4400980050bca1ab435785ed0bde19dc001802702fe38bc1b88143027a09a403e86170ee2109403692171412415c0f9916a8007002c00285ef0bda000496c80070dba1ec438a87d10102028400895ad000604fc02580a3016e52a450482130111001600080050142004400e81cf00bd004600080a125b2001c38a87d1002646e4950810301460364551804100bd001600580050a261ac428a85170a3238bc009803100024b6442f88410282050c0bf86b3005a07141d0801f010e0b4c24891fd0caa0c6c015400580024b640058007002600140a08143027a05e4008801f077600a40db8dc706ca008c8a38062805305fc0bc885f10821c543e8801326c2013c1e683cf005200c405c81c5010e34ac37a4029803e0b4c1d08875208200a40c9857905d6125c2d486f50cfa26dc015c24f00f6434a014c01f07760e8443a904107664dac15582b9092a26dc33e86f50b522f3493480f900ce0672008c0010282001c0098b5b01be00a405483c7002204cc33d82328053007409b803f0019001696c80010dba1ec41a180290056000400e803f000900a60008343003a001496c8001003a001c36e87b112e21c543e88029024a2a8c0554029803a00fa003c001026203bc0428007004f1abc4ef4007800e000409880ef010a009c35889de804f) (ReplayFast.packedGroup 4 0x491a70016007c0078015000200340138341006219f48c0935f001d0006003800100060d7400490270041000e00291a7005e0024003800f0006003401440058076001c011800f0012004c0a091a7000a00440fa80fa8027001c002802a800f004c0028009002e001c8d3800d154d001e8d3861b000a00040178013002e00cc004802d00760a0c30d834100ba226c01886f3003642d45708007003200f200dc00d0035005e000802f06ba005c813802d00120d0402e80391136003400d920d1a01005e000835d001200148d38039001a3142009c00f0002001430d803b005a469c004800702821bcc009837306ae032c00693fa802700ec0038141002614540e240138f5e202c29c80830a75000e01d800702821b1c14194bf0f5a1ebc41f880b006219f431186290d5a099400b853880030014017800f000647fc007833d0d8200040b880750049000e017800f0d82004c0018036802700bc30d8033234e007401f8035002500fe14183411a5e00da01ec1f51e7900be00a800f8016003c8d38060802b001401d9143001600bc007803b2286003400a402fa34e002c007802f06ba002c8d3803d001e1b743d8800d162a52fc53d403d8076001a01ac00b001e0032010c00d0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37434 : (runProg 6 (evenMask 217) (s37434,get4 s37434 0) p37434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h52 h54 h56 h61 h64 h76 h84 h90 h95 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37434 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z725 7),Z4484,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z5365 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R Z6980 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u76 Z178 76),Z3879,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z924,Z4922,Z924,Z924⟩,⟨Z1847,Z5530,Z1847,Z1847⟩,⟨(R u56 Z2828 56),(R Z7228 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4176 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1123,(R (R Z5078 u84 84) u90 90),Z1123,Z1123⟩,⟨(R u56 (R u40 Z2033 40) 56),Z5734,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u126 Z3306 126),(R Z7450 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4328,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1363 u28 28),Z5227,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,(R Z6837 u52 52),Z2332,Z2332⟩,⟨Z3501,Z7711,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z780 u12 12),Z4535,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5413 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2634 u52 52),(R Z7051 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z267,Z4066,Z267,Z267⟩,⟨Z976,Z4954,Z976,Z976⟩,⟨Z1900,Z5588,Z1900,Z1900⟩,⟨(R u57 Z2935 57),Z7294,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4216,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R Z5108 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z5833,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,(R Z7520 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z625,Z4362,Z625,Z625⟩,⟨Z1447,Z5258,Z1447,Z1447⟩,⟨(R u126 Z2391 126),(R (R Z6879 u52 52) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3534,(R (R Z7757 u28 28) u52 52),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z801 76),Z4584,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1749,Z5444,Z1749,Z1749⟩,⟨(R Z2661 u123 123),Z7075,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z297,Z4104,Z297,Z297⟩,⟨Z1058,Z4986,Z1058,Z1058⟩,⟨(R (R Z1949 u46 46) u54 54),Z5630,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7326,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z459,(R Z4260 u90 90),Z459,Z459⟩,⟨(R u56 Z1200 56),(R Z5138 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2171,Z6732,Z2171,Z2171⟩,⟨Z3412,(R (R Z7588 u28 28) u95 95),Z3412,Z3412⟩⟩,⟨⟨Z663,Z4404,Z663,Z663⟩,⟨(R u126 Z1542 126),Z5305,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6899 u52 52),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3595,(R Z7830 u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,⟨(R u65 Z853 65),Z4668,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1793 107),Z5483,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2758,(R Z7144 u95 95),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z321 71),(R Z4140 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5038,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5670,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 Z3202 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4295 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1253 57),(R Z5188 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2253,Z6794,Z2253,Z2253⟩,⟨Z3452,(R Z7646 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z699,Z4441,Z699,Z699⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5338 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6933,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),Z4494,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),(R Z5374 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 Z2596 114),(R Z6988 u108 108),(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨Z194,Z3915,Z194,Z194⟩,⟨Z940,Z4935,Z940,Z940⟩,⟨(R (R Z1865 u104 104) u108 108),Z5543,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2838,(R Z7244 u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z342 7),(R Z4191 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1127,(R (R Z5086 u84 84) u90 90),Z1127,Z1127⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5761,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3321,Z7467,Z3321,Z3321⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4332,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1375,Z5236,Z1375,Z1375⟩,⟨(R Z2342 u125 125),(R (R Z6844 u28 28) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3509,(R (R Z7728 u52 52) u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3753,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z784 u12 12),Z4548,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1723,Z5421,Z1723,Z1723⟩,⟨(R Z2638 u52 52),Z7056,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z272,Z4074,Z272,Z272⟩,⟨(R (R Z996 u28 28) u52 52),Z4962,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1911,Z5594,Z1911,Z1911⟩,⟨(R u57 Z2940 57),Z7300,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4227,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R Z5117 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6029,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3359,(R Z7548 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z632,Z4372,Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),Z5269,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z6886,Z2401,Z2401⟩,⟨Z3564,(R Z7775 u95 95),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3808,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z808,Z4631,Z808,Z808⟩,⟨(R u114 Z1754 114),Z5450,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u114 Z2695 114),(R Z7109 u95 95),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u7 Z304 7),Z4115,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1070,Z4994,Z1070,Z1070⟩,⟨Z1959,Z5645,Z1959,Z1959⟩,⟨Z3071,(R Z7334 u95 95),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z470 76),(R Z4266 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1210,(R Z5146 u84 84),Z1210,Z1210⟩,⟨(R (R Z2186 u108 108) u122 122),Z6757,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3420,(R (R Z7593 u28 28) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4415,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1555,(R Z5315 u90 90),Z1555,Z1555⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6917,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,Z4704,Z864,Z864⟩,⟨Z1814,Z5492,Z1814,Z1814⟩,⟨(R Z2767 u125 125),(R (R Z7168 u52 52) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4148 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,(R Z5058 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5685,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3209 126),(R (R Z7366 u95 95) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4306 u90 90),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u121 Z1277 121),(R Z5198 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6806,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3458,Z7666,Z3458,Z3458⟩⟩,⟨⟨Z703,Z4452,Z703,Z703⟩,⟨Z1644,(R Z5344 u90 90),Z1644,Z1644⟩,⟨(R u57 Z2521 57),Z6939,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z758,Z4506,Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5380 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6995 u28 28),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4052 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,(R Z4940 u90 90),Z961,Z961⟩,⟨Z1871,Z5559,Z1871,Z1871⟩,⟨Z2864,(R (R Z7263 u52 52) u95 95),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z362 71),Z4203,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R Z5092 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 Z2052 40),Z5770,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3326,Z7489,Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4343,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R Z1391 u123 123),Z5245,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2347 u125 125),(R (R Z6852 u95 95) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3519,(R (R (R Z7739 u28 28) u52 52) u95 95),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z791 76),Z4562,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1736 u50 50),Z5431,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2645,Z7061,Z2645,Z2645⟩⟩,⟨⟨Z289,Z4084,Z289,Z289⟩,⟨Z1041,Z4969,Z1041,Z1041⟩,⟨Z1921,Z5603,Z1921,Z1921⟩,⟨(R u57 Z2947 57),Z7307,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4240,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z5125 u84 84),Z1182,Z1182⟩,⟨Z2136,(R Z6409 u28 28),Z2136,Z2136⟩,⟨Z3376,(R Z7569 u95 95),Z3376,Z3376⟩⟩,⟨⟨Z647,Z4383,Z647,Z647⟩,⟨(R (R Z1496 u95 95) u125 125),Z5275,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2425 u63 63),Z6890,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3570,(R (R (R Z7792 u52 52) u95 95) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z821 1),Z4644,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u114 Z1758 114),Z5457,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2719,(R Z7126 u52 52),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4126 u84 84) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1075,Z5010,Z1075,Z1075⟩,⟨(R Z1972 u104 104),Z5656,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7339 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4274 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5155 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2228 107),Z6767,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3427,(R Z7614 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z681,Z4427,Z681,Z681⟩,⟨Z1564,(R Z5320 u90 90),Z1564,Z1564⟩,⟨Z2461,Z6921,Z2461,Z2461⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z881,(R Z4907 u84 84),Z881,Z881⟩,⟨Z1822,Z5511,Z1822,Z1822⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7176,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4159 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1110,(R Z5063 u84 84),Z1110,Z1110⟩,⟨(R u71 Z2016 71),Z5703,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),Z7399,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u107 Z538 107),Z4316,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5209,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2310,(R Z6816 u52 52),Z2310,Z2310⟩,⟨Z3472,(R Z7684 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z710 7),Z4464,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1651,(R Z5352 u90 90),Z1651,Z1651⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6950 u95 95),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z773,Z4522,Z773,Z773⟩,⟨(R u65 Z1698 65),(R Z5398 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z7018 u108 108),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4059 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z968 u84 84),(R Z4947 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1893,Z5570,Z1893,Z1893⟩,⟨(R u127 Z2869 127),(R Z7281 u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4212,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5100 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2093 57),Z5818,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3335,(R Z7503 u95 95),Z3335,Z3335⟩⟩,⟨⟨Z609,Z4352,Z609,Z609⟩,⟨Z1427,Z5251,Z1427,Z1427⟩,⟨(R u126 Z2384 126),Z6863,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3528,(R (R Z7746 u28 28) u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3784,Z35,Z35⟩,⟨(R u76 Z797 76),Z4576,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u114 Z1741 114),Z5436,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2652,Z7069,Z2652,Z2652⟩⟩,⟨⟨Z293,Z4093,Z293,Z293⟩,⟨Z1051,Z4979,Z1051,Z1051⟩,⟨(R u40 Z1925 40),Z5612,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2963 121),Z7314,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4254 u90 90),Z440,Z440⟩,⟨(R u56 Z1191 56),(R Z5131 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2159 u46 46),Z6716,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3385,Z7581,Z3385,Z3385⟩⟩,⟨⟨Z652,Z4393,Z652,Z652⟩,⟨(R u126 Z1530 126),Z5290,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6894,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3579,(R (R Z7813 u52 52) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z845 65),Z4660,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z5468,Z1788,Z1788⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7133 u28 28) u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4131 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,Z5029,Z1082,Z1082⟩,⟨(R Z1976 u104 104),Z5664,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),(R Z7349 u108 108),(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4283 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u57 Z1239 57),(R Z5170 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6775 u108 108),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3443,(R Z7633 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z687,Z4431,Z687,Z687⟩,⟨(R Z1579 u63 63),(R Z5327 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2490,Z6926,Z2490,Z2490⟩,Z3619⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3875,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u114 Z909 114),(R Z4913 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u40 Z1829 40),Z5521,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7200 u52 52),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z334,(R Z4163 u84 84),Z334,Z334⟩,⟨Z1115,(R (R Z5073 u84 84) u90 90),Z1115,Z1115⟩,⟨(R u71 Z2022 71),Z5715,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7444 u28 28) u95 95),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u76 Z577 76),Z4322,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1341,Z5215,Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6829 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,(R (R Z7693 u28 28) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z719 7),Z4474,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1655 u95 95),(R Z5358 u90 90),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u121 Z2544 121),(R Z6972 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),Z4485,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z5366 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2589 114),(R Z6982 u28 28),(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u76 Z182 76),Z3881,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z926,Z4924,Z926,Z926⟩,⟨Z1848,Z5534,Z1848,Z1848⟩,⟨(R u56 Z2829 56),Z7232,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4182 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1124,(R (R Z5080 u84 84) u90 90),Z1124,Z1124⟩,⟨(R u40 Z2041 40),Z5736,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3317,(R (R Z7451 u28 28) u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z586 76),Z4329,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1364 u28 28),Z5228,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,(R Z6840 u28 28),Z2334,Z2334⟩,⟨Z3503,(R Z7714 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z781 u12 12),Z4539,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1706,Z5418,Z1706,Z1706⟩,⟨(R Z2635 u52 52),Z7053,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z268,Z4068,Z268,Z268⟩,⟨Z982,Z4956,Z982,Z982⟩,⟨Z1902,Z5590,Z1902,Z1902⟩,⟨(R u57 Z2936 57),Z7295,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4221,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1158 71),(R Z5113 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z5845,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,(R (R Z7522 u28 28) u95 95),Z3353,Z3353⟩⟩,⟨⟨Z628,Z4363,Z628,Z628⟩,⟨Z1461,Z5260,Z1461,Z1461⟩,⟨(R u126 Z2393 126),(R Z6883 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3548,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3803,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u76 Z802 76),Z4621,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u114 Z1750 114),Z5446,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2663 u123 123),(R Z7078 u108 108),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z298,Z4108,Z298,Z298⟩,⟨Z1060,Z4987,Z1060,Z1060⟩,⟨Z1955,Z5633,Z1955,Z1955⟩,⟨(R u57 Z3020 57),(R Z7328 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z460,(R Z4262 u90 90),Z460,Z460⟩,⟨(R u56 Z1201 56),(R Z5140 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2180,Z6733,Z2180,Z2180⟩,⟨Z3413,(R Z7589 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z673 u30 30),Z4407,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1546 126),Z5308,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2440 107),Z6900,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3596,(R Z7832 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R u65 Z854 65),Z4695,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1796 107),Z5486,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2761,(R Z7154 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),(R Z4141 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5040,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5680,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 Z3203 126),(R Z7359 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4296 u90 90),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u57 Z1254 57),(R Z5193 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2254,(R Z6796 u28 28),Z2254,Z2254⟩,⟨Z3454,(R (R Z7648 u28 28) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z700,Z4443,Z700,Z700⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5340 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2506 u104 104) u108 108),Z6934,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z746 71),Z4495,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1675 1),(R Z5375 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u114 Z2598 114),(R Z6990 u52 52),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3918,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R Z4937 u90 90),Z943,Z943⟩,⟨(R (R Z1866 u104 104) u108 108),Z5544,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2851 u63 63),(R Z7246 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4192 u90 90),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1128,(R Z5088 u84 84),Z1128,Z1128⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5763,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3322,(R Z7470 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4339,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1381,Z5237,Z1381,Z1381⟩,⟨(R Z2344 u125 125),(R (R Z6846 u28 28) u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3510,(R Z7729 u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z785 76),Z4558,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1730,Z5423,Z1730,Z1730⟩,⟨Z2640,Z7057,Z2640,Z2640⟩⟩,⟨⟨Z285,Z4076,Z285,Z285⟩,⟨Z1023,Z4964,Z1023,Z1023⟩,⟨Z1914,Z5596,Z1914,Z1914⟩,⟨(R u57 Z2941 57),Z7301,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4228,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R Z5119 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6245,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3372,(R Z7566 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z635,Z4376,Z635,Z635⟩,⟨Z1481,Z5270,Z1481,Z1481⟩,⟨Z2405,Z6887,Z2405,Z2405⟩,⟨Z3566,(R (R Z7778 u95 95) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,Z4636,Z811,Z811⟩,⟨(R u114 Z1755 114),Z5452,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2700,(R Z7114 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z306 7),Z4116,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1072,Z4995,Z1072,Z1072⟩,⟨Z1968,Z5648,Z1968,Z1968⟩,⟨(R (R Z3092 u52 52) u64 64),Z7335,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z473,(R Z4267 u90 90),Z473,Z473⟩,⟨Z1222,(R Z5149 u84 84),Z1222,Z1222⟩,⟨(R Z2187 u122 122),(R Z6760 u108 108),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3422,(R Z7594 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4416,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1556,(R Z5316 u90 90),Z1556,Z1556⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6918,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z866,Z4716,Z866,Z866⟩,⟨Z1818,Z5501,Z1818,Z1818⟩,⟨(R Z2769 u125 125),(R Z7169 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4150 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1106,(R Z5059 u84 84),Z1106,Z1106⟩,⟨(R u7 Z1995 7),Z5688,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),Z7377,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨Z531,(R Z4307 u90 90),Z531,Z531⟩,⟨(R u121 Z1279 121),(R Z5200 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6808 u28 28),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3469,(R Z7671 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z704,Z4455,Z704,Z704⟩,⟨Z1646,(R Z5345 u90 90),Z1646,Z1646⟩,⟨(R u57 Z2522 57),(R Z6942 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z761,Z4507,Z761,Z761⟩,⟨(R u65 Z1692 65),(R Z5390 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 Z2608 114) u122 122),(R (R Z6997 u28 28) u108 108),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4055,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z964 u84 84),(R Z4942 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,Z5564,Z1879,Z1879⟩,⟨(R u127 Z2865 127),(R Z7270 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4204,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5094 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨Z3328,(R Z7491 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z599,Z4344,Z599,Z599⟩,⟨(R (R Z1392 u95 95) u123 123),Z5247,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u126 Z2377 126),Z6856,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,(R Z7741 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z794,Z4563,Z794,Z794⟩,⟨(R Z1738 u50 50),Z5432,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2646,(R Z7064 u108 108),Z2646,Z2646⟩⟩,⟨⟨Z290,Z4090,Z290,Z290⟩,⟨Z1044,Z4971,Z1044,Z1044⟩,⟨Z1922,Z5606,Z1922,Z1922⟩,⟨(R (R u57 Z2948 57) u61 61),Z7308,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4246,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1183,(R Z5127 u84 84),Z1183,Z1183⟩,⟨Z2140,(R Z6525 u52 52),Z2140,Z2140⟩,⟨Z3380,Z7572,Z3380,Z3380⟩⟩,⟨⟨Z649,Z4384,Z649,Z649⟩,⟨(R (R Z1497 u95 95) u125 125),Z5285,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6891 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3572,(R (R Z7793 u95 95) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z823 1),Z4654,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z5462,Z1760,Z1760⟩,⟨Z2735,(R (R Z7128 u28 28) u95 95),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4127 u84 84) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z5014,Z1076,Z1076⟩,⟨(R Z1973 u104 104),Z5658,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3115,(R Z7341 u52 52),Z3115,Z3115⟩⟩,⟨⟨(R Z491 u90 90),(R Z4275 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5165 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2230 107),(R Z6769 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3428,(R Z7616 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z683,Z4428,Z683,Z683⟩,⟨Z1565,(R Z5322 u90 90),Z1565,Z1565⟩,⟨(R u40 Z2463 40),(R Z6922 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z885,(R Z4908 u84 84),Z885,Z885⟩,⟨(R u40 Z1823 40),Z5513,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u126 Z2806 126),(R Z7178 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4160 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,(R Z5065 u84 84),Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z5710,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R Z7413 u28 28),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u76 Z573 76),Z4319,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5210,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6818,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3473,(R Z7689 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z713 7),Z4469,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1652,(R Z5353 u90 90),Z1652,Z1652⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z6957 u52 52),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z774,Z4523,Z774,Z774⟩,⟨(R u65 Z1700 65),(R Z5399 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z7020 u52 52),Z2613,Z2613⟩⟩,⟨⟨Z247,(R Z4060 u90 90),Z247,Z247⟩,⟨Z969,(R Z4950 u90 90),Z969,Z969⟩,⟨Z1894,Z5579,Z1894,Z1894⟩,⟨(R Z2874 u120 120),(R (R Z7288 u52 52) u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z386 u104 104),Z4213,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1145 7),(R Z5103 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2100 57),Z5819,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3339,(R Z7510 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z615,Z4355,Z615,Z615⟩,⟨(R u76 Z1430 76),Z5253,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2386 126),(R Z6865 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3530,(R Z7747 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3786,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z798,Z4581,Z798,Z798⟩,⟨Z1743,Z5439,Z1743,Z1743⟩,⟨Z2655,Z7070,Z2655,Z2655⟩⟩,⟨⟨Z294,Z4095,Z294,Z294⟩,⟨Z1053,Z4981,Z1053,Z1053⟩,⟨(R u40 Z1928 40),Z5613,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7316 u108 108),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z446,(R Z4255 u90 90),Z446,Z446⟩,⟨Z1193,(R Z5133 u84 84),Z1193,Z1193⟩,⟨(R Z2161 u46 46),Z6719,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3386,Z7582,Z3386,Z3386⟩⟩,⟨⟨Z653,Z4395,Z653,Z653⟩,⟨(R u126 Z1535 126),Z5293,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2434 107),Z6895,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3589,(R Z7821 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z847 65),Z4665,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1789 u43 43),Z5469,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7135 u28 28) u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4132 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,Z5031,Z1088,Z1088⟩,⟨Z1977,Z5665,Z1977,Z1977⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7353 u28 28) u95 95),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4284 u90 90),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u57 Z1242 57),(R Z5173 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6781,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3445,(R Z7634 u95 95),Z3445,Z3445⟩⟩,⟨⟨Z689,Z4432,Z689,Z689⟩,⟨Z1606,(R Z5328 u90 90),Z1606,Z1606⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6928 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3620⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3876,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4914 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 Z1831 40),Z5522,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u126 Z2818 126),Z7203,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4164 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1116,(R (R Z5074 u84 84) u90 90),Z1116,Z1116⟩,⟨(R u71 Z2023 71),Z5725,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7446 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u76 Z578 76),Z4323,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1353,Z5218,Z1353,Z1353⟩,⟨(R Z2321 u61 61),Z6831,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3495,(R (R Z7695 u28 28) u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z720 7),Z4475,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1656 u95 95),(R Z5359 u90 90),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u121 Z2547 121),(R Z6973 u95 95),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),Z4486,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1668 1),(R Z5369 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u114 Z2590 114),(R Z6983 u95 95),(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u76 Z185 76),(R Z3903 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z935,Z4929,Z935,Z935⟩,⟨Z1854,Z5535,Z1854,Z1854⟩,⟨(R u56 Z2831 56),(R Z7236 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4183 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1125,(R (R Z5081 u84 84) u90 90),Z1125,Z1125⟩,⟨(R u56 (R u40 Z2042 40) 56),Z5745,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3318,(R Z7453 u95 95),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z589 76),Z4330,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1365 u28 28),Z5233,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,(R Z6841 u28 28),Z2336,Z2336⟩,⟨Z3505,(R Z7716 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z782,Z4540,Z782,Z782⟩,⟨Z1712,Z5419,Z1712,Z1712⟩,⟨(R Z2636 u52 52),Z7054,(R Z2636 u52 52),(R Z2636 u52 52)⟩⟩,⟨⟨Z269,Z4071,Z269,Z269⟩,⟨(R (R Z992 u28 28) u52 52),Z4958,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1903,Z5591,Z1903,Z1903⟩,⟨(R u57 Z2937 57),(R Z7297 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4223,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R Z5115 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z5848,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R (R Z7527 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z629,Z4364,Z629,Z629⟩,⟨(R (R Z1469 u30 30) u61 61),Z5261,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6884,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3550,(R (R Z7766 u28 28) u52 52),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3805,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u76 Z803 76),Z4623,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u114 Z1752 114),Z5447,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R Z2665 u123 123),(R Z7085 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z302 7),Z4113,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1064,Z4989,Z1064,Z1064⟩,⟨Z1956,Z5634,Z1956,Z1956⟩,⟨(R u57 Z3022 57),Z7332,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4263 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u56 Z1202 56),(R Z5141 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6737,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3415,(R Z7590 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4408,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1547 u90 90),(R Z5313 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u127 Z2441 127),Z6901,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3606,(R (R Z7838 u52 52) u108 108),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),Z4701,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1799 107),Z5489,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2764,(R Z7156 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z324 71),(R Z4142 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5049,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5682,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3207 126),(R (R Z7360 u28 28) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4299 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1274 121),(R Z5196 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2256,Z6799,Z2256,Z2256⟩,⟨Z3455,(R (R Z7650 u28 28) u52 52),Z3455,Z3455⟩⟩,⟨⟨Z701,Z4444,Z701,Z701⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5341 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6936 u28 28),Z2507,Z2507⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),Z4500,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1677 1),(R Z5377 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u114 Z2602 114),(R (R Z6992 u28 28) u95 95),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3934,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z954,(R Z4938 u90 90),Z954,Z954⟩,⟨(R (R Z1869 u104 104) u108 108),Z5546,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u127 Z2862 127),(R Z7254 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4195,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1129,(R Z5089 u84 84),Z1129,Z1129⟩,⟨(R u40 Z2048 40),Z5766,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3323,(R Z7472 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4340,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R (R Z1389 u95 95) u123 123),Z5239,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z2345 u125 125),(R Z6847 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3512,(R Z7732 u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z788,Z4560,Z788,Z788⟩,⟨Z1734,Z5424,Z1734,Z1734⟩,⟨Z2642,(R Z7058 u28 28),Z2642,Z2642⟩⟩,⟨⟨Z287,Z4082,Z287,Z287⟩,⟨Z1030,Z4966,Z1030,Z1030⟩,⟨Z1919,Z5598,Z1919,Z1919⟩,⟨(R u57 Z2945 57),(R Z7303 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4235,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R Z5120 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z6269,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,Z7567,Z3373,Z3373⟩⟩,⟨⟨Z644,Z4378,Z644,Z644⟩,⟨Z1490,Z5272,Z1490,Z1490⟩,⟨(R (R Z2422 u43 43) u63 63),Z6888,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3568,(R (R Z7780 u52 52) u95 95),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z814 1),Z4641,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z5454,Z1756,Z1756⟩,⟨(R u114 Z2706 114),(R Z7116 u52 52),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4123 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1073,Z4997,Z1073,Z1073⟩,⟨Z1969,Z5653,Z1969,Z1969⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7336,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4271 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1229 u84 84),(R Z5150 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6764,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3424,(R (R Z7595 u28 28) u52 52),Z3424,Z3424⟩⟩,⟨⟨Z679,Z4421,Z679,Z679⟩,⟨Z1558,(R Z5317 u90 90),Z1558,Z1558⟩,⟨Z2454,Z6919,Z2454,Z2454⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z869,(R (R Z4905 u84 84) u90 90),Z869,Z869⟩,⟨(R u40 Z1819 40),Z5504,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2770 u125 125),Z7174,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4151 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R Z5061 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z5689,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z3245 127),(R Z7381 u52 52),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4308 u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u121 Z1280 121),(R Z5201 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6811,Z2295,Z2295⟩,⟨Z3470,(R Z7676 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z705,Z4456,Z705,Z705⟩,⟨Z1649,(R Z5347 u90 90),Z1649,Z1649⟩,⟨(R u57 Z2524 57),(R Z6944 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z762,Z4508,Z762,Z762⟩,⟨(R u65 Z1694 65),(R Z5392 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2610 114) u122 122),(R (R Z6999 u28 28) u52 52),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4056,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),(R Z4944 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1885,Z5567,Z1885,Z1885⟩,⟨(R u127 Z2866 127),(R Z7274 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4207,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),(R Z5095 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z5781,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3331,(R Z7499 u52 52),Z3331,Z3331⟩⟩,⟨⟨Z603,Z4350,Z603,Z603⟩,⟨(R (R Z1393 u95 95) u123 123),Z5248,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u126 Z2380 126),(R Z6859 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,(R Z7742 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z795 76),Z4564,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1739,Z5433,Z1739,Z1739⟩,⟨Z2649,(R Z7066 u52 52),Z2649,Z2649⟩⟩,⟨⟨Z291,Z4091,Z291,Z291⟩,⟨Z1046,Z4972,Z1046,Z1046⟩,⟨Z1923,Z5609,Z1923,Z1923⟩,⟨(R u121 Z2961 121),Z7309,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4247,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1187,(R Z5128 u84 84),Z1187,Z1187⟩,⟨Z2151,Z6713,Z2151,Z2151⟩,⟨Z3382,(R Z7578 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z650,Z4391,Z650,Z650⟩,⟨(R Z1498 u125 125),Z5287,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2428 107),(R Z6892 u95 95),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3574,(R (R Z7796 u52 52) u95 95),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z840 65),Z4655,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z5465,Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7129 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4128 u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,Z5016,Z1077,Z1077⟩,⟨(R Z1974 u104 104),Z5659,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u123 123),Z7345,(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R (R Z3118 u108 108) u122 122) u123 123)⟩⟩,⟨⟨Z493,(R Z4276 u90 90),Z493,Z493⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5167 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2233 107),Z6772,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3430,(R (R Z7628 u52 52) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z685,Z4429,Z685,Z685⟩,⟨Z1574,(R Z5323 u90 90),Z1574,Z1574⟩,⟨(R u40 Z2472 40),(R Z6923 u95 95),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3617⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨(R Z887 u50 50),(R Z4909 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u40 Z1825 40),Z5514,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u126 Z2807 126),Z7182,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4161 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1113,(R Z5066 u84 84),Z1113,Z1113⟩,⟨(R u71 Z2019 71),Z5712,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z7437,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u76 Z574 76),Z4320,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1312 u28 28),Z5212,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6819 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3475,(R Z7690 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z714 7),Z4470,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1653 u95 95),(R Z5355 u90 90),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6960,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z778,Z4526,Z778,Z778⟩,⟨(R u65 Z1701 65),(R Z5401 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2630,Z7042,Z2630,Z2630⟩⟩,⟨⟨Z261,Z4062,Z261,Z261⟩,⟨Z971,Z4952,Z971,Z971⟩,⟨Z1895,Z5582,Z1895,Z1895⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z7292 u52 52),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨Z387,Z4214,Z387,Z387⟩,⟨(R u7 Z1146 7),(R Z5105 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2102 57),Z5821,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3341,(R Z7512 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z620,Z4356,Z620,Z620⟩,⟨(R u76 Z1439 76),Z5254,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2388 126),Z6866,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3531,(R (R Z7750 u28 28) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z799,Z4582,Z799,Z799⟩,⟨(R u114 Z1744 114),Z5441,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2658,(R Z7072 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z295,Z4096,Z295,Z295⟩,⟨Z1054,Z4983,Z1054,Z1054⟩,⟨Z1931,Z5615,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7320,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z450,(R Z4256 u90 90),Z450,Z450⟩,⟨(R u56 Z1195 56),(R Z5134 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2162 u46 46),Z6724,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3388,(R Z7584 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z654,Z4396,Z654,Z654⟩,⟨(R u126 Z1536 126),Z5294,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2435 127),(R Z6897 u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3591,(R (R Z7828 u52 52) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z849 65),Z4666,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),Z5471,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2749,(R (R Z7141 u95 95) u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z319 71),(R Z4136 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1097 u30 30),Z5034,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5667,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7355 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4285 u90 90),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u57 Z1245 57),(R Z5176 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6783 u28 28),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3446,(R Z7641 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z692,Z4439,Z692,Z692⟩,⟨Z1614,(R Z5330 u90 90),Z1614,Z1614⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6930 u52 52),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3632⟩⟩,⟨⟨⟨Z164,Z3877,Z164,Z164⟩,⟨Z917,(R Z4917 u84 84),Z917,Z917⟩,⟨Z1833,Z5524,Z1833,Z1833⟩,⟨Z2825,(R Z7217 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),(R Z4171 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1118,(R (R Z5075 u84 84) u90 90),Z1118,Z1118⟩,⟨(R Z2024 u104 104),Z5730,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3302 126),(R Z7447 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4324,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1358,Z5220,Z1358,Z1358⟩,⟨Z2323,Z6832,Z2323,Z2323⟩,⟨Z3498,(R Z7696 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z722 7),Z4482,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1657 u95 95),(R Z5361 u90 90),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u121 Z2548 121),Z6976,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z740 71),Z4487,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R Z5371 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2592 114),Z6984,(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨(R Z190 u84 84),Z3914,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z938,Z4933,Z938,Z938⟩,⟨Z1860,Z5540,Z1860,Z1860⟩,⟨(R u56 Z2832 56),Z7240,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4184 u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1126,(R (R Z5083 u84 84) u90 90),Z1126,Z1126⟩,⟨(R u40 Z2043 40),Z5748,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z3319,(R (R Z7459 u52 52) u95 95),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z593 76),Z4331,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1369,Z5235,Z1369,Z1369⟩,⟨Z2339,(R Z6842 u28 28),Z2339,Z2339⟩,⟨Z3506,(R Z7721 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z783 u12 12),Z4547,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1717,Z5420,Z1717,Z1717⟩,⟨(R Z2637 u52 52),Z7055,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z270,Z4072,Z270,Z270⟩,⟨(R (R Z994 u28 28) u52 52),Z4959,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1905,Z5593,Z1905,Z1905⟩,⟨(R u57 Z2939 57),(R Z7298 u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4224,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R Z5116 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5864,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3357,(R (R Z7529 u28 28) u52 52),Z3357,Z3357⟩⟩,⟨⟨Z631,Z4371,Z631,Z631⟩,⟨(R (R Z1470 u30 30) u61 61),Z5266,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2396,Z6885,Z2396,Z2396⟩,⟨Z3563,(R (R Z7768 u28 28) u52 52),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z804,Z4624,Z804,Z804⟩,⟨Z1753,Z5449,Z1753,Z1753⟩,⟨(R u114 Z2694 114),(R Z7097 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 Z303 7),Z4114,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1067,Z4992,Z1067,Z1067⟩,⟨Z1957,Z5636,Z1957,Z1957⟩,⟨(R u57 Z3033 57),(R Z7333 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4264 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1203,(R Z5143 u84 84),Z1203,Z1203⟩,⟨(R (R Z2185 u108 108) u122 122),Z6752,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3417,(R Z7591 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4414,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1554,(R Z5314 u90 90),Z1554,Z1554⟩,⟨(R u127 Z2443 127),(R Z6915 u52 52),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3609,(R (R Z7851 u52 52) u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z859,Z4703,Z859,Z859⟩,⟨(R u107 Z1805 107),Z5490,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2766 u125 125),Z7157,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4143 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,Z5052,Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5683,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3208 126),(R Z7364 u95 95),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4305 u90 90),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u121 Z1276 121),(R Z5197 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,(R Z6804 u52 52),Z2259,Z2259⟩,⟨Z3456,(R Z7654 u95 95),Z3456,Z3456⟩⟩,⟨⟨Z702,Z4451,Z702,Z702⟩,⟨Z1643,(R Z5342 u90 90),Z1643,Z1643⟩,⟨(R u57 Z2518 57),(R Z6937 u95 95),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z754 u95 95),Z4505,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u1 Z1678 1),(R Z5378 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u114 Z2605 114),(R Z6993 u28 28),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4050 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R Z4939 u90 90),Z958,Z958⟩,⟨(R (R Z1870 u104 104) u108 108),Z5549,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2863,(R (R Z7255 u28 28) u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z361 71),Z4196,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R Z5090 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 (R u40 Z2049 40) 56),Z5769,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3325,(R Z7488 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4342,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R (R Z1390 u95 95) u123 123),Z5240,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R Z2346 u125 125),(R Z6849 u95 95),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3517,(R (R (R Z7737 u28 28) u95 95) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z790 76),Z4561,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1735 u50 50),Z5429,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2643,(R Z7059 u95 95),Z2643,Z2643⟩⟩,⟨⟨Z288,Z4083,Z288,Z288⟩,⟨Z1032,Z4967,Z1032,Z1032⟩,⟨Z1920,Z5601,Z1920,Z1920⟩,⟨(R u57 Z2946 57),(R Z7305 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4239,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1177 u95 95),(R Z5123 u84 84),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2128 121),Z6405,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,(R Z7568 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z646,Z4382,Z646,Z646⟩,⟨(R (R Z1495 u95 95) u125 125),Z5273,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2423 u43 43),Z6889,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3569,(R (R Z7785 u52 52) u95 95),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z817 1),Z4643,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u114 Z1757 114),Z5456,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7119 u95 95),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4124 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1074,Z5000,Z1074,Z1074⟩,⟨(R Z1971 u104 104),Z5655,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7337,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4272 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5153 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2226 107),Z6766,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3425,(R Z7596 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z680,Z4422,Z680,Z680⟩,⟨Z1559,(R Z5319 u90 90),Z1559,Z1559⟩,⟨(R u40 Z2459 40),Z6920,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z875,(R Z4906 u84 84),Z875,Z875⟩,⟨Z1820,Z5509,Z1820,Z1820⟩,⟨(R Z2771 u125 125),Z7175,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4152 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1109,(R Z5062 u84 84),Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z5691,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R Z7393 u52 52) u108 108),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u107 Z535 107),Z4315,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1282 u90 90),(R Z5206 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2306,(R Z6814 u108 108),Z2306,Z2306⟩,⟨Z3471,(R (R Z7683 u52 52) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z707 7),Z4463,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,(R Z5350 u90 90),Z1650,Z1650⟩,⟨(R u57 Z2525 57),Z6947,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z772,Z4514,Z772,Z772⟩,⟨(R u65 Z1695 65),(R Z5395 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u114 Z2611 114) u122 122),(R (R Z7005 u95 95) u108 108),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4058 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z967 u84 84),(R Z4945 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1888,Z5568,Z1888,Z1888⟩,⟨(R u127 Z2868 127),(R Z7276 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4208,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R Z5097 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2091 57),Z5784,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3333,Z7501,Z3333,Z3333⟩⟩,⟨⟨Z606,Z4351,Z606,Z606⟩,⟨(R u76 Z1426 76),Z5250,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2382 126),(R Z6861 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3527,(R (R Z7744 u28 28) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z796 76),Z4571,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1740,Z5435,Z1740,Z1740⟩,⟨Z2651,Z7068,Z2651,Z2651⟩⟩,⟨⟨Z292,Z4092,Z292,Z292⟩,⟨Z1049,Z4977,Z1049,Z1049⟩,⟨Z1924,Z5610,Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z7310 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,Z4248,Z436,Z436⟩,⟨(R u56 Z1189 56),(R Z5130 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2157 u46 46),Z6715,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3384,Z7580,Z3384,Z3384⟩⟩,⟨⟨Z651,Z4392,Z651,Z651⟩,⟨(R (R Z1499 u95 95) u125 125),Z5288,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u127 Z2430 127),Z6893,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3575,(R Z7799 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z843 65),Z4659,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u43 43),Z5466,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7130 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4130 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z5019,Z1079,Z1079⟩,⟨Z1975,Z5661,Z1975,Z1975⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),Z7347,(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4282 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1235,(R Z5168 u84 84),Z1235,Z1235⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6773,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3441,(R Z7632 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z686,Z4430,Z686,Z686⟩,⟨(R Z1578 u63 63),(R Z5325 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6925,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3618⟩⟩,⟨⟨⟨Z160,Z3874,Z160,Z160⟩,⟨(R u114 Z897 114),(R Z4911 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1827,Z5519,Z1827,Z1827⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7186 u52 52),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4162 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,(R Z5071 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z5713,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7442 u52 52),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u76 Z575 76),Z4321,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5214,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6820 u95 95),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3489,(R Z7691 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z716 7),Z4472,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1654 u95 95),(R Z5356 u90 90),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6961 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z779 u12 12),Z4528,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5410 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z7043 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z264,Z4064,Z264,Z264⟩,⟨Z973,Z4953,Z973,Z973⟩,⟨Z1897,Z5587,Z1897,Z1897⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7293,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4215,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R Z5107 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5830,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3351,(R Z7513 u95 95),Z3351,Z3351⟩⟩,⟨⟨Z621,Z4361,Z621,Z621⟩,⟨(R (R Z1442 u84 84) u90 90),Z5256,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2390 126),(R Z6867 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3533,(R (R Z7752 u28 28) u52 52),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z800,Z4583,Z800,Z800⟩,⟨(R u114 Z1746 114),Z5443,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2660 u123 123),(R Z7073 u95 95),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z296,Z4103,Z296,Z296⟩,⟨Z1056,Z4984,Z1056,Z1056⟩,⟨(R u40 Z1937 40),Z5625,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z457,(R Z4258 u90 90),Z457,Z457⟩,⟨(R u56 Z1197 56),(R Z5136 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2167,(R Z6727 u108 108),Z2167,Z2167⟩,⟨Z3390,(R Z7586 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z657,Z4403,Z657,Z657⟩,⟨(R u126 Z1541 126),Z5296,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2437 127),Z6898,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3593,(R Z7829 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3839,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z851 65),Z4667,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u43 43),Z5481,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2757,(R (R Z7143 u52 52) u95 95),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z320 71),(R Z4139 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5037,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5668,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 Z3201 126),(R Z7356 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4288 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u57 Z1248 57),(R Z5185 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6786,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3451,(R (R Z7643 u28 28) u95 95),Z3451,Z3451⟩⟩,⟨⟨Z693,Z4440,Z693,Z693⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5333 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u108 108),Z6932,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3633⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3878,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z922,(R Z4919 u84 84),Z922,Z922⟩,⟨(R u40 Z1836 40),Z5525,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u56 Z2826 56),Z7227,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4172 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1121,(R (R Z5076 u84 84) u90 90),Z1121,Z1121⟩,⟨(R u40 Z2032 40),Z5733,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u126 Z3303 126),(R (R Z7449 u28 28) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4326,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1360,Z5223,Z1360,Z1360⟩,⟨Z2325,(R Z6835 u108 108),Z2325,Z2325⟩,⟨Z3500,(R Z7697 u95 95),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z723 7),Z4483,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5363 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z6978 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37434 ok37434)
